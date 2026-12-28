"""Tests of scripts/ExportCheck.lean, the audit's independent reader of exports.

The checker is compiled once per toolchain and run against exports of the core-only
fixture in tests/fixtures/export-probes/. Every rejection edits a real export so that it
stays well formed, and pins the reason and the constant: an altered export can be refused
for the wrong reason.

Without a Lean toolchain the module skips, naming the remedy, unless `CI` is set.
`OtherToolchainTests` runs the same cases under the other audited toolchains, and skips
one that is not installed or has no exporter, `CI` or not.
"""

from __future__ import annotations

import contextlib
import copy
import dataclasses
import importlib
import io
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import traceback
import unittest
from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
from typing import Any, ClassVar
from unittest import mock

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "scripts"))

audit_external = importlib.import_module("audit_external")

SOURCE = REPO_ROOT / "scripts" / "ExportCheck.lean"
FIXTURE = REPO_ROOT / "tests" / "fixtures" / "export-probes"
TOOLS_JSON = REPO_ROOT / "audits" / "tools.json"
GIT_VARS = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")
ROOT_TOOLCHAIN = (REPO_ROOT / "lean-toolchain").read_text().strip()

# The theorems of Probe.lean the exports are asked for. `addZeroRight` is left out on
# purpose: it is the unused sibling of a mutual theorem pair.
THEOREMS = [
    f"Probe.{name}"
    for name in (
        "ev_zero",
        "leaf_eq",
        "doubled_pos",
        "classValue_eq",
        "big_eq",
        "greeting_eq",
        "escapes_eq",
        "ident_eq",
        "annotated_eq",
        "isEven_zero",
        "three_add_zero",
        "ping_eq",
        "addZeroLeft",
    )
]
# The `escapes` literal of the fixture.
ESCAPES = '\x0c\x08\x01\t\r\n"\\/\U0001f600'
# The `theorem`, `def` and `partial def` pairs: (the member used, the sibling that only
# its `all` names, which therefore has no record).
MUTUAL_PAIRS = [
    ("Probe.addZeroLeft", "Probe.addZeroRight"),
    ("Probe.isEven", "Probe.isOdd"),
    ("Probe.ping", "Probe.pong"),
]


def standard_targets() -> list[str]:
    """The built-in targets every audit asks for: the Euclid list without Euclid."""
    listed = (REPO_ROOT / "audits" / "euclid" / "Euclid.targets.txt").read_text()
    return [name for name in listed.split() if not name.startswith("Euclid.")]


def _toolchain_bin(toolchain: str) -> Path | None:
    """The `bin` directory of an elan toolchain, or None when it is not installed.

    Only looks: it runs at import, which must never install a toolchain."""
    home = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")
    bin_dir = home / "toolchains" / toolchain.replace("/", "--").replace(":", "---")
    bin_dir /= "bin"
    return bin_dir if (bin_dir / "lean").exists() else None


def _required_toolchain_bin(toolchain: str) -> Path | None:
    """As `_toolchain_bin`, but in CI, which installs elan with no toolchain, let the
    `lean` proxy install the root toolchain first."""
    missing = _toolchain_bin(toolchain) is None
    wanted = os.environ.get("CI") and toolchain == ROOT_TOOLCHAIN
    if missing and wanted and shutil.which("lean"):
        subprocess.run(
            ["lean", "--version"], cwd=REPO_ROOT, check=False, capture_output=True
        )
    return _toolchain_bin(toolchain)


def _audited_toolchains(repo: Path = REPO_ROOT) -> dict[str, str]:
    """Each audited toolchain but the root one, with a family audited on it."""
    found: dict[str, str] = {}
    for config in sorted((repo / "audits").glob("*/audit.json")):
        toolchain = json.loads(config.read_text())["toolchain"]
        if toolchain != ROOT_TOOLCHAIN:
            found.setdefault(toolchain, config.parent.name)
    return found


def _audited_bin(toolchain: str) -> Path:
    """An audited toolchain's `bin` directory. Only looks; a missing toolchain is a skip
    that names it and the remedy."""
    bin_dir = _toolchain_bin(toolchain)
    if bin_dir is None:
        raise unittest.SkipTest(
            f"{toolchain}: toolchain not installed; "
            f"run `elan toolchain install {toolchain}`"
        )
    return bin_dir


def _audited_tools(toolchain: str, family: str, cache_root: Path) -> tuple[Path, Path]:
    """The toolchain's `bin` directory and its exporter. Only looks; a missing one is a
    skip that names it and the remedy."""
    install = f"run `elan toolchain install {toolchain}`"
    bin_dir = _audited_bin(toolchain)
    # decided first: `load_tools` raises for a toolchain without a pin
    if audit_external._core_exporter(toolchain):
        if not (bin_dir / "leanexport").exists():
            raise unittest.SkipTest(
                f"{toolchain}: exporter missing, no bin/leanexport; {install}"
            )
        return bin_dir, bin_dir / "leanexport"
    pin = audit_external.load_tools(TOOLS_JSON, toolchain).lean4export
    directory = audit_external.tool_dir(cache_root, toolchain, "lean4export", pin)
    binary = directory / ".lake" / "build" / "bin" / "lean4export"
    # the audit's own test before it reuses a build
    if not audit_external._stamp_matches(directory, binary):
        raise unittest.SkipTest(
            f"{toolchain}: exporter missing, no stamped build of the pinned "
            f"lean4export in {directory}; run `make audit FAMILY={family}`"
        )
    return bin_dir, binary


def _env(**extra: str) -> dict[str, str]:
    env = {k: v for k, v in os.environ.items() if k not in GIT_VARS}
    env.update(extra)
    return env


def _run(command: list[str], cwd: Path, env: dict[str, str]) -> None:
    done = subprocess.run(
        command, cwd=cwd, env=env, capture_output=True, text=True, check=False
    )
    if done.returncode != 0:
        raise AssertionError(f"{command}: {done.stdout}{done.stderr}")


def build_checker(
    toolchain_bin: Path,
    out: Path,
    source: str | None = None,
    optimisation: str = "-O3",
) -> Path:
    """Compile ExportCheck.lean, or `source` in its place, into `out`, as the audit
    does: to C, then native at the audit's `-O3`."""
    (out / SOURCE.name).write_text(SOURCE.read_text() if source is None else source)
    _run([str(toolchain_bin / "lean"), "-c", "ExportCheck.c", SOURCE.name], out, _env())
    _run(
        [
            str(toolchain_bin / "leanc"),
            optimisation,
            "-rdynamic",
            "-o",
            "export-check",
            "ExportCheck.c",
        ],
        out,
        _env(),
    )
    return out / "export-check"


def compile_fixture(toolchain_bin: Path, source: Path, out: Path) -> None:
    """Compile one fixture module to `out/<Module>.olean`."""
    _run(
        [
            str(toolchain_bin / "lean"),
            "-R",
            str(source.parent),
            "-o",
            str(out / f"{source.stem}.olean"),
            str(source),
        ],
        out,
        _env(),
    )


def export(
    toolchain_bin: Path,
    exporter: Path,
    module: str,
    targets: list[str],
    out: Path,
) -> Path:
    """Export `targets` of `module`, whose .olean sits next to `out`."""
    with out.open("wb") as handle:
        done = subprocess.run(
            [str(exporter), module, "--", *targets],
            env=_env(
                LEAN_PATH=str(out.parent),
                PATH=f"{toolchain_bin}{os.pathsep}{os.environ['PATH']}",
            ),
            stdout=handle,
            stderr=subprocess.PIPE,
            check=False,
        )
    if done.returncode != 0:
        raise AssertionError(f"export of {module}: {done.stderr.decode()}")
    return out


def run_checker(
    binary: Path, args: list[str], lean_path: Path, sysroot: Path
) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [str(binary), *args],
        env=_env(
            LEAN_PATH=str(lean_path),
            LEAN_SYSROOT=str(sysroot),
            LEAN_ABORT_ON_PANIC="1",
        ),
        capture_output=True,
        text=True,
        check=False,
    )


Json = dict[str, Any]
# Where each expression node holds child expressions.
EXPR_CHILDREN = {
    "app": ("fn", "arg"),
    "lam": ("type", "body"),
    "forallE": ("type", "body"),
    "letE": ("type", "value", "body"),
    "proj": ("struct",),
}


def node_kind(line: Json) -> str:
    return next(key for key in line if key not in ("in", "il", "ie"))


def expr_references(line: Json) -> list[tuple[Json, str]]:
    """Every (holder, key) in a line whose value is an expression index, the line's own
    `ie` included."""
    if "ie" in line:
        kind = node_kind(line)
        children = [(line[kind], key) for key in EXPR_CHILDREN.get(kind, ())]
        return [(line, "ie"), *children]
    if len(line) != 1 or "meta" in line:
        return []
    kind, payload = next(iter(line.items()))
    entries = (
        payload["types"] + payload["ctors"] + payload["recs"]
        if kind == "inductive"
        else [payload]
    )
    found = [(e, key) for e in entries for key in ("type", "value") if key in e]
    return found + [(rule, "rhs") for e in entries for rule in e.get("rules", [])]


def dump(line: Json) -> str:
    """One export line as the exporter writes it: compact, UTF-8 left as it is."""
    return json.dumps(line, separators=(",", ":"), ensure_ascii=False)


class Export:
    """A parsed export that can be edited one record at a time and stay well formed."""

    def __init__(self, lines: list[Json]) -> None:
        self.lines = lines

    @classmethod
    def read(cls, path: Path) -> Export:
        return cls([json.loads(line) for line in path.read_text().splitlines()])

    def text(self) -> str:
        return "".join(dump(line) + "\n" for line in self.lines)

    def names(self) -> dict[int, str]:
        names = {0: ""}
        for line in self.lines:
            if "in" in line:
                part = line.get("str") or line["num"]
                last = str(part["str"] if "str" in part else part["i"])
                prefix = names[part["pre"]]
                names[line["in"]] = f"{prefix}.{last}" if prefix else last
        return names

    def name_index(self, name: str) -> int:
        return next(i for i, text in self.names().items() if text == name)

    def exprs(self) -> dict[int, Json]:
        return {line["ie"]: line for line in self.lines if "ie" in line}

    def records(self) -> list[tuple[int, str, Json]]:
        """(line number, record kind, payload) of every constant record."""
        return [
            (at, *next(iter(line.items())))
            for at, line in enumerate(self.lines)
            if len(line) == 1 and "meta" not in line
        ]

    def entries(self) -> list[tuple[int, str, Json]]:
        """(line number, kind, fields) per constant; a block yields one per member,
        with the kind `types`, `ctors` or `recs`."""
        found: list[tuple[int, str, Json]] = []
        for at, kind, payload in self.records():
            if kind == "inductive":
                found += [
                    (at, part, entry)
                    for part in ("types", "ctors", "recs")
                    for entry in payload[part]
                ]
            else:
                found.append((at, kind, payload))
        return found

    def find(self, name: str) -> tuple[int, str, Json]:
        names = self.names()
        return next(e for e in self.entries() if names[e[2]["name"]] == name)

    def recorded(self) -> set[str]:
        names = self.names()
        return {names[fields["name"]] for _, _, fields in self.entries()}

    def count(self) -> int:
        return len(self.entries())

    def drop(self, name: str) -> None:
        del self.lines[self.find(name)[0]]

    def _insert_expr(self, record: int, node: Json) -> int:
        """Insert an expression node just before the record at line `record`, giving
        it the next index there and shifting every later one."""
        index = sum(1 for line in self.lines[:record] if "ie" in line)
        for line in self.lines[record:]:
            for holder, key in expr_references(line):
                if holder[key] >= index:
                    holder[key] += 1
        self.lines.insert(record, {**node, "ie": index})
        return index

    def rewrite(
        self,
        name: str,
        field: str,
        matches: Callable[[str, Any], bool],
        change: Callable[[Any], Any],
    ) -> None:
        """Change one node below `name`'s `field`, for that record only.

        Expression nodes are shared between records, so the path from the field's root
        to the node is copied rather than edited."""
        record, _, fields = self.find(name)
        exprs = self.exprs()
        seen: set[int] = set()

        def path_to(index: int) -> list[tuple[int, str]] | None:
            if index in seen:
                return None
            seen.add(index)
            line = exprs[index]
            kind = node_kind(line)
            if matches(kind, line[kind]):
                return [(index, "")]
            for key in EXPR_CHILDREN.get(kind, ()):
                below = path_to(line[kind][key])
                if below is not None:
                    return [(index, key), *below]
            return None

        path = path_to(fields[field])
        if path is None:
            raise AssertionError(f"{name}: no matching node in {field}")
        new = -1
        at = record
        for index, key in reversed(path):
            line = copy.deepcopy(exprs[index])
            kind = node_kind(line)
            if key:
                line[kind][key] = new
            else:
                line[kind] = change(line[kind])
            new = self._insert_expr(at, line)
            at += 1
        self.find(name)[2][field] = new


@dataclass(frozen=True)
class Built:
    """What one (toolchain, exporter) pair builds. No case writes into `directory`."""

    directory: Path
    binary: Path
    targets: list[str]
    solution: Path
    challenge: Path


_BUILT: dict[tuple[Path, Path], Built] = {}


def _built(bin_dir: Path, exporter: Path) -> Built:
    """The checker, the compiled fixture and its exports, built on first use."""
    key = (bin_dir, exporter)
    if key in _BUILT:
        return _BUILT[key]
    tmp = tempfile.TemporaryDirectory()
    unittest.addModuleCleanup(tmp.cleanup)
    directory = Path(tmp.name)
    binary = build_checker(bin_dir, directory)
    targets = standard_targets() + THEOREMS
    exports: list[Path] = []
    for module in ("Probe", "ProbeChallenge"):
        compile_fixture(bin_dir, FIXTURE / f"{module}.lean", directory)
        out = directory / f"{module}.ndjson"
        exports.append(export(bin_dir, exporter, module, targets, out))
    _BUILT[key] = Built(directory, binary, targets, *exports)
    unittest.addModuleCleanup(_BUILT.pop, key)
    return _BUILT[key]


@unittest.skipIf(
    _toolchain_bin(ROOT_TOOLCHAIN) is None and not os.environ.get("CI"),
    f"{ROOT_TOOLCHAIN} not installed; run `elan toolchain install {ROOT_TOOLCHAIN}`",
)
class CheckerCase(unittest.TestCase):
    """A built checker and both exports of the fixture. No tests of its own."""

    # Overridden to run the same cases under another toolchain and its exporter.
    toolchain: ClassVar[str] = ROOT_TOOLCHAIN
    exporter: ClassVar[Path | None] = None

    bin_dir: ClassVar[Path]
    export_with: ClassVar[Path]
    # The shared build, the default LEAN_PATH, and this class's own scratch space.
    built: ClassVar[Path]
    work: ClassVar[Path]
    sysroot: ClassVar[Path]
    binary: ClassVar[Path]
    targets: ClassVar[list[str]]
    solution: ClassVar[Path]
    challenge: ClassVar[Path]
    # Set by `doClassCleanups`; the type stubs leave it out.
    tearDown_exceptions: ClassVar[list[Any]]

    @classmethod
    def setUpClass(cls) -> None:
        bin_dir = _required_toolchain_bin(cls.toolchain)
        if bin_dir is None:
            raise AssertionError(f"CI is set but {cls.toolchain} is not installed")
        cls.bin_dir = bin_dir
        cls.sysroot = bin_dir.parent
        cls.export_with = cls.exporter or bin_dir / "leanexport"
        built = _built(bin_dir, cls.export_with)
        cls.built = built.directory
        cls.binary = built.binary
        cls.targets = built.targets
        cls.solution = built.solution
        cls.challenge = built.challenge
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name)

    def check(
        self, args: list[str], lean_path: Path | None = None
    ) -> subprocess.CompletedProcess[str]:
        return run_checker(self.binary, args, lean_path or self.built, self.sysroot)

    def faithful(self, text: str) -> subprocess.CompletedProcess[str]:
        path = self.work / "edited.ndjson"
        path.write_text(text)
        return self.check(["faithful", "Probe", str(path), *self.targets])

    def assert_accepted(
        self, done: subprocess.CompletedProcess[str], constants: int
    ) -> None:
        self.assertEqual(
            (done.returncode, done.stdout, done.stderr),
            (
                0,
                f"export-check: faithful Probe: {constants} constants, 0 unreached\n",
                "",
            ),
        )


# Each case edits a fresh copy of the solution export; the value is the refusal reason.
Edit = Callable[[Export], None]


def _set(name: str, field: str, value: Callable[[Export], Any]) -> Edit:
    def edit(x: Export) -> None:
        x.find(name)[2][field] = value(x)

    return edit


def _copy_field(name: str, field: str, source: str) -> Edit:
    return _set(name, field, lambda x: x.find(source)[2][field])


def _node(name: str, kind: str, change: Callable[[Any], Any]) -> Edit:
    return lambda x: x.rewrite(name, "value", lambda k, _: k == kind, change)


def _level_arguments(x: Export) -> None:
    x.rewrite(
        "Probe.big_eq",
        "value",
        lambda kind, body: kind == "const" and len(body["us"]) == 1,
        lambda body: {**body, "us": [0]},
    )


def _theorem_as_axiom(x: Export) -> None:
    at, _, fields = x.find("Probe.ev_zero")
    kept = {key: fields[key] for key in ("name", "levelParams", "type")}
    x.lines[at] = {"axiom": {**kept, "isUnsafe": False}}


def _theorem_as_axiom_of_another_type(x: Export) -> None:
    at, _, fields = x.find("Probe.leaf_eq")
    x.lines[at] = {
        "axiom": {
            "name": fields["name"],
            "levelParams": fields["levelParams"],
            "type": x.find("Probe.ev_zero")[2]["type"],
            "isUnsafe": False,
        }
    }


def _axiom_as_theorem(x: Export) -> None:
    at, _, fields = x.find("propext")
    x.lines[at] = {
        "thm": {
            "name": fields["name"],
            "levelParams": fields["levelParams"],
            "type": fields["type"],
            "value": fields["type"],
            "all": [fields["name"]],
        }
    }


def _header_only(x: Export) -> None:
    del x.lines[1:]


def _duplicate(x: Export) -> None:
    at = x.find("Probe.big")[0]
    x.lines.insert(at, copy.deepcopy(x.lines[at]))


def _rule(change: Callable[[Export, Json], None]) -> Edit:
    return lambda x: change(x, x.find("Probe.S.rec")[2]["rules"][0])


def _drop_member(part: str, name: str) -> Edit:
    def edit(x: Export) -> None:
        at, _, fields = x.find(name)
        x.lines[at]["inductive"][part].remove(fields)

    return edit


def _child(name: str, field: str, kind: str, key: str) -> Edit:
    """Point one child of a `kind` node below `name`'s `field` at another expression."""
    return lambda x: x.rewrite(
        name,
        field,
        lambda k, _: k == kind,
        lambda body: {**body, key: 0 if body[key] else 1},
    )


def _other(name: str, field: str) -> Edit:
    """The next number, or the other boolean."""

    def change(x: Export) -> None:
        fields = x.find(name)[2]
        old = fields[field]
        fields[field] = not old if isinstance(old, bool) else old + 1

    return change


def _names(name: str, field: str, *names: str) -> Edit:
    return _set(name, field, lambda x: [x.name_index(n) for n in names])


def _constant_name(x: Export) -> None:
    x.rewrite(
        "Probe.ev_zero",
        "value",
        lambda kind, _: kind == "const",
        lambda body: {**body, "name": x.name_index("Nat.add")},
    )


def _projected_type(x: Export) -> None:
    x.rewrite(
        "Probe.S.val",
        "value",
        lambda kind, _: kind == "proj",
        lambda body: {**body, "typeName": x.name_index("Probe.Tree")},
    )


def _unused_node(kind: str, body: Callable[[Export], Any]) -> Edit:
    """Append a node no record uses, naming a constant that has no record."""

    def edit(x: Export) -> None:
        x.lines.append({"ie": len(x.exprs()), kind: body(x)})

    return edit


def _block_types(change: Callable[[Export, list[Json]], None]) -> Edit:
    def edit(x: Export) -> None:
        change(x, x.lines[x.find("Probe.S")[0]]["inductive"]["types"])

    return edit


REFUSALS: dict[str, tuple[Edit, str]] = {
    "theorem type": (
        _copy_field("Probe.leaf_eq", "type", "Probe.ev_zero"),
        "Probe.leaf_eq: type differs",
    ),
    "proof term": (
        _copy_field("Probe.leaf_eq", "value", "Probe.ev_zero"),
        "Probe.leaf_eq: value differs",
    ),
    "opaque value": (
        _set("Probe.ping", "value", lambda x: x.find("Probe.ping")[2]["type"]),
        "Probe.ping: value differs",
    ),
    "natural literal": (
        _node("Probe.big", "natVal", lambda n: str(int(n) + 1)),
        "Probe.big: value differs",
    ),
    "string literal": (
        _node("Probe.greeting", "strVal", lambda s: s + "!"),
        "Probe.greeting: value differs",
    ),
    "projection index": (
        _node("Probe.S.val", "proj", lambda p: {**p, "idx": p["idx"] + 1}),
        "Probe.S.val: value differs",
    ),
    "let value": (
        _node("Probe.doubled", "letE", lambda e: {**e, "value": e["type"]}),
        "Probe.doubled: value differs",
    ),
    "level arguments": (_level_arguments, "Probe.big_eq: value differs"),
    "axiom dropped": (
        lambda x: x.drop("propext"),
        "propext: target has no record",
    ),
    "theorem as axiom": (
        _theorem_as_axiom,
        "Probe.ev_zero: recorded as an axiom, the environment holds a theorem",
    ),
    "axiom as theorem": (
        _axiom_as_theorem,
        "propext: recorded as a theorem, the environment holds an axiom",
    ),
    "referenced definition dropped": (
        lambda x: x.drop("Probe.big"),
        "Probe.big: referenced but has no record",
    ),
    "header only": (_header_only, "Quot: target has no record"),
    "duplicated constant": (_duplicate, "Probe.big: recorded twice"),
    "universe parameter": (
        _set("Probe.ident", "levelParams", lambda x: [x.name_index("Probe")]),
        "Probe.ident: universe parameters differ",
    ),
    "reducibility hint": (
        _set("Probe.big", "hints", lambda _: "abbrev"),
        "Probe.big: reducibility hints differ",
    ),
    "reducibility height": (
        _set(
            "Probe.big",
            "hints",
            lambda x: {"regular": x.find("Probe.big")[2]["hints"]["regular"] + 1},
        ),
        "Probe.big: reducibility hints differ",
    ),
    "safety": (
        _set("Probe.big", "safety", lambda _: "partial"),
        "Probe.big: safety differs",
    ),
    "all of a definition": (
        _set("Probe.big", "all", lambda x: [x.find("Probe.big")[2]["name"]] * 2),
        "Probe.big: all differs",
    ),
    "quotient kind": (
        _set("Quot.lift", "kind", lambda _: "ind"),
        "Quot.lift: quotient kind differs",
    ),
    "inductive field": (
        _set("Probe.Tree", "numNested", lambda _: 0),
        "Probe.Tree: numNested differs",
    ),
    "constructor field": (
        _set("Probe.S.mk", "numFields", lambda _: 1),
        "Probe.S.mk: numFields differs",
    ),
    "recursor field": (
        _set("Probe.S.rec", "numMinors", lambda _: 2),
        "Probe.S.rec: numMinors differs",
    ),
    "recursor rule right-hand side": (
        _rule(lambda x, rule: rule.update(rhs=x.find("Probe.S.rec")[2]["type"])),
        "Probe.S.rec: rules differ",
    ),
    "recursor rule constructor": (
        _rule(lambda x, rule: rule.update(ctor=x.name_index("Probe"))),
        "Probe.S.rec: rules differ",
    ),
    "missing constructor": (
        _drop_member("ctors", "Probe.Ev.succ"),
        "Probe.Ev: the block's constructors differ from the environment's",
    ),
    "missing recursor": (
        _drop_member("recs", "Probe.Tree.rec_1"),
        "Probe.Tree: the block's recursors differ from the environment's",
    ),
    "missing type": (
        _drop_member("types", "Probe.Od"),
        "Probe.Ev: the block's types differ from the environment's",
    ),
    "lam type": (
        _child("Probe.doubled", "value", "lam", "type"),
        "Probe.doubled: value differs",
    ),
    "lam body": (
        _child("Probe.doubled", "value", "lam", "body"),
        "Probe.doubled: value differs",
    ),
    "forallE type": (
        _child("Probe.ident", "type", "forallE", "type"),
        "Probe.ident: type differs",
    ),
    "forallE body": (
        _child("Probe.ident", "type", "forallE", "body"),
        "Probe.ident: type differs",
    ),
    "letE type": (
        _child("Probe.doubled", "value", "letE", "type"),
        "Probe.doubled: value differs",
    ),
    "letE body": (
        _child("Probe.doubled", "value", "letE", "body"),
        "Probe.doubled: value differs",
    ),
    "application function": (
        _child("Probe.classValue", "value", "app", "fn"),
        "Probe.classValue: value differs",
    ),
    "application argument": (
        _child("Probe.classValue", "value", "app", "arg"),
        "Probe.classValue: value differs",
    ),
    "bound variable": (
        _node("Probe.ident", "bvar", lambda i: i + 1),
        "Probe.ident: value differs",
    ),
    "sort": (
        lambda x: x.rewrite(
            "Probe.ident", "type", lambda k, _: k == "sort", lambda _: 0
        ),
        "Probe.ident: type differs",
    ),
    "constant name": (
        _constant_name,
        "Probe.ev_zero: value differs",
    ),
    "projected type": (
        _projected_type,
        "Probe.S.val: value differs",
    ),
    "axiom isUnsafe": (
        _other("propext", "isUnsafe"),
        "propext: isUnsafe differs",
    ),
    "opaque isUnsafe": (
        _other("Probe.ping", "isUnsafe"),
        "Probe.ping: isUnsafe differs",
    ),
    "all of a theorem": (
        _names("Probe.addZeroLeft", "all", "Probe.addZeroLeft"),
        "Probe.addZeroLeft: all differs",
    ),
    "all of an opaque": (
        _names("Probe.ping", "all", "Probe.ping"),
        "Probe.ping: all differs",
    ),
    "recursor rule field count": (
        _rule(lambda _, rule: rule.update(nfields=rule["nfields"] + 1)),
        "Probe.S.rec: rules differ",
    ),
    "recursor rule missing": (
        lambda x: x.find("Probe.S.rec")[2]["rules"].clear(),
        "Probe.S.rec: rules differ",
    ),
    "inductive numParams": (
        _other("Probe.Ev", "numParams"),
        "Probe.Ev: numParams differs",
    ),
    "inductive numIndices": (
        _other("Probe.Ev", "numIndices"),
        "Probe.Ev: numIndices differs",
    ),
    "inductive isRec": (
        _other("Probe.Ev", "isRec"),
        "Probe.Ev: isRec differs",
    ),
    "inductive isReflexive": (
        _other("Probe.Ev", "isReflexive"),
        "Probe.Ev: isReflexive differs",
    ),
    "inductive isUnsafe": (
        _other("Probe.Ev", "isUnsafe"),
        "Probe.Ev: isUnsafe differs",
    ),
    "inductive all": (
        _names("Probe.Ev", "all", "Probe.Od", "Probe.Ev"),
        "Probe.Ev: all differs",
    ),
    "inductive ctors": (
        _names("Probe.Ev", "ctors", "Probe.Ev.succ", "Probe.Ev.zero"),
        "Probe.Ev: ctors differs",
    ),
    "constructor induct": (
        _set("Probe.S.mk", "induct", lambda x: x.name_index("Nat")),
        "Probe.S.mk: induct differs",
    ),
    "constructor cidx": (
        _other("Probe.S.mk", "cidx"),
        "Probe.S.mk: cidx differs",
    ),
    "constructor numParams": (
        _other("Probe.S.mk", "numParams"),
        "Probe.S.mk: numParams differs",
    ),
    "constructor isUnsafe": (
        _other("Probe.S.mk", "isUnsafe"),
        "Probe.S.mk: isUnsafe differs",
    ),
    "recursor all": (
        _names("Probe.S.rec", "all", "Nat"),
        "Probe.S.rec: all differs",
    ),
    "recursor numParams": (
        _other("Probe.S.rec", "numParams"),
        "Probe.S.rec: numParams differs",
    ),
    "recursor numIndices": (
        _other("Probe.S.rec", "numIndices"),
        "Probe.S.rec: numIndices differs",
    ),
    "recursor numMotives": (
        _other("Probe.S.rec", "numMotives"),
        "Probe.S.rec: numMotives differs",
    ),
    "recursor k": (
        _other("Probe.S.rec", "k"),
        "Probe.S.rec: k differs",
    ),
    "recursor isUnsafe": (
        _other("Probe.S.rec", "isUnsafe"),
        "Probe.S.rec: isUnsafe differs",
    ),
    "block without types": (
        _block_types(lambda _, types: types.clear()),
        "an inductive record with no types",
    ),
    "block of a definition": (
        _block_types(lambda x, types: types[0].update(name=x.name_index("Nat.add"))),
        "Nat.add: not an inductive type in the environment",
    ),
    "unused const node": (
        _unused_node("const", lambda x: {"name": x.name_index("Probe"), "us": []}),
        "Probe: referenced but has no record",
    ),
    "unused proj node": (
        _unused_node(
            "proj",
            lambda x: {"typeName": x.name_index("Probe"), "idx": 0, "struct": 0},
        ),
        "Probe: referenced but has no record",
    ),
    "literal under mdata": (
        _node("Probe.annotated", "natVal", lambda n: str(int(n) + 1)),
        "Probe.annotated: value differs",
    ),
    "projected term": (
        _child("Probe.S.val", "value", "proj", "struct"),
        "Probe.S.val: value differs",
    ),
    "kind is judged before type": (
        _theorem_as_axiom_of_another_type,
        "Probe.leaf_eq: recorded as an axiom, the environment holds a theorem",
    ),
    "constant the module lacks": (
        _set("Probe.big", "name", lambda x: x.name_index("Probe")),
        "Probe: not in the environment",
    ),
}


class FaithfulTests(CheckerCase):
    def test_accepts_the_unaltered_export(self) -> None:
        solution = Export.read(self.solution)
        recorded = solution.recorded()
        for name in (
            "Probe.Ev",
            "Probe.Od.rec",
            "Probe.Tree.rec_1",
            "Probe.S.mk",
            "Quot.mk",
            "Probe.big",
            "Probe.greeting",
            "Probe.isEven",
            "Probe.addZeroLeft",
            "Probe.ping",
            *THEOREMS,
        ):
            self.assertIn(name, recorded)
        names = solution.names()
        for used, unused in MUTUAL_PAIRS:
            every = [names[i] for i in solution.find(used)[2]["all"]]
            self.assertEqual(every, [used, unused])
            self.assertNotIn(unused, recorded)
        done = self.check(["faithful", "Probe", str(self.solution), *self.targets])
        self.assert_accepted(done, solution.count())

    def test_accepts_a_changed_binder_kind(self) -> None:
        edited = Export.read(self.solution)
        line = next(x for x in edited.lines if "forallE" in x)
        kind = line["forallE"]["binderInfo"]
        line["forallE"]["binderInfo"] = "implicit" if kind == "default" else "default"
        self.assertNotEqual(edited.text(), self.solution.read_text())
        self.assert_accepted(self.faithful(edited.text()), edited.count())

    def reencoded(self, emoji: str) -> str:
        """The solution export with the `escapes` literal written with every escape
        the reader knows, `emoji` as the JSON spelling of its last character."""
        written = r"\f\b\u0001\t\r\n\"\\\/" + emoji
        lines = self.solution.read_text().splitlines()
        at = next(
            at
            for at, line in enumerate(map(json.loads, lines))
            if line.get("strVal") == ESCAPES
        )
        index = json.loads(lines[at])["ie"]
        lines[at] = f'{{"ie":{index},"strVal":"{written}"}}'
        return "\n".join(lines) + "\n"

    def test_accepts_a_string_written_with_escapes(self) -> None:
        constants = Export.read(self.solution).count()
        for emoji in (r"\ud83d\ude00", r"\uD83D\uDE00"):
            with self.subTest(emoji):
                text = self.reencoded(emoji)
                self.assertNotEqual(text, self.solution.read_text())
                self.assert_accepted(self.faithful(text), constants)

    def test_refuses_a_surrogate_pair_off_by_one(self) -> None:
        done = self.faithful(self.reencoded(r"\ud83d\ude01"))
        self.assertEqual(
            (done.returncode, done.stdout),
            (
                1,
                "export-check: faithful Probe: refused: Probe.escapes: value differs\n",
            ),
        )

    def test_a_success_line_that_cannot_be_written_exits_2(self) -> None:
        with Path("/dev/full").open("w") as full:
            done = subprocess.run(
                [
                    str(self.binary),
                    "faithful",
                    "Probe",
                    str(self.solution),
                    *self.targets,
                ],
                env=_env(LEAN_PATH=str(self.built), LEAN_SYSROOT=str(self.sysroot)),
                stdout=full,
                stderr=subprocess.PIPE,
                check=False,
            )
        self.assertEqual(done.returncode, 2, done.stderr)

    def test_refusals(self) -> None:
        original = Export.read(self.solution)
        for label, (edit, reason) in REFUSALS.items():
            with self.subTest(label):
                edited = Export(copy.deepcopy(original.lines))
                edit(edited)
                done = self.faithful(edited.text())
                self.assertEqual(
                    (done.returncode, done.stdout, done.stderr),
                    (1, f"export-check: faithful Probe: refused: {reason}\n", ""),
                )


def _where(x: Export, holds: Callable[[Json], bool]) -> int:
    return next(at for at, line in enumerate(x.lines) if holds(line))


def _record_of(x: Export, kind: str) -> tuple[int, Json]:
    at = _where(x, lambda line: kind in line and len(line) == 1)
    return at, x.lines[at][kind]


def _hints(x: Export) -> tuple[int, Json]:
    at = _where(x, lambda line: isinstance(line.get("def", {}).get("hints"), dict))
    return at, x.lines[at]["def"]["hints"]


def _node_body(kind: str) -> Callable[[Export], tuple[int, Json]]:
    def find(x: Export) -> tuple[int, Json]:
        at = _where(x, lambda line: kind in line)
        return at, x.lines[at][kind]

    return find


def _member(part: str, name: str) -> Callable[[Export], tuple[int, Json]]:
    def find(x: Export) -> tuple[int, Json]:
        at, _, fields = x.find(name)
        if part == "rules":
            return at, fields["rules"][0]
        return at, fields

    return find


def _appended(line: Callable[[Export], Json], key: str) -> Callable[[Export], Any]:
    def find(x: Export) -> tuple[int, Json]:
        x.lines.append(line(x))
        return len(x.lines) - 1, x.lines[-1][key]

    return find


def _record(kind: str) -> Callable[[Export], tuple[int, Json]]:
    return lambda x: _record_of(x, kind)


# Every object the reader checks the key set of, with the name it reports.
OBJECTS: dict[str, Callable[[Export], tuple[int, Json]]] = {
    "str node": _node_body("str"),
    "num node": _appended(
        lambda x: {"in": len(x.names()), "num": {"pre": 0, "i": 0}}, "num"
    ),
    "const node": _node_body("const"),
    "app node": _node_body("app"),
    "lam node": _node_body("lam"),
    "forallE node": _node_body("forallE"),
    "letE node": _node_body("letE"),
    "proj node": _node_body("proj"),
    "hints": _hints,
    **{
        f"{kind} record": _record(kind)
        for kind in ("axiom", "def", "opaque", "thm", "quot")
    },
    "inductive record": lambda x: _record_of(x, "inductive"),
    "inductive type": _member("types", "Probe.S"),
    "constructor": _member("ctors", "Probe.S.mk"),
    "recursor": _member("recs", "Probe.S.rec"),
    "recursor rule": _member("rules", "Probe.S.rec"),
}


class ReaderTests(CheckerCase):
    """What the reader rejects before any constant is compared."""

    def lines(self) -> list[str]:
        return self.solution.read_text().splitlines()

    def first(self, key: str) -> tuple[int, Json]:
        """The first line holding `key`."""
        return next(
            (at, line)
            for at, line in enumerate(map(json.loads, self.lines()))
            if key in line
        )

    def replaced(self, at: int, line: Json | str) -> str:
        lines = self.lines()
        lines[at] = line if isinstance(line, str) else dump(line)
        return "\n".join(lines) + "\n"

    def assert_refused(self, text: str, reason: str) -> None:
        done = self.faithful(text)
        self.assertEqual(
            (done.returncode, done.stdout, done.stderr),
            (1, f"export-check: faithful Probe: refused: {reason}\n", ""),
        )

    def assert_no_judgment(self, text: str, reason: str) -> None:
        done = self.faithful(text)
        self.assertEqual(
            (done.returncode, done.stdout, done.stderr),
            (2, "", f"export-check: faithful Probe: no judgment: {reason}\n"),
        )

    def test_missing_key(self) -> None:
        at, line = self.first("app")
        del line["app"]["arg"]
        self.assert_refused(
            self.replaced(at, line), f"line {at + 1}: app node: missing key arg"
        )

    def test_missing_record_key(self) -> None:
        at, line = self.first("def")
        del line["def"]["hints"]
        self.assert_refused(
            self.replaced(at, line), f"line {at + 1}: def record: missing key hints"
        )

    def test_duplicate_key(self) -> None:
        at, _ = self.first("app")
        text = self.lines()[at].replace('"arg":', '"arg":0,"arg":')
        self.assert_refused(
            self.replaced(at, text), f"line {at + 1}: duplicate key arg"
        )

    def test_indices_out_of_order(self) -> None:
        for key, what in (("in", "name"), ("il", "level"), ("ie", "expression")):
            with self.subTest(key):
                at, line = self.first(key)
                expected = line[key]
                line[key] += 1
                self.assert_refused(
                    self.replaced(at, line),
                    f"line {at + 1}: {what} index {expected + 1} out of order",
                )

    def test_undefined_indices(self) -> None:
        for key, child, what in (
            ("const", "name", "name"),
            ("sort", None, "level"),
            ("app", "fn", "expression"),
        ):
            with self.subTest(what):
                at, line = self.first(key)
                if child is None:
                    line[key] = 10**9
                else:
                    line[key][child] = 10**9
                self.assert_refused(
                    self.replaced(at, line),
                    f"line {at + 1}: undefined {what} index 1000000000",
                )

    def test_invalid_json(self) -> None:
        for label, text in (
            ("unterminated", '{"ie":0,"bvar":0'),
            ("space", '{"ie": 0,"bvar":0}'),
            ("literal", '{"ie":0,"bvar":tru}'),
            ("surrogate", '{"ie":0,"strVal":"\\udc00"}'),
            ("lone high surrogate", '{"ie":0,"strVal":"\\ud800x"}'),
            ("high surrogate pair", '{"ie":0,"strVal":"\\ud800\\ud800"}'),
            ("unknown escape", '{"ie":0,"strVal":"\\x41"}'),
            ("digit that is not hex", '{"ie":0,"strVal":"\\u00g0"}'),
            ("high surrogate before U+E000", '{"ie":0,"strVal":"\\ud800\\ue000"}'),
            ("last low surrogate alone", '{"ie":0,"strVal":"\\udfff"}'),
            ("raw control character", '{"ie":0,"strVal":"\t"}'),
            ("number with a leading zero", '{"ie":00,"bvar":0}'),
            ("misspelled word", '{"ie":0,"bvar":trux}'),
        ):
            with self.subTest(label):
                at, _ = self.first("ie")
                done = self.faithful(self.replaced(at, text))
                self.assertEqual((done.returncode, done.stderr), (1, ""))
                self.assertRegex(
                    done.stdout,
                    rf"^export-check: faithful Probe: refused: line {at + 1}: "
                    r"invalid JSON at byte \d+\n$",
                )

    def test_invalid_utf8_is_not_silently_replaced(self) -> None:
        at, _ = self.first("ie")
        lines = self.solution.read_bytes().split(b"\n")
        lines[at] = lines[at][:-1] + b',"\xff":0}'
        path = self.work / "edited.ndjson"
        path.write_bytes(b"\n".join(lines))
        done = self.check(["faithful", "Probe", str(path), *self.targets])
        self.assertEqual((done.returncode, done.stderr), (1, ""))
        self.assertRegex(done.stdout, rf"refused: line {at + 1}: invalid JSON")

    def test_a_last_line_without_newline_is_read(self) -> None:
        text = self.solution.read_text().removesuffix("\n")
        self.assert_accepted(self.faithful(text), Export.read(self.solution).count())

    def test_trailing_bytes(self) -> None:
        at, _ = self.first("ie")
        self.assert_refused(
            self.replaced(at, self.lines()[at] + "{}"),
            f"line {at + 1}: trailing bytes",
        )

    def test_format_version(self) -> None:
        _, meta = self.first("meta")
        meta["meta"]["format"]["version"] = "3.2.0"
        self.assert_no_judgment(
            self.replaced(0, meta), "export format version 3.2.0, expected 3.1.0"
        )

    def test_no_meta(self) -> None:
        for label, text in (
            ("first line dropped", "\n".join(self.lines()[1:]) + "\n"),
            ("empty file", ""),
            ("not JSON", "olean\n"),
        ):
            with self.subTest(label):
                self.assert_no_judgment(text, "the first line is not a meta record")

    def test_second_meta(self) -> None:
        lines = self.lines()
        lines.insert(1, lines[0])
        self.assert_no_judgment("\n".join(lines) + "\n", "line 2: a second meta record")

    def test_unknown_record_kind(self) -> None:
        text = self.solution.read_text() + '{"macro":{}}\n'
        self.assert_no_judgment(
            text, f"line {len(self.lines()) + 1}: unknown record kind macro"
        )

    def test_unknown_values(self) -> None:
        for kind, key, value, what in (
            ("def", "safety", "total", "safety total"),
            ("def", "hints", "inline", "reducibility hint inline"),
            ("quot", "kind", "sound", "quotient kind sound"),
            ("forallE", "binderInfo", "auto", "binder kind auto"),
        ):
            with self.subTest(key):
                at, line = self.first(kind)
                line[kind][key] = value
                self.assert_no_judgment(
                    self.replaced(at, line), f"line {at + 1}: unknown {what}"
                )

    def test_unknown_key_in_every_object(self) -> None:
        original = Export.read(self.solution)
        for what, find in OBJECTS.items():
            with self.subTest(what):
                edited = Export(copy.deepcopy(original.lines))
                at, holder = find(edited)
                holder["extra"] = 0
                self.assert_no_judgment(
                    edited.text(), f"line {at + 1}: unknown key extra in {what}"
                )

    def test_unknown_key_in_the_meta_record(self) -> None:
        for what, path in (
            ("meta record", []),
            ("exporter", ["exporter"]),
            ("lean", ["lean"]),
            ("format", ["format"]),
        ):
            with self.subTest(what):
                _, line = self.first("meta")
                holder = line["meta"]
                for key in path:
                    holder = holder[key]
                holder["extra"] = 0
                self.assert_no_judgment(
                    self.replaced(0, line), f"unknown key extra in {what}"
                )

    def test_unknown_table_line(self) -> None:
        for key, what in (("in", "name"), ("il", "level"), ("ie", "expression")):
            at, line = self.first(key)
            index = {key: line[key]}
            for label, edited, reason in (
                (
                    "extra key",
                    {**line, "extra": 0},
                    f"unknown key extra in {what} node",
                ),
                (
                    "other kind",
                    {**index, "mvar": 0},
                    f"unknown {what} node kind mvar",
                ),
            ):
                with self.subTest(f"{what}: {label}"):
                    self.assert_no_judgment(
                        self.replaced(at, edited), f"line {at + 1}: {reason}"
                    )
            with self.subTest(f"{what}: no kind"):
                self.assert_refused(
                    self.replaced(at, index),
                    f"line {at + 1}: {what} node: missing key",
                )

    def test_empty_record(self) -> None:
        at, _ = self.first("def")
        self.assert_refused(self.replaced(at, {}), f"line {at + 1}: empty record")

    def test_extra_key_beside_a_record(self) -> None:
        at, line = self.first("def")
        self.assert_no_judgment(
            self.replaced(at, {**line, "extra": 0}),
            f"line {at + 1}: unknown key extra in record",
        )

    def test_wrong_value_in_a_node(self) -> None:
        for label, kind, key, value, reason in (
            ("lam name", "lam", "name", 10**9, "undefined name index 1000000000"),
            ("letE name", "letE", "name", 10**9, "undefined name index 1000000000"),
            ("letE nondep", "letE", "nondep", 0, "expected a boolean"),
        ):
            with self.subTest(label):
                at, line = self.first(kind)
                line[kind][key] = value
                self.assert_refused(self.replaced(at, line), f"line {at + 1}: {reason}")

    def test_a_maximum_of_three_levels(self) -> None:
        edited = Export.read(self.solution)
        levels = sum(1 for line in edited.lines if "il" in line)
        edited.lines.append({"il": levels + 1, "max": [0, 0, 0]})
        self.assert_refused(
            edited.text(),
            f"line {len(edited.lines)}: max node: expected two levels",
        )

    def test_malformed_lines(self) -> None:
        lines = self.lines()
        whole = "".join(f"{line}\n" for line in lines)
        node = f'{{"ie":{len(Export.read(self.solution).exprs())},'
        const = node + '"const":{"name":0,"us":'
        appended = len(lines) + 1
        for label, text, at, reason in (
            ("number", node + '"bvar":null}', appended, "expected a number"),
            ("string", node + '"strVal":0}', appended, "expected a string"),
            ("array", const + "0}}", appended, "expected an array"),
            ("object", '{"def":7}', appended, "def record: not an object"),
            ("line that is no object", "7", appended, "not an object"),
            ("empty line", "", appended, "invalid JSON at byte 0"),
            ("array closed by a brace", const + "[0}}}", appended, None),
            ("byte in place of the last newline", None, len(lines), "trailing bytes"),
        ):
            with self.subTest(label):
                edited = whole[:-1] + "}" if text is None else f"{whole}{text}\n"
                done = self.faithful(edited)
                self.assertEqual((done.returncode, done.stderr), (1, ""))
                expected = r"invalid JSON at byte \d+"
                if reason is not None:
                    expected = re.escape(reason)
                self.assertRegex(
                    done.stdout,
                    rf"^export-check: faithful Probe: refused: line {at}: "
                    rf"{expected}\n$",
                )

    def test_a_numeric_name_component_is_read(self) -> None:
        edited = Export.read(self.solution)
        index = edited.name_index("_private.Init.Prelude.0")
        line = next(x for x in edited.lines if x.get("in") == index)
        self.assertEqual(line["num"]["i"], 0)
        line["num"]["i"] = 1
        done = self.faithful(edited.text())
        self.assertEqual((done.returncode, done.stderr), (1, ""))
        self.assertRegex(
            done.stdout,
            r"^export-check: faithful Probe: refused: "
            r"_private\.Init\.Prelude\.1\.[^\n]+: not in the environment\n$",
        )

    def test_an_argument_that_is_no_name(self) -> None:
        args = ["faithful", "Probe", str(self.solution), *self.targets, ""]
        done = self.check(args)
        self.assertEqual(
            (done.returncode, done.stdout, done.stderr),
            (
                2,
                "",
                (
                    "export-check: faithful Probe: no judgment: "
                    "not a name among the arguments\n"
                ),
            ),
        )

    def test_natural_literals_are_canonical(self) -> None:
        for label, written in (
            ("underscore", "1_000"),
            ("leading zero", "007"),
            ("empty", ""),
            ("other digits", "\u0661"),
        ):
            with self.subTest(label):
                at, line = self.first("natVal")
                line["natVal"] = written
                self.assert_refused(
                    self.replaced(at, line),
                    f"line {at + 1}: natVal: not a natural number",
                )

    def test_control_characters_are_escaped(self) -> None:
        edited = Export.read(self.solution)
        line = next(x for x in edited.lines if x.get("str", {}).get("str") == "big")
        line["str"]["str"] = "b\ni\u2028g\u2029\x7f\x85"
        done = self.faithful(edited.text())
        self.assertEqual((done.returncode, done.stderr), (1, ""))
        self.assertEqual(done.stdout.count("\n"), 1)
        self.assertEqual(done.stdout.splitlines(), [done.stdout[:-1]])
        self.assertIn("\\u000a", done.stdout)
        for escaped in ("\\u2028", "\\u2029", "\\u007f", "\\u0085"):
            self.assertIn(escaped, done.stdout)

    def test_other_failures_are_no_judgment(self) -> None:
        export_path = str(self.solution)
        for label, args in (
            ("no arguments", []),
            ("no target", ["faithful", "Probe", export_path]),
            ("unknown mode", ["other", "Probe", export_path, "Nat"]),
            ("no module", ["faithful", "Absent", export_path, "Nat"]),
            ("no export", ["faithful", "Probe", f"{export_path}.none", "Nat"]),
        ):
            with self.subTest(label):
                done = self.check(args)
                self.assertEqual((done.returncode, done.stdout), (2, ""), done.stderr)


def _variant(directory: Path, module: str, old: str, new: str) -> Path:
    """The fixture module's source in `directory`, with its one `old` replaced."""
    text = (FIXTURE / f"{module}.lean").read_text()
    if text.count(old) != 1:
        raise AssertionError(f"{module}: {text.count(old)} occurrences of {old!r}")
    directory.mkdir()
    source = directory / f"{module}.lean"
    source.write_text(text.replace(old, new))
    return source


# The expression that makes the walk enter a pinned theorem's type.
PINNED_WALK = "namesIn #[c.type]"
PINNED = ",".join(THEOREMS)


class StatementsTests(CheckerCase):
    def statements(
        self,
        challenge: Path,
        pinned: str = PINNED,
        targets: list[str] | None = None,
        lean_path: Path | None = None,
        binary: Path | None = None,
    ) -> tuple[int, str, str]:
        done = run_checker(
            binary or self.binary,
            [
                "statements",
                "Probe",
                str(challenge),
                pinned,
                *(self.targets if targets is None else targets),
            ],
            lean_path or self.built,
            self.sysroot,
        )
        return done.returncode, done.stdout, done.stderr

    def export_of(self, source: Path, targets: list[str]) -> Path:
        """Compile `source` next to itself and export `targets` of it."""
        out = source.parent
        compile_fixture(self.bin_dir, source, out)
        path = out / f"{source.stem}.ndjson"
        return export(self.bin_dir, self.export_with, source.stem, targets, path)

    def accepted(self, export_path: Path) -> tuple[int, str, str]:
        constants = Export.read(export_path).count() - 1
        line = f"export-check: statements Probe: {constants} constants, 1 unreached\n"
        return 0, line, ""

    def refused(self, reason: str) -> tuple[int, str, str]:
        return 1, f"export-check: statements Probe: refused: {reason}\n", ""

    def no_judgment(self, reason: str) -> tuple[int, str, str]:
        return 2, "", f"export-check: statements Probe: no judgment: {reason}\n"

    def edited(self, edit: Edit) -> Path:
        x = Export.read(self.challenge)
        edit(x)
        path = self.work / "edited-challenge.ndjson"
        path.write_text(x.text())
        return path

    def test_accepts_the_unaltered_challenge(self) -> None:
        challenge = Export.read(self.challenge)
        names = challenge.names()
        every = [names[i] for i in challenge.find("Probe.addZeroLeft")[2]["all"]]
        self.assertEqual(every, ["Probe.addZeroLeft"])
        self.assertIn("sorryAx", challenge.recorded())
        self.assertEqual(self.statements(self.challenge), self.accepted(self.challenge))

    def test_refusals_of_edited_exports(self) -> None:
        for label, edit, reason in (
            (
                "universe parameters of a pinned theorem",
                _set("Probe.ev_zero", "levelParams", lambda x: [x.name_index("Probe")]),
                "Probe.ev_zero: universe parameters differ",
            ),
            (
                "reached constant without a record",
                lambda x: x.drop("Probe.big"),
                "Probe.big: not in the challenge export",
            ),
            ("constant recorded twice", _duplicate, "Probe.big: recorded twice"),
            (
                "block record missing a recursor",
                _drop_member("recs", "Probe.Tree.rec_1"),
                "Probe.Tree: the block's recursors differ from the environment's",
            ),
        ):
            with self.subTest(label):
                self.assertEqual(
                    self.statements(self.edited(edit)), self.refused(reason)
                )

    def test_refusals_of_other_challenges(self) -> None:
        for label, old, new, reason in (
            (
                "pinned statement",
                "annotated = 7 :=",
                "annotated = 8 :=",
                "Probe.annotated_eq: type differs",
            ),
            (
                "pinned theorem that is an axiom in the challenge",
                "theorem ev_zero : Ev 0 := sorry",
                "axiom ev_zero : Ev 0",
                "Probe.ev_zero: not a theorem in the challenge",
            ),
            (
                "reached definition",
                "123456789012345678901234567890\n\ndef",
                "123456789012345678901234567891\n\ndef",
                "Probe.big: value differs",
            ),
            (
                "structure differing in a constructor's field type only",
                "h : val > 0",
                "h : val > 5",
                "Probe.S.mk: type differs",
            ),
        ):
            with self.subTest(label):
                directory = self.work / label.replace(" ", "-")
                source = _variant(directory, "ProbeChallenge", old, new)
                challenge = self.export_of(source, self.targets)
                self.assertEqual(self.statements(challenge), self.refused(reason))

    def test_an_unpinned_target_is_compared_whole(self) -> None:
        targets = [*self.targets, "Probe.lonely"]
        same = _variant(self.work / "same", "ProbeChallenge", "lonely", "lonely")
        challenge = self.export_of(same, targets)
        self.assertEqual(
            self.statements(challenge, targets=targets), self.accepted(challenge)
        )
        other = _variant(
            self.work / "other",
            "ProbeChallenge",
            "lonely : Nat := 1",
            "lonely : Nat := 2",
        )
        self.assertEqual(
            self.statements(self.export_of(other, targets), targets=targets),
            self.refused("Probe.lonely: value differs"),
        )

    def test_a_pinned_theorem_absent_from_the_solution(self) -> None:
        source = _variant(
            self.work / "absent",
            "ProbeChallenge",
            "end Probe",
            "theorem extra : True := sorry\n\nend Probe",
        )
        targets = [*self.targets, "Probe.extra"]
        self.assertEqual(
            self.statements(
                self.export_of(source, targets), f"{PINNED},Probe.extra", targets
            ),
            self.refused("Probe.extra: not in the environment"),
        )

    def test_a_pinned_theorem_that_is_an_axiom_in_the_solution(self) -> None:
        source = _variant(
            self.work / "solution-axiom",
            "Probe",
            "theorem ev_zero : Ev 0 := .zero",
            "axiom ev_zero : Ev 0",
        )
        compile_fixture(self.bin_dir, source, source.parent)
        self.assertEqual(
            self.statements(self.challenge, lean_path=source.parent),
            self.refused("Probe.ev_zero: not a theorem in the solution"),
        )

    def test_a_target_without_a_record(self) -> None:
        self.assertEqual(
            self.statements(self.challenge, targets=[*self.targets, "Probe.lonely"]),
            self.refused("Probe.lonely: not in the challenge export"),
        )

    def test_a_pinned_name_that_is_no_theorem(self) -> None:
        self.assertEqual(
            self.statements(
                self.challenge, f"{PINNED},Nat", targets=[*self.targets, "Nat"]
            ),
            self.refused("Nat: not a theorem in the challenge"),
        )

    def test_a_pinned_theorem_that_is_not_a_target(self) -> None:
        self.assertEqual(
            self.statements(self.challenge, f"{PINNED},Probe.lonely"),
            self.no_judgment("Probe.lonely: a pinned theorem that is not a target"),
        )

    def test_the_first_unreached_record_is_named(self) -> None:
        kept = [t for t in THEOREMS if t != "Probe.leaf_eq"]
        self.assertEqual(
            self.statements(self.challenge, ",".join(kept), standard_targets() + kept),
            self.no_judgment("Probe.Tree: unreached, and only sorryAx may be"),
        )

    def test_a_reached_sorry_axiom_is_no_judgment(self) -> None:
        self.assertEqual(
            self.statements(self.challenge, targets=[*self.targets, "sorryAx"]),
            self.no_judgment("sorryAx is not the one unreached record"),
        )

    def test_a_walk_that_skips_pinned_types_is_no_judgment(self) -> None:
        text = SOURCE.read_text()
        self.assertEqual(text.count(PINNED_WALK), 1)
        directory = self.work / "weakened"
        directory.mkdir()
        weakened = text.replace(PINNED_WALK, "#[]")
        binary = build_checker(self.bin_dir, directory, weakened, "-O0")
        code, out, err = self.statements(self.challenge, binary=binary)
        self.assertEqual((code, out), (2, ""), err)
        self.assertIn(": unreached, and only sorryAx may be", err)

    def test_the_format_is_judged_as_in_faithful_mode(self) -> None:
        def newer(x: Export) -> None:
            x.lines[0]["meta"]["format"]["version"] = "3.2.0"

        self.assertEqual(
            self.statements(self.edited(newer)),
            self.no_judgment("export format version 3.2.0, expected 3.1.0"),
        )


# Constants that each sit in one place of a forged term.
IN_VALUE = [
    "function",
    "argument",
    "lamType",
    "lamBody",
    "piType",
    "piBody",
    "letType",
    "letValue",
    "letBody",
    "noted",
    "projected",
]
IN_TYPES = ["inductiveType", "constructorType", "recursorType"]
# A module no elaborator would write: `Forge.lean` rewrites constants of its .olean.
FORGED = (
    """namespace Forged
"""
    + "".join(f"axiom {name} : Nat\n" for name in IN_VALUE + IN_TYPES)
    + """\
inductive X : Prop where
  | x : X
inductive Y : Type where
  | y : Y
mutual
inductive A : Prop where
  | a : B → A
inductive B : Prop where
  | b : A → B
end
structure P where
  val : Nat
axiom lonely : Nat
inductive Marker : Prop
axiom uses : Marker → True
def projects : Nat → Nat := fun n => n
theorem t : True := True.intro
end Forged
"""
)

FORGE = """import Lean
open Lean

def edit (data : ModuleData) (name : Name) (f : ConstantInfo → ConstantInfo) :
    ModuleData :=
  { data with constants := data.constants.map fun c =>
      if c.name == name then f c else c }

def induct (all : List Name) : ConstantInfo → ConstantInfo
  | .inductInfo v => .inductInfo { v with all }
  | c => c

def recursor (f : RecursorVal → RecursorVal) : ConstantInfo → ConstantInfo
  | .recInfo v => .recInfo (f v)
  | c => c

def rules (f : RecursorRule → RecursorRule) : ConstantInfo → ConstantInfo :=
  recursor fun v => { v with rules := v.rules.map f }

def main (args : List String) : IO Unit := do
  let [source, out] := args | throw (IO.userError "usage: <olean> <directory>")
  let (data, _) ← readModuleData source
  let write (label : String) (forged : ModuleData) : IO Unit := do
    let directory := System.FilePath.mk out / label
    IO.FS.createDirAll directory
    saveModuleData (directory / "Forged.olean") `Forged forged
  let some (.recInfo yRec) := data.constants.find? (·.name == `Forged.Y.rec)
    | throw (IO.userError "no Forged.Y.rec")
  let evil := ConstantInfo.recInfo
    { yRec with name := `Forged.Y.evil, all := [`Forged.X, `Forged.Y] }
  write "honest" data
  write "extra-recursor" { data with
    constNames := data.constNames.push evil.name
    constants := data.constants.push evil }
  write "type-all" (edit data `Forged.B (induct [`Forged.B, `Forged.X]))
  write "induct" (edit data `Forged.Y.y fun
    | .ctorInfo v => .ctorInfo { v with induct := `Forged.X }
    | c => c)
  write "recursor-all" (edit data `Forged.Y.rec
    (recursor fun v => { v with all := [`Forged.Y, `Forged.X] }))
  write "rule-constructor" (edit data `Forged.Y.rec
    (rules fun r => { r with ctor := `Forged.X.x }))
  write "rule-rhs" (edit data `Forged.Y.rec
    (rules fun r => { r with rhs := .const `Forged.lonely [] }))
  let body := Expr.proj `Forged.P 0 (Expr.bvar 0)
  let projection := Expr.lam `n (Expr.const `Nat []) body BinderInfo.default
  write "projection" (edit data `Forged.projects fun
    | .defnInfo v => .defnInfo { v with value := projection }
    | c => c)
  let at_ (name : String) := Expr.const (Name.str `Forged name) []
  let tree := #[
    Expr.lam `n (at_ "lamType") (at_ "lamBody") BinderInfo.default,
    Expr.forallE `n (at_ "piType") (at_ "piBody") BinderInfo.default,
    Expr.letE `n (at_ "letType") (at_ "letValue") (at_ "letBody") false,
    Expr.mdata {} (at_ "noted"),
    Expr.proj `Forged.P 0 (at_ "projected"),
    at_ "argument"].foldl Expr.app (at_ "function")
  write "positions" (edit data `Forged.projects fun
    | .defnInfo v => .defnInfo { v with value := tree }
    | c => c)
  let typed := edit data `Forged.Y fun
    | .inductInfo v => .inductInfo { v with type := at_ "inductiveType" }
    | c => c
  let typed := edit typed `Forged.Y.y fun
    | .ctorInfo v => .ctorInfo { v with type := at_ "constructorType" }
    | c => c
  write "types" (edit typed `Forged.Y.rec
    (recursor fun v => { v with type := at_ "recursorType" }))
"""

# (forged module, the target that leads to the forged constant, the name left unrecorded)
TYPE_ALL = ("type-all", "Forged.A", "Forged.X")
# The exporter writes one `all` for the block's types; this says what B holds.
B_NAMES_X = _names("Forged.B", "all", "Forged.B", "Forged.X")
UNRECORDED = [
    ("induct", "Forged.Y", "Forged.X"),
    ("recursor-all", "Forged.Y", "Forged.X"),
    ("rule-constructor", "Forged.Y", "Forged.X.x"),
]
# The same, where the exporter does record the constant: reached only through the one
# place the case names.
RECORDED = [
    ("honest", "Forged.uses", ["Marker"]),
    ("rule-rhs", "Forged.Y", ["lonely"]),
    ("projection", "Forged.projects", ["P"]),
    ("positions", "Forged.projects", [*IN_VALUE, "P"]),
    ("types", "Forged.Y", IN_TYPES),
]


class ForgedTests(CheckerCase):
    """Environments only a forged .olean can hold, exported by the real exporter."""

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        (cls.work / "Forged.lean").write_text(FORGED)
        (cls.work / "Forge.lean").write_text(FORGE)
        compile_fixture(cls.bin_dir, cls.work / "Forged.lean", cls.work)
        _run(
            [
                str(cls.bin_dir / "lean"),
                "--run",
                "Forge.lean",
                "Forged.olean",
                "forged",
            ],
            cls.work,
            _env(),
        )

    def export_forged(
        self, label: str, targets: list[str], edit: Edit | None = None
    ) -> Path:
        path = self.work / "forged" / label / "Forged.ndjson"
        export(self.bin_dir, self.export_with, "Forged", targets, path)
        if edit is not None:
            x = Export.read(path)
            edit(x)
            path.write_text(x.text())
        return path

    def run_forged(self, args: list[str], path: Path) -> tuple[int, str, str]:
        done = self.check(args, path.parent)
        return done.returncode, done.stdout, done.stderr

    def faithful_forged(
        self, label: str, targets: list[str], edit: Edit | None = None
    ) -> tuple[int, str, str]:
        path = self.export_forged(label, targets, edit)
        return self.run_forged(["faithful", "Forged", str(path), *targets], path)

    def statements_forged(
        self, label: str, target: str, edit: Edit | None = None
    ) -> tuple[Path, tuple[int, str, str]]:
        """`statements` of the module against its own export; `sorryAx` is exported to
        be the one unreached record."""
        targets = ["Forged.t", target, "Bool"]
        path = self.export_forged(label, [*targets, "sorryAx"], edit)
        args = ["statements", "Forged", str(path), "Forged.t", *targets]
        return path, self.run_forged(args, path)

    def test_an_extra_recursor_of_the_block(self) -> None:
        refused = "export-check: faithful Forged: refused: "
        # as exported: the exporter records the extra recursor, and its `all` names X
        self.assertEqual(
            self.faithful_forged("extra-recursor", ["Forged.Y"]),
            (1, f"{refused}Forged.X: referenced but has no record\n", ""),
        )
        # and an export that leaves it out, which the block's recursor set refuses
        self.assertEqual(
            self.faithful_forged(
                "extra-recursor",
                ["Forged.Y"],
                _drop_member("recs", "Forged.Y.evil"),
            ),
            (
                1,
                (
                    f"{refused}Forged.Y: the block's recursors differ from the "
                    "environment's\n"
                ),
                "",
            ),
        )

    def test_a_name_without_a_record(self) -> None:
        for label, target, missing in [TYPE_ALL, *UNRECORDED]:
            edit = B_NAMES_X if label == TYPE_ALL[0] else None
            with self.subTest(label, mode="faithful"):
                self.assertEqual(
                    self.faithful_forged(label, [target], edit),
                    (
                        1,
                        (
                            "export-check: faithful Forged: refused: "
                            f"{missing}: referenced but has no record\n"
                        ),
                        "",
                    ),
                )

    def test_statements_reach_every_name(self) -> None:
        for label, target, missing in UNRECORDED:
            with self.subTest(label):
                self.assertEqual(
                    self.statements_forged(label, target)[1],
                    (
                        1,
                        (
                            "export-check: statements Forged: refused: "
                            f"{missing}: not in the challenge export\n"
                        ),
                        "",
                    ),
                )

    def test_statements_reach_the_all_of_every_type(self) -> None:
        label, target, missing = TYPE_ALL
        self.assertEqual(
            self.statements_forged(label, target, B_NAMES_X)[1],
            (
                1,
                (
                    "export-check: statements Forged: refused: "
                    f"{missing}: not in the challenge export\n"
                ),
                "",
            ),
        )

    def test_statements_follow_a_name_to_its_record(self) -> None:
        for label, target, reached in RECORDED:
            with self.subTest(label):
                path, done = self.statements_forged(label, target)
                x = Export.read(path)
                self.assertLessEqual(
                    {f"Forged.{name}" for name in reached}, x.recorded()
                )
                line = (
                    f"export-check: statements Forged: {x.count() - 1} constants, "
                    "1 unreached\n"
                )
                self.assertEqual(done, (0, line, ""))


# Writes compiled files no build of Lean source produces: the audit's `.olean` files
# come from an untrusted build.
PARTS_WRITER = """import Lean
open Lean

def held : ConstantInfo :=
  .axiomInfo { name := `held, levelParams := [], type := .sort .zero, isUnsafe := false }

def data (isModule : Bool) (names : Array Name) (constants : Array ConstantInfo) :
    ModuleData :=
  { isModule, imports := #[], constNames := names, constants, extraConstNames := #[],
    entries := #[] }

#eval saveModuleData "NameOnly.olean" `NameOnly (data false #[`held] #[])
#eval saveModuleData "ConstantOnly.olean" `ConstantOnly (data false #[] #[held])
#eval saveModuleDataParts `BaseOnly #[
  ("BaseOnly.olean", data true #[`held] #[held]),
  ("BaseOnly.olean.server", data true #[] #[]),
  ("BaseOnly.olean.private", data true #[] #[])]
#eval saveModuleData "Stray.olean" `Stray (data false #[] #[])
#eval saveModuleData "Stray.olean.private" `Stray (data false #[] #[])
"""


class EmptyTests(CheckerCase):
    """`empty` mode: whether a module's own compiled data holds any constant."""

    SOURCES: ClassVar[dict[str, str]] = {
        "Nothing": "",
        "Plain": "theorem t : True := trivial\n",
        "Hidden": "module\n\nprivate theorem t : True := trivial\n",
        "Vacant": "module\n",
        "Parts": PARTS_WRITER,
    }

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        for name, text in cls.SOURCES.items():
            source = cls.work / f"{name}.lean"
            source.write_text(text)
            compile_fixture(cls.bin_dir, source, cls.work)

    def assert_judged(self, module: str, code: int, verdict: str) -> None:
        done = self.check(["empty", module], self.work)
        self.assertEqual(
            (done.returncode, done.stdout, done.stderr),
            (code, f"export-check: empty {module}: {verdict}\n", ""),
        )

    def assert_unjudged(self, args: list[str], reason: str, path: Path) -> None:
        done = self.check(args, path)
        self.assertEqual((done.returncode, done.stdout), (2, ""), done.stderr)
        self.assertIn(reason, done.stderr)

    def without_part(self, module: str, part: str) -> Path:
        """A copy of one module's compiled parts, one of them left out."""
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        out = Path(tmp.name)
        for path in self.work.glob(f"{module}.olean*"):
            if path.name != part:
                shutil.copy(path, out / path.name)
        return out

    def test_a_module_without_declarations(self) -> None:
        self.assert_judged("Nothing", 0, "0 constants")

    def test_a_theorem(self) -> None:
        self.assert_judged("Plain", 1, "refused: 1 constants")

    def test_a_private_theorem_of_a_module_file(self) -> None:
        self.assert_judged("Hidden", 1, "refused: 1 constants")

    def test_a_module_file_without_declarations(self) -> None:
        self.assert_judged("Vacant", 0, "0 constants")

    def test_a_missing_part(self) -> None:
        for module in ("Hidden", "Vacant"):
            for part in (f"{module}.olean.server", f"{module}.olean.private"):
                with self.subTest(part):
                    self.assertTrue((self.work / part).exists())
                    self.assert_unjudged(
                        ["empty", module],
                        "no judgment: 2 compiled parts, expected 3",
                        self.without_part(module, part),
                    )

    def test_the_parts_are_counted_before_they_are_loaded(self) -> None:
        out = self.without_part("Hidden", "Hidden.olean.server")
        (out / "Hidden.olean.private").write_bytes(b"junk")
        self.assert_unjudged(
            ["empty", "Hidden"], "no judgment: 2 compiled parts, expected 3", out
        )

    def test_a_name_without_its_constant(self) -> None:
        self.assert_judged("NameOnly", 1, "refused: 1 constants")

    def test_a_constant_without_its_name(self) -> None:
        self.assert_judged("ConstantOnly", 1, "refused: 1 constants")

    def test_a_constant_in_the_base_part_only(self) -> None:
        self.assert_judged("BaseOnly", 1, "refused: 1 constants")

    def test_a_part_too_many(self) -> None:
        self.assert_unjudged(
            ["empty", "Stray"],
            "no judgment: 2 compiled parts, expected 1",
            self.work,
        )

    def test_a_missing_module(self) -> None:
        self.assert_unjudged(["empty", "Absent"], "no judgment: ", self.work)

    def test_no_module_name(self) -> None:
        self.assert_unjudged(["empty", ""], "not a name", self.work)

    def test_a_wrong_argument_count(self) -> None:
        for args in (["empty"], ["empty", "Nothing", "Plain"]):
            with self.subTest(args):
                self.assert_unjudged(args, "usage: ", self.work)


class ClosureTests(CheckerCase):
    """`closure` mode: every module reachable by imports, as `.olean` paths."""

    # `Under` is a private import of `Mid`, which an importer of `Top` does not load;
    # `Deep` is reached twice.
    SOURCES: ClassVar[dict[str, str]] = {
        "Deep": "module\n",
        "Under": "module\n",
        "Hidden": "module\n",
        "Staged": "module\n",
        "Bare": "module\n",
        "Mid": "module\n\npublic import Deep\nimport Under\n",
        "Top": (
            "module\n\npublic import Mid\npublic import Deep\n"
            "import Hidden\nmeta import Staged\n"
        ),
        "Legacy": "import Top\n",
    }

    @classmethod
    def setUpClass(cls) -> None:
        super().setUpClass()
        for name, text in cls.SOURCES.items():
            source = cls.work / f"{name}.lean"
            source.write_text(text)
            _run(
                [
                    str(cls.bin_dir / "lean"),
                    "-R",
                    str(cls.work),
                    "-o",
                    str(cls.work / f"{name}.olean"),
                    str(source),
                ],
                cls.work,
                _env(LEAN_PATH=str(cls.work)),
            )

    def closure(self, module: str) -> list[str]:
        done = self.check(["closure", module], self.work)
        self.assertEqual((done.returncode, done.stderr), (0, ""), done.stdout)
        header, *paths = done.stdout.splitlines()
        self.assertEqual(
            header, f"export-check: closure {module}: {len(paths)} modules"
        )
        self.assertEqual(paths, sorted(set(paths)))
        return paths

    def split(self, module: str) -> tuple[set[str], set[str]]:
        """The closure's fixture modules by name, and the rest, which is core's."""
        paths = [Path(path) for path in self.closure(module)]
        ours = {path.stem for path in paths if path.parent == self.work}
        return ours, {str(path) for path in paths if path.parent != self.work}

    def test_every_kind_of_import_once_and_core(self) -> None:
        ours, core = self.split("Top")
        self.assertEqual(ours, {"Top", "Mid", "Deep", "Under", "Hidden", "Staged"})
        bare, bare_core = self.split("Bare")
        self.assertEqual((bare, core), ({"Bare"}, bare_core))
        lib = self.sysroot / "lib" / "lean"
        for name in ("Init.olean", "Init/Prelude.olean"):
            self.assertIn(str(lib / name), core)

    def test_a_file_outside_the_module_system(self) -> None:
        ours, core = self.split("Legacy")
        self.assertEqual(ours, self.split("Top")[0] | {"Legacy"})
        self.assertLessEqual(self.split("Bare")[1], core)

    def broken(self, name: str, content: bytes | None) -> Path:
        """A copy of the compiled modules with one file removed or rewritten."""
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        out = Path(tmp.name)
        shutil.copytree(self.work, out, dirs_exist_ok=True)
        (out / name).unlink()
        if content is not None:
            (out / name).write_bytes(content)
        return out

    def assert_unjudged(self, args: list[str], reason: str, path: Path) -> None:
        done = self.check(args, path)
        self.assertEqual((done.returncode, done.stdout), (2, ""), done.stderr)
        self.assertIn(reason, done.stderr)

    def test_a_module_that_cannot_be_read(self) -> None:
        for label, module, path in (
            ("no file", "Absent", self.work),
            ("an import without a file", "Top", self.broken("Under.olean", None)),
            ("not compiled data", "Top", self.broken("Under.olean", b"no")),
        ):
            with self.subTest(label):
                args = ["closure", module]
                self.assert_unjudged(args, "no judgment: ", path)

    def test_a_path_that_is_not_one_line(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        out = Path(tmp.name) / "a\nb"
        shutil.copytree(self.work, out)
        self.assert_unjudged(["closure", "Top"], "not one line", out)

    def test_no_module_name_and_a_wrong_argument_count(self) -> None:
        self.assert_unjudged(["closure", ""], "not a name", self.work)
        for args in (["closure"], ["closure", "Top", "Mid"]):
            with self.subTest(args):
                self.assert_unjudged(args, "usage: ", self.work)


# Every class of cases above; the driver below runs each again per audited toolchain.
CHECKER_CLASSES = tuple(CheckerCase.__subclasses__())


class OtherToolchainTests(unittest.TestCase):
    """Every case of every checker class, under each other audited toolchain."""

    def test_every_checker_case(self) -> None:
        toolchains = _audited_toolchains()
        if not toolchains:
            self.skipTest("no audits/*/audit.json pins a toolchain but the root one")
        cache_root = Path.home() / ".cache" / "math-proofs"
        for toolchain, family in toolchains.items():
            with self.subTest(toolchain):
                _, exporter = _audited_tools(toolchain, family, cache_root)
                problems: list[str] = []
                for base in CHECKER_CLASSES:
                    problems += self.run_cases(base, toolchain, exporter)
                if problems:
                    self.fail("\n\n".join(problems))
                print(f"covered {toolchain}", file=sys.stderr)

    def run_cases(
        self, base: type[CheckerCase], toolchain: str, exporter: Path
    ) -> list[str]:
        """Run `base`'s cases on `toolchain` and return what went wrong.

        The class is made here, so that discovery
        does not find it and run it a second time; and it is run by hand, because a
        nested suite would run this module's cleanups under the outer one."""
        overrides = {
            "toolchain": toolchain,
            "exporter": exporter,
            # the root toolchain's absence says nothing about this one
            "__unittest_skip__": False,
        }
        case = type(f"{base.__name__}[{toolchain}]", (base,), overrides)
        names = unittest.TestLoader().getTestCaseNames(case)
        result = unittest.TestResult()

        def set_up() -> None:
            case.setUpClass()

        set_up.__name__ = f"{case.__name__}.setUpClass"
        # `tearDownClass` is not called, because no class here defines one
        try:
            # run as a case of its own, so that whatever it raises is reported with
            # the rest: raised here, it would lose what earlier classes found, and a
            # `SkipTest` would end the toolchain green
            unittest.FunctionTestCase(set_up).run(result)
            if result.wasSuccessful() and not result.skipped:
                for name in names:
                    case(name).run(result)
        finally:
            case.doClassCleanups()
        problems = [
            f"{case.__name__}: class cleanup: "
            + "".join(traceback.format_exception(*error))
            for error in case.tearDown_exceptions
        ]
        if not names:
            problems.append(f"{case.__name__}: no test cases")
        problems += [f"{test}: skipped: {reason}" for test, reason in result.skipped]
        if not result.wasSuccessful():
            failed = result.errors + result.failures
            problems += [f"{test}: {trace}" for test, trace in failed]
            problems += [
                f"{test}: unexpected success" for test in result.unexpectedSuccesses
            ]
        return problems


class ToolchainResolutionTests(unittest.TestCase):
    """Needs no toolchain."""

    def test_looking_for_a_toolchain_runs_nothing(self) -> None:
        with (
            tempfile.TemporaryDirectory() as empty,
            mock.patch.dict(os.environ, {"ELAN_HOME": empty, "CI": "true"}),
            mock.patch.object(subprocess, "run") as run,
        ):
            self.assertIsNone(_toolchain_bin(ROOT_TOOLCHAIN))
            run.assert_not_called()

    def test_outside_ci_a_missing_toolchain_is_not_installed(self) -> None:
        with (
            tempfile.TemporaryDirectory() as empty,
            mock.patch.dict(os.environ, {"ELAN_HOME": empty, "CI": ""}),
            mock.patch.object(subprocess, "run") as run,
        ):
            self.assertIsNone(_required_toolchain_bin(ROOT_TOOLCHAIN))
            run.assert_not_called()


# A toolchain below v4.35.0, whose exporter the audit tool builds, and the first release
# that ships `leanexport`.
OLD = "leanprover/lean4:v4.34.1"
NEW = "leanprover/lean4:v4.35.0"


class AuditedToolchainTests(unittest.TestCase):
    """Finding the other audited toolchains and their exporters. Needs no toolchain."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.elan = Path(tmp.name) / "elan"
        self.cache = Path(tmp.name) / "cache"
        self.repo = Path(tmp.name) / "repo"
        env = mock.patch.dict(os.environ, {"ELAN_HOME": str(self.elan), "CI": "true"})
        env.start()
        self.addCleanup(env.stop)
        # nothing may be run, so nothing can install a toolchain
        run = mock.patch.object(subprocess, "run", side_effect=AssertionError("ran"))
        run.start()
        self.addCleanup(run.stop)

    def installed(self, toolchain: str) -> Path:
        name = toolchain.replace("/", "--").replace(":", "---")
        bin_dir = self.elan / "toolchains" / name / "bin"
        bin_dir.mkdir(parents=True)
        (bin_dir / "lean").touch()
        return bin_dir

    def pinned_dir(self, commit: str | None = None) -> Path:
        """Where the audit tool builds the pinned lean4export, or `commit`'s."""
        pin = audit_external.load_tools(TOOLS_JSON, OLD).lean4export
        assert pin is not None
        if commit is not None:
            pin = dataclasses.replace(pin, commit=commit)
        return audit_external.tool_dir(self.cache, OLD, "lean4export", pin)

    def build(self, commit: str | None = None, stamped: bool = True) -> Path:
        directory = self.pinned_dir(commit)
        path = directory / ".lake" / "build" / "bin" / "lean4export"
        path.parent.mkdir(parents=True)
        path.write_text("built")
        if stamped:
            stamp = audit_external.file_sha256(path) + "\n"
            (directory / audit_external.STAMP).write_text(stamp)
        return path

    def missing_build(self) -> str:
        return (
            f"{OLD}: exporter missing, no stamped build of the pinned lean4export in "
            f"{self.pinned_dir()}; run `make audit FAMILY=beal`"
        )

    def skipped(self, toolchain: str) -> str:
        with self.assertRaises(unittest.SkipTest) as caught:
            _audited_tools(toolchain, "beal", self.cache)
        return str(caught.exception)

    def test_the_root_toolchain_is_left_out(self) -> None:
        for family, toolchain in (("a", ROOT_TOOLCHAIN), ("b", OLD), ("c", OLD)):
            directory = self.repo / "audits" / family
            directory.mkdir(parents=True)
            (directory / "audit.json").write_text(dump({"toolchain": toolchain}))
        self.assertEqual(_audited_toolchains(self.repo), {OLD: "b"})

    def test_a_missing_toolchain(self) -> None:
        self.assertEqual(
            self.skipped(OLD),
            f"{OLD}: toolchain not installed; run `elan toolchain install {OLD}`",
        )

    def test_a_missing_exporter(self) -> None:
        self.installed(OLD)
        self.assertEqual(self.skipped(OLD), self.missing_build())

    def test_another_commits_build_is_ignored(self) -> None:
        bin_dir = self.installed(OLD)
        self.build("a" * 40)
        self.assertEqual(self.skipped(OLD), self.missing_build())
        pinned = self.build()
        self.assertEqual(_audited_tools(OLD, "beal", self.cache), (bin_dir, pinned))

    def test_an_unstamped_or_altered_exporter_is_missing(self) -> None:
        self.installed(OLD)
        path = self.build(stamped=False)
        self.assertEqual(self.skipped(OLD), self.missing_build())
        stamp = self.pinned_dir() / audit_external.STAMP
        stamp.write_text(audit_external.file_sha256(path) + "\n")
        path.write_text("altered")
        self.assertEqual(self.skipped(OLD), self.missing_build())

    def test_the_toolchains_exporter_from_v4_35_0(self) -> None:
        bin_dir = self.installed(NEW)
        self.assertEqual(
            self.skipped(NEW),
            f"{NEW}: exporter missing, no bin/leanexport; "
            f"run `elan toolchain install {NEW}`",
        )
        (bin_dir / "leanexport").touch()
        self.assertEqual(
            _audited_tools(NEW, "beal", self.cache), (bin_dir, bin_dir / "leanexport")
        )

    def test_no_checker_class_is_left_out(self) -> None:
        loader = unittest.TestLoader()
        in_module = {
            value
            for value in globals().values()
            if isinstance(value, type)
            and issubclass(value, CheckerCase)
            and loader.getTestCaseNames(value)
        }
        self.assertTrue(CHECKER_CLASSES)
        self.assertEqual(set(CHECKER_CLASSES), in_module)

    def test_the_cases_skip_in_ci_too(self) -> None:
        result = unittest.TestResult()
        OtherToolchainTests("test_every_checker_case").run(result)
        self.assertEqual(result.errors + result.failures, [])
        self.assertEqual(
            [reason for _, reason in result.skipped],
            [
                f"{t}: toolchain not installed; run `elan toolchain install {t}`"
                for t in _audited_toolchains()
            ],
        )


class Stub(CheckerCase):
    """A checker class that builds nothing. No tests of its own."""

    @classmethod
    def setUpClass(cls) -> None:
        pass


class DriverGuardTests(unittest.TestCase):
    """What stops the driver from printing `covered`. Needs no toolchain."""

    def drive(self, *stubs: type[Stub]) -> tuple[str, str]:
        """Run the driver over `stubs`; what it reports, and what it prints."""
        stand_ins = {
            "CHECKER_CLASSES": stubs,
            "_audited_toolchains": lambda: {OLD: "beal"},
            "_audited_tools": lambda *_: (Path("bin"), Path("exporter")),
        }
        result = unittest.TestResult()
        printed = io.StringIO()
        with (
            mock.patch.dict(globals(), stand_ins),
            contextlib.redirect_stderr(printed),
        ):
            OtherToolchainTests("test_every_checker_case").run(result)
        self.assertEqual(result.skipped, [])
        reported = "".join(trace for _, trace in result.errors + result.failures)
        return reported, printed.getvalue()

    def assert_fails(
        self, stub: type[Stub], *reasons: str, before: tuple[type[Stub], ...] = ()
    ) -> None:
        reported, printed = self.drive(*before, stub)
        for reason in reasons:
            self.assertIn(reason, reported)
        self.assertNotIn("covered", printed)

    def test_passing_cases_are_covered(self) -> None:
        class Passing(Stub):
            def test_passes(self) -> None:
                # what the driver was given, not the root toolchain's defaults
                self.assertEqual(
                    (self.toolchain, self.exporter), (OLD, Path("exporter"))
                )

        self.assertEqual(self.drive(Passing, Passing), ("", f"covered {OLD}\n"))

    def test_every_failing_case_is_reported(self) -> None:
        class Failing(Stub):
            def test_one(self) -> None:
                self.fail("first " + "x" * 2000 + " end of first")

            def test_two(self) -> None:
                raise RuntimeError("second")

        self.assert_fails(Failing, "end of first", "second")

    def test_a_later_passing_class_keeps_an_earlier_failure(self) -> None:
        class Failing(Stub):
            def test_fails(self) -> None:
                self.fail("early failure")

        class Passing(Stub):
            def test_passes(self) -> None:
                pass

        self.assert_fails(Passing, "early failure", before=(Failing,))

    def assert_later_set_up_loses_nothing(self, error: Exception) -> None:
        cleaned: list[bool] = []

        class Failing(Stub):
            def test_fails(self) -> None:
                self.fail("early failure")

        class Raising(Stub):
            @classmethod
            def setUpClass(cls) -> None:
                cls.addClassCleanup(cleaned.append, True)
                raise error

            def test_passes(self) -> None:
                pass

        self.assert_fails(Raising, "early failure", "no build", before=(Failing,))
        self.assertEqual(cleaned, [True])

    def test_a_later_set_up_error_loses_nothing(self) -> None:
        self.assert_later_set_up_loses_nothing(RuntimeError("no build"))

    def test_a_later_set_up_skip_loses_nothing(self) -> None:
        self.assert_later_set_up_loses_nothing(unittest.SkipTest("no build"))

    def test_an_erroring_set_up_still_cleans_up(self) -> None:
        cleaned: list[bool] = []

        class BrokenSetUp(Stub):
            @classmethod
            def setUpClass(cls) -> None:
                cls.addClassCleanup(cleaned.append, True)
                raise RuntimeError("no build")

            def test_passes(self) -> None:
                pass

        self.assert_fails(BrokenSetUp, "no build")
        self.assertEqual(cleaned, [True])

    def test_an_erroring_cleanup(self) -> None:
        def broken() -> None:
            raise RuntimeError("cleanup broke")

        class BrokenCleanup(Stub):
            @classmethod
            def setUpClass(cls) -> None:
                cls.addClassCleanup(broken)

            def test_passes(self) -> None:
                pass

        self.assert_fails(BrokenCleanup, "cleanup broke")

    def test_no_cases(self) -> None:
        class Empty(Stub):
            pass

        self.assert_fails(Empty, "no test cases")

    def test_a_skipped_case(self) -> None:
        class Skipping(Stub):
            def test_skips(self) -> None:
                self.skipTest("not here")

        self.assert_fails(Skipping, "skipped: not here")

    def test_an_unexpected_success(self) -> None:
        class Surprising(Stub):
            @unittest.expectedFailure
            def test_passes(self) -> None:
                pass

        self.assert_fails(Surprising, "unexpected success")


if __name__ == "__main__":
    unittest.main()
