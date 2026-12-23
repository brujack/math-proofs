"""Tests of scripts/ExportCheck.lean, the audit's independent reader of exports.

The checker is compiled once per test class and run against exports of the core-only
fixture in tests/fixtures/export-probes/. Every rejection edits a real export so that it
stays well formed, and pins the reason and the constant: an altered export can be refused
for the wrong reason.

Without a Lean toolchain the module skips, naming the remedy, unless `CI` is set.
"""

from __future__ import annotations

import copy
import json
import os
import shutil
import subprocess
import tempfile
import unittest
from collections.abc import Callable
from pathlib import Path
from typing import Any, ClassVar

REPO_ROOT = Path(__file__).resolve().parent.parent
SOURCE = REPO_ROOT / "scripts" / "ExportCheck.lean"
FIXTURE = REPO_ROOT / "tests" / "fixtures" / "export-probes"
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
        "ident_eq",
        "isEven_zero",
        "three_add_zero",
        "ping_eq",
    )
]
# Named by a `mutual` block's `all` and used by nothing: no record.
UNUSED_SIBLINGS = ["Probe.addZeroRight", "Probe.isOdd", "Probe.pong"]


def standard_targets() -> list[str]:
    """The built-in targets every audit asks for: the Euclid list without Euclid."""
    listed = (REPO_ROOT / "audits" / "euclid" / "Euclid.targets.txt").read_text()
    return [name for name in listed.split() if not name.startswith("Euclid.")]


def _toolchain_bin(toolchain: str) -> Path | None:
    """The `bin` directory of an elan toolchain, or None when it is not installed."""
    home = Path(os.environ.get("ELAN_HOME") or Path.home() / ".elan")
    bin_dir = home / "toolchains" / toolchain.replace("/", "--").replace(":", "---")
    bin_dir /= "bin"
    # CI installs elan with no toolchain; the `lean` proxy installs it on first use.
    if (
        toolchain == ROOT_TOOLCHAIN
        and not (bin_dir / "lean").exists()
        and shutil.which("lean")
    ):
        subprocess.run(
            ["lean", "--version"], cwd=REPO_ROOT, check=False, capture_output=True
        )
    return bin_dir if (bin_dir / "lean").exists() else None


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


def build_checker(toolchain_bin: Path, out: Path) -> Path:
    """Compile ExportCheck.lean into `out`, as the audit does: to C, then native."""
    shutil.copy(SOURCE, out / SOURCE.name)
    _run([str(toolchain_bin / "lean"), "-c", "ExportCheck.c", SOURCE.name], out, _env())
    _run(
        [
            str(toolchain_bin / "leanc"),
            "-O3",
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


@unittest.skipIf(
    _toolchain_bin(ROOT_TOOLCHAIN) is None and not os.environ.get("CI"),
    f"{ROOT_TOOLCHAIN} not installed; run `elan toolchain install {ROOT_TOOLCHAIN}`",
)
class CheckerCase(unittest.TestCase):
    """A built checker and both exports of the fixture. No tests of its own."""

    # Overridden to run the same cases under another toolchain and its exporter.
    toolchain: ClassVar[str] = ROOT_TOOLCHAIN
    exporter: ClassVar[Path | None] = None

    work: ClassVar[Path]
    sysroot: ClassVar[Path]
    binary: ClassVar[Path]
    targets: ClassVar[list[str]]
    solution: ClassVar[Path]
    challenge: ClassVar[Path]

    @classmethod
    def setUpClass(cls) -> None:
        bin_dir = _toolchain_bin(cls.toolchain)
        if bin_dir is None:
            raise AssertionError(f"CI is set but {cls.toolchain} is not installed")
        tmp = tempfile.TemporaryDirectory()
        cls.addClassCleanup(tmp.cleanup)
        cls.work = Path(tmp.name)
        cls.sysroot = bin_dir.parent
        cls.binary = build_checker(bin_dir, cls.work)
        cls.targets = standard_targets() + THEOREMS
        exporter = cls.exporter or bin_dir / "leanexport"
        for module, attribute in (
            ("Probe", "solution"),
            ("ProbeChallenge", "challenge"),
        ):
            compile_fixture(bin_dir, FIXTURE / f"{module}.lean", cls.work)
            path = export(
                bin_dir, exporter, module, cls.targets, cls.work / f"{module}.ndjson"
            )
            setattr(cls, attribute, path)

    def check(
        self, args: list[str], lean_path: Path | None = None
    ) -> subprocess.CompletedProcess[str]:
        return run_checker(self.binary, args, lean_path or self.work, self.sysroot)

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
        for name in UNUSED_SIBLINGS:
            self.assertNotIn(name, recorded)
        done = self.check(["faithful", "Probe", str(self.solution), *self.targets])
        self.assert_accepted(done, solution.count())

    def test_accepts_a_changed_binder_kind(self) -> None:
        edited = Export.read(self.solution)
        line = next(x for x in edited.lines if "forallE" in x)
        kind = line["forallE"]["binderInfo"]
        line["forallE"]["binderInfo"] = "implicit" if kind == "default" else "default"
        self.assertNotEqual(edited.text(), self.solution.read_text())
        self.assert_accepted(self.faithful(edited.text()), edited.count())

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
        self.assertEqual(self.faithful(text).returncode, 0)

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

    def test_unknown_node_kind(self) -> None:
        at, line = self.first("ie")
        self.assert_no_judgment(
            self.replaced(at, {"ie": line["ie"], "mvar": 0}),
            f"line {at + 1}: unknown expression node kind mvar",
        )

    def test_unknown_key(self) -> None:
        for kind, what in (("app", "app node"), ("def", "def record")):
            with self.subTest(kind):
                at, line = self.first(kind)
                line[kind]["extra"] = 0
                self.assert_no_judgment(
                    self.replaced(at, line),
                    f"line {at + 1}: unknown key extra in {what}",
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

    def test_control_characters_are_escaped(self) -> None:
        edited = Export.read(self.solution)
        line = next(x for x in edited.lines if x.get("str", {}).get("str") == "big")
        line["str"]["str"] = "b\ni\u2028g"
        done = self.faithful(edited.text())
        self.assertEqual((done.returncode, done.stderr), (1, ""))
        self.assertEqual(done.stdout.count("\n"), 1)
        self.assertEqual(done.stdout.splitlines(), [done.stdout[:-1]])
        self.assertIn("\\u000a", done.stdout)
        self.assertIn("\\u2028", done.stdout)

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


if __name__ == "__main__":
    unittest.main()
