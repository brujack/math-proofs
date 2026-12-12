"""Check a prove campaign's evidence against the Lean worker's journal (E PR1, R13).

Reads journal text on stdin (`journalctl -o short-iso-precise`) and an evidence directory
(`runs.txt`, `<theorem>-<n>.json`, `.stderr`, `.module.lean`), and prints one verdict line
per run, one per theorem of the final module, and a completeness line. Exit 0 when every
line is `ok` or `no-request`, 1 otherwise, 2 on unreadable input.

Standard library plus `scripts/worker_client.py` only: it locates theorem bodies with that
module's `_body_span`, so no second Lean lexer exists.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import shlex
import sys
from collections.abc import Iterator, Sequence
from dataclasses import dataclass, field
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
SORRY = "sorry"
NO_REQUEST_RCS = frozenset({2, 5, 7, 8})
LISTENING = re.compile(r"^lean worker (\S+) listening on")
THEOREM = re.compile(
    r"(?m)^(?:@\[[^\]\n]*\][ \t]*)*(?:(?:private|protected|nonrec)[ \t]+)*"
    r"theorem[ \t]+([A-Za-z_][A-Za-z0-9_'.]*)"
)
DECL_KEYWORD = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*"
    r"(?:(?:private|protected|public|scoped|local|noncomputable|nonrec|partial|unsafe)[ \t]+)*"
    r"(?:theorem|lemma|def|abbrev|instance|opaque|example|axiom)\b"
)
# The only commands allowed in column 0 besides a theorem; none may carry an `in` prefix.
MODULE_COMMAND = re.compile(
    r"(?:module|(?:public\s+)?import\b.*|open\b.*|namespace\b.*|end(?:\s+\S+)?"
    r"|(?:(?:public|noncomputable)\s+)*section(?:\s+\S+)?|variable\b.*|set_option\b.*)\s*"
)
IN_TOKEN = re.compile(r"(?:^|\s)in(?:\s|$)")
MODULE_DOC = re.compile(r"/-!.*?-/", re.DOTALL)
JOURNAL_LINE = re.compile(
    r"^\S+ \S+ \S+\[\d+\]: \d{4}-\d{2}-\d{2} \d{2}:\d{2}:\d{2},\d{3} INFO (?P<msg>.*)$"
)
ATTEMPT_FIELDS = ("attempt", "outcome", "completion_tokens", "wall_s", "proof_sha256")


def _worker_client():
    """scripts.worker_client, importable whether this runs as a script or a module."""
    if str(REPO_ROOT) not in sys.path:
        sys.path.insert(0, str(REPO_ROOT))
    from scripts import worker_client

    return worker_client


def sha256(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


# --- Lean text ---------------------------------------------------------------------


def body_span(text: str, theorem: str) -> tuple[int, int] | None:
    return _worker_client()._body_span(text, theorem)


def body_of(text: str, theorem: str) -> str | None:
    span = body_span(text, theorem)
    return None if span is None else text[span[0] : span[1]]


def code_view(text: str) -> str:
    return _worker_client()._code_view(text)


def theorem_decls(text: str) -> list[tuple[str, int]]:
    """(name, declaration start) of every `theorem` in `text`, in file order."""
    return [(m.group(1), m.start()) for m in THEOREM.finditer(code_view(text))]


def _plain_command(line: str) -> bool:
    return bool(MODULE_COMMAND.fullmatch(line)) and not IN_TOKEN.search(line)


def has_unknown_decl(text: str) -> bool:
    """True when something other than a column-0 `theorem` or a plain module command
    could carry a proof nothing here checks: any other column-0 command (def, lemma,
    structure, macro, `open .. in`, ...), or a declaration keyword anywhere else."""
    view = code_view(text)
    theorems = {m.start() for m in THEOREM.finditer(view)}
    if {m.start() for m in DECL_KEYWORD.finditer(view)} != theorems:
        return True
    offset = 0
    for line in view.split("\n"):
        in_column_zero = bool(line.strip()) and not line[0].isspace()
        if in_column_zero and offset not in theorems and not _plain_command(line):
            return True
        offset += len(line) + 1
    return False


def namespace_prefix(text: str) -> str:
    """`<Ns>.`, the one first name component every theorem of the module shares ("" when
    it has none)."""
    names = theorem_names(text)
    spaces = {n.partition(".")[0] if "." in n else None for n in names}
    if len(spaces) > 1 or None in spaces:
        raise ValueError(f"the module's theorems do not share one namespace: {names}")
    return f"{spaces.pop()}." if spaces else ""


def theorem_names(text: str) -> list[str]:
    return [name for name, _ in theorem_decls(text)]


def mask_bodies(text: str) -> str:
    """`text` with every theorem body replaced by `sorry`."""
    spans = [body_span(text, name) for name in theorem_names(text)]
    for span in reversed([s for s in spans if s is not None]):
        text = text[: span[0]] + SORRY + text[span[1] :]
    return text


def first_cut(text: str, decl_start: int) -> int:
    """Where removing the module's first theorem starts: just after the last code before
    its declaration (the code view blanks its docstring and comments, so they go with it),
    or after a module docstring `/-! .. -/` if that comes later."""
    view = code_view(text)
    start = len(view[:decl_start].rstrip())
    for doc in MODULE_DOC.finditer(text):
        if doc.end() <= decl_start and not view[doc.start() : doc.end()].strip():
            start = max(start, doc.end())
    return start


def remove_theorem(text: str, name: str) -> str:
    """`text` without theorem `name`. Its extent runs from the end of the previous
    declaration's body (the first: the end of the code and module docstring before it) to
    the end of its own body, so its docstring and comments go with it."""
    decls = theorem_decls(text)
    names = [n for n, _ in decls]
    at = names.index(name)
    own = body_span(text, name)
    if own is None:
        return text
    previous = body_span(text, names[at - 1]) if at else None
    start = previous[1] if previous else first_cut(text, decls[at][1])
    end = own[1]
    while start == 0 and end < len(text) and text[end].isspace():
        end += 1
    return text[:start] + text[end:]


# --- journal -----------------------------------------------------------------------


@dataclass
class Job:
    target: str
    status: str
    module_sha256: str
    attempts: str
    messages: list[dict[str, str]]
    restart_inside: bool


@dataclass
class Journal:
    started: bool = False
    jobs: dict[str, list[Job]] = field(default_factory=dict)
    strays: list[dict[str, str]] = field(default_factory=list)
    other_revs: list[str] = field(default_factory=list)

    def pass_hashes(self, theorem: str) -> set[str]:
        return {
            m.get("proof_sha256", "")
            for job in self.jobs.get(theorem, [])
            for m in job.messages
            if m.get("outcome") == "pass"
        }


def _messages(text: str) -> Iterator[str]:
    for line in text.split("\n"):
        match = JOURNAL_LINE.match(line)
        if match:
            yield match.group("msg")


def _fields(message: str) -> dict[str, str]:
    out: dict[str, str] = {}
    for token in shlex.split(message):
        key, sep, value = token.partition("=")
        if sep:
            out[key] = value
    return out


class _Builder:
    def __init__(self, worker_rev: str) -> None:
        self.rev = worker_rev
        self.journal = Journal()
        self.pending: list[tuple[int, dict[str, str]]] = []
        self.restarts: list[int] = []

    def feed(self, index: int, message: str) -> None:
        listening = LISTENING.match(message)
        if not self.journal.started:
            self.journal.started = bool(listening and listening.group(1) == self.rev)
        elif listening:
            self.restarts.append(index)
            if listening.group(1) != self.rev:
                self.journal.other_revs.append(listening.group(1))
        elif message.startswith("prove attempt="):
            self.pending.append((index, _fields(message)))
        elif message.startswith("prove job "):
            self._close_job(index, _fields(message))

    def _close_job(self, index: int, fields: dict[str, str]) -> None:
        target = fields.get("target", "")
        if not target:
            raise ValueError("a `prove job` line has no target")
        mine = [p for p in self.pending if p[1].get("target") == target]
        self.pending = [p for p in self.pending if p not in mine]
        first = mine[0][0] if mine else None
        inside = first is not None and any(first < r < index for r in self.restarts)
        self.journal.jobs.setdefault(target, []).append(
            Job(
                target,
                fields.get("status", ""),
                fields.get("module_sha256", ""),
                fields.get("attempts", ""),
                [p[1] for p in mine],
                inside,
            )
        )


def parse_journal(text: str, worker_rev: str) -> Journal:
    builder = _Builder(worker_rev)
    for index, message in enumerate(_messages(text)):
        builder.feed(index, message)
    builder.journal.strays = [fields for _, fields in builder.pending]
    return builder.journal


# --- evidence ----------------------------------------------------------------------


@dataclass(frozen=True)
class Run:
    theorem: str
    n: str
    rc: int

    def path(self, evidence: Path, suffix: str) -> Path:
        return evidence / f"{self.theorem}-{self.n}{suffix}"


def read_runs(evidence: Path) -> list[Run]:
    runs: list[Run] = []
    for line in (evidence / "runs.txt").read_text("utf-8").splitlines():
        if not line.strip():
            continue
        theorem, n, rc = line.split()
        if not rc.startswith("rc="):
            raise ValueError(f"runs.txt: expected rc=<code>, got {rc!r}")
        runs.append(Run(theorem, n, int(rc.removeprefix("rc="))))
    return runs


def is_no_request(run: Run, evidence: Path) -> bool:
    if run.rc in NO_REQUEST_RCS:
        return True
    return run.rc == 3 and "proving" not in run.path(evidence, ".stderr").read_text(
        "utf-8"
    )


def read_response(run: Run, evidence: Path) -> dict:
    text = run.path(evidence, ".json").read_text("utf-8")
    if not text.strip():
        return {}
    data = json.loads(text)
    if not isinstance(data, dict):
        raise TypeError(f"{run.path(evidence, '.json')}: not a JSON object")
    log = data.get("log", [])
    if not isinstance(log, list) or not all(isinstance(item, dict) for item in log):
        raise TypeError(f"{run.path(evidence, '.json')}: log is not a list of objects")
    return data


# --- verdicts ----------------------------------------------------------------------


@dataclass(frozen=True)
class Verdict:
    label: str
    result: str

    @property
    def line(self) -> str:
        return f"{self.label} {self.result}"

    @property
    def good(self) -> bool:
        return self.result in ("ok", "no-request")


def _status_matches(job: Job, data: dict) -> bool:
    if job.status in ("closed", "open"):
        return data.get("status") == job.status
    return not data or data.get("status") == job.status


def _expected_attempt(entry: dict) -> dict[str, str]:
    proof = entry.get("proof")
    return {
        "attempt": str(entry.get("attempt")),
        "outcome": str(entry.get("outcome")),
        "completion_tokens": str(entry.get("completion_tokens")),
        "wall_s": repr(float(entry.get("wall_s", 0.0))),
        "proof_sha256": "none" if proof is None else sha256(proof),
    }


def _attempt_mismatch(job: Job, log: list[dict]) -> str | None:
    for message, entry in zip(job.messages, log, strict=True):
        expected = _expected_attempt(entry)
        for name in ATTEMPT_FIELDS:
            if message.get(name) != expected[name]:
                return name
    return None


def job_mismatch(job: Job, data: dict, module_bytes: bytes) -> str | None:
    """The first field in which `job` and the run's evidence disagree, or None."""
    log: list[dict] = data.get("log", [])
    if not _status_matches(job, data):
        return "status"
    if job.attempts != str(len(log)) or len(job.messages) != len(log):
        return "attempts"
    if job.module_sha256 != hashlib.sha256(module_bytes).hexdigest():
        return "module_sha256"
    bad = _attempt_mismatch(job, log)
    if bad is None and job.restart_inside:
        return "restart-inside"
    return bad


def snapshot_problem(
    snapshot: str, target: str, final: str, journal: Journal
) -> str | None:
    """Rule 5: the snapshot the model was shown holds no planted or foreign proof text."""
    if has_unknown_decl(snapshot):
        return "unknown-decl"
    body = body_of(snapshot, target)
    if body is None or body.strip() != SORRY:
        return "planted-body"
    for name in theorem_names(snapshot):
        sibling = (body_of(snapshot, name) or "").strip()
        if (
            name != target
            and sibling != SORRY
            and sha256(sibling) not in journal.pass_hashes(name)
        ):
            return "sibling-body"
    kept = set(theorem_names(snapshot))
    trimmed = final
    for name in theorem_names(final):
        if name not in kept:
            trimmed = remove_theorem(trimmed, name)
    return None if mask_bodies(snapshot) == mask_bodies(trimmed) else "snapshot-text"


@dataclass(frozen=True)
class Context:
    journal: Journal
    evidence: Path
    final_text: str
    prefix: str
    unknown_decl: bool


def check_run(run: Run, job: Job, ctx: Context) -> str:
    data = read_response(run, ctx.evidence)
    module_file = run.path(ctx.evidence, ".module.lean")
    bad = job_mismatch(job, data, module_file.read_bytes())
    bad = bad or snapshot_problem(
        module_file.read_text("utf-8"), run.theorem, ctx.final_text, ctx.journal
    )
    return f"MISMATCH {bad}" if bad else "ok"


@dataclass
class RunResults:
    verdicts: list[Verdict] = field(default_factory=list)
    all_matched: bool = True
    used: dict[str, int] = field(default_factory=dict)


def run_verdicts(runs: list[Run], ctx: Context) -> RunResults:
    """One verdict per run, whether every run that sent a request found its job, and how
    many jobs of each theorem the runs consumed."""
    out = RunResults()
    for run in runs:
        label = f"{run.theorem} {run.n}"
        if not ctx.journal.started:
            out.verdicts.append(Verdict(label, "MISMATCH no-listening"))
        elif is_no_request(run, ctx.evidence):
            out.verdicts.append(Verdict(label, "no-request"))
        else:
            jobs = ctx.journal.jobs.get(run.theorem, [])
            at = out.used.get(run.theorem, 0)
            out.used[run.theorem] = at + 1
            found = at < len(jobs)
            out.all_matched = out.all_matched and found
            result = check_run(run, jobs[at], ctx) if found else "MISMATCH no-job"
            out.verdicts.append(Verdict(label, result))
    return out


def final_verdicts(ctx: Context) -> list[Verdict]:
    out: list[Verdict] = []
    for name in theorem_names(ctx.final_text):
        if ctx.unknown_decl:
            out.append(Verdict(f"final {name}", "MISMATCH unknown-decl"))
            continue
        body = (body_of(ctx.final_text, name) or "").strip()
        passed = ctx.journal.pass_hashes(name)
        out.append(
            Verdict(
                f"final {name}", "ok" if sha256(body) in passed else "MISMATCH no-pass"
            )
        )
    return out


def completeness(ctx: Context, results: RunResults, empty: bool) -> Verdict:
    journal, used = ctx.journal, results.used
    if empty:
        reason = "empty"
    elif not journal.started:
        reason = "no-listening"
    elif journal.other_revs:
        reason = f"restart {journal.other_revs[0]}"
    elif not results.all_matched:
        reason = "run-without-job"
    elif any(
        t.startswith(ctx.prefix) and used.get(t, 0) < len(jobs)
        for t, jobs in journal.jobs.items()
    ):
        reason = "unmatched-job"
    elif any(s.get("target", "").startswith(ctx.prefix) for s in journal.strays):
        reason = "stray-attempt"
    else:
        return Verdict("completeness", "ok")
    return Verdict("completeness", f"MISMATCH {reason}")


def evaluate(
    journal_text: str, evidence: Path, module: Path, worker_rev: str
) -> list[Verdict]:
    journal = parse_journal(journal_text, worker_rev)
    final_text = module.read_text("utf-8")
    prefix = namespace_prefix(final_text)
    runs = read_runs(evidence)
    for run in runs:
        if not run.theorem.startswith(prefix):
            raise ValueError(
                f"run {run.theorem} is outside the module's namespace {prefix}"
            )
    ctx = Context(journal, evidence, final_text, prefix, has_unknown_decl(final_text))
    results = run_verdicts(runs, ctx)
    if ctx.unknown_decl:
        results.verdicts = [
            Verdict(v.label, "MISMATCH unknown-decl") for v in results.verdicts
        ]
    empty = not runs or not theorem_names(final_text)
    return [*results.verdicts, *final_verdicts(ctx), completeness(ctx, results, empty)]


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description=__doc__.splitlines()[0] if __doc__ else ""
    )
    parser.add_argument("--evidence", type=Path, required=True)
    parser.add_argument("--module", type=Path, required=True)
    parser.add_argument("--worker-rev", required=True)
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    args = _parser().parse_args(argv)
    try:
        verdicts = evaluate(
            sys.stdin.read(), args.evidence, args.module, args.worker_rev
        )
    except (
        OSError,
        ValueError,
        TypeError,
        KeyError,
        IndexError,
        AttributeError,
        RecursionError,
    ) as error:
        print(f"verify_prove_journal: unreadable input: {error}", file=sys.stderr)
        return 2
    for verdict in verdicts:
        print(verdict.line)
    return 0 if all(v.good for v in verdicts) else 1


if __name__ == "__main__":
    sys.exit(main())
