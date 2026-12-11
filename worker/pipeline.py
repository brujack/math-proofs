"""Request validation and the check pipeline of the Lean worker (R13, R16, R17, R18).

`validate` refuses a malformed or dangerous request at step `request`. `preflight` runs
the pipeline on the request as posed (the target still `sorry`) and records the target's
type fingerprint. `check` splices a candidate in and runs the same pipeline. Lean
locates the target's body (`CheckProofs.lean locate`, sandboxed); `splice` replaces
exactly that byte range, so no Python code decides where the body is.

A pass is a build with no error and no warning inside the target, plus `replay` of every
built module and `candidate` on the target, each accepted only on its success line on
stdout. `syntax` and `candidate-pre` refuse but never vouch: their success is not
evidence. Every module is pre-passed before it is built or imported by anything, so a
module whose pre-pass refused never becomes an .olean. All steps of one candidate share
one time budget (R17), and the job directory is deleted afterwards (R18).

Standard library plus scripts/ and worker/ only (R23).
"""

from __future__ import annotations

import contextlib
import json
import logging
import os
import re
import shutil
import subprocess
import tempfile
import threading
import time
from collections.abc import Callable, Iterator
from dataclasses import dataclass, field
from pathlib import Path

import tomllib

from scripts import check_project_readmes as checker
from scripts.forbidden_tokens import FORBIDDEN_RE
from worker import lookup, sandbox

log = logging.getLogger(__name__)

GIT_VARS = ("GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE")
RESERVED_LIBS = frozenset({"Init", "Std", "Lean", "Lake", "Mathlib"})
MAX_FILES = 64
PROJECT_RE = re.compile(r"[a-z][a-z0-9-]*")
PATH_RE = re.compile(r"[A-Z][A-Za-z0-9_]*(/[A-Z][A-Za-z0-9_]*)*\.lean")
MODULE_RE = re.compile(r"[A-Z][A-Za-z0-9_]*(\.[A-Z][A-Za-z0-9_]*)*")
IMPORT_RE = re.compile(
    r"^[ \t]*(?:(?:public|meta)[ \t]+)*import[ \t]+(?:all[ \t]+)?([A-Za-z_][\w.']*)",
    re.MULTILINE,
)
TYPE_HASH_RE = re.compile(r"candidate: type-hash ([0-9]+)")
LOCATE_RE = re.compile(r"locate (\S+) ([0-9]+) ([0-9]+) (sorry|other)")
LOCATE_LINE_RE = re.compile(r"locate-line (\S+) ([0-9]+)")
DETAIL_KEEP = 2000
FIELDS = ("project", "files", "module", "theorem", "candidate")

Runner = Callable[..., sandbox.RunResult]


class Refused(Exception):
    """A refusal at one of R13's steps."""

    def __init__(self, step: str, detail: str, findings: str | None = None) -> None:
        super().__init__(f"{step}: {detail}")
        self.step = step
        self.detail = detail
        self.findings = findings  # a build refusal's findings, untruncated (R4)


class Cancelled(Exception):
    """The caller cancelled the running step (R14)."""


@dataclass(frozen=True)
class Context:
    """What every candidate needs: computed once at startup, settings as parameters."""

    state_dir: Path
    lean_path: str
    lean_src_path: str
    lean_options: tuple[str, ...]
    compile_timeout_s: float
    host: sandbox.Host
    cancel: threading.Event | None = None
    runner: Runner = sandbox.run


@dataclass
class Preflight:
    type_hash: str | None = None
    refusal: dict[str, str] | None = None


def _refusal(step: str, detail: str) -> dict[str, str]:
    return {"status": "refused", "step": step, "detail": detail}


# --- startup: LEAN_PATH, toolchain, options -------------------------------------------


def _lake_env(checkout: Path, var: str) -> str:
    env = {k: v for k, v in os.environ.items() if k not in GIT_VARS}
    out = subprocess.run(
        ["lake", "env", "printenv", var],
        capture_output=True,
        text=True,
        cwd=checkout,
        env=env,
        timeout=300,
        check=False,
    )
    if out.returncode != 0:
        raise RuntimeError(f"`lake env printenv {var}` failed: {out.stderr.strip()}")
    return out.stdout.strip()


def _own_build_dir(checkout: Path) -> Path:
    return checkout / ".lake" / "build" / "lib" / "lean"


def lean_options(checkout: Path) -> tuple[str, ...]:
    """The lakefile's top-level `leanOptions` as `key=value`, the form of `-D` flags."""
    with (checkout / "lakefile.toml").open("rb") as handle:
        table = tomllib.load(handle).get("leanOptions", {})
    return tuple(_flatten_options(table, ""))


def _flatten_options(table: dict, prefix: str) -> list[str]:
    """`key=value` per leaf, nested tables as dotted keys: Lake reads `linter.x = false`
    as a nested table, and check-proofs.sh's `lib_settings` flattens the same way."""
    out: list[str] = []
    for key, value in table.items():
        name = prefix + key
        if isinstance(value, dict):
            out += _flatten_options(value, name + ".")
        elif isinstance(value, bool):
            out.append(f"{name}={'true' if value else 'false'}")
        elif isinstance(value, int) or (isinstance(value, str) and "\n" not in value):
            out.append(f"{name}={value}")
        else:
            # check-proofs.sh's `lib_settings` accepts only bool, int and str, and its
            # `mapfile` would split a string at a newline into two settings.
            raise ValueError(
                f"leanOptions {name}: unsupported value {type(value).__name__}"
                " (bool, int and a single-line str only)"
            )
    return out


def lean_context(checkout: Path, state_dir: Path, compile_timeout_s: float) -> Context:
    """Compute LEAN_PATH, LEAN_SRC_PATH and the toolchain once, from the checkout. Only
    the four GIT_* variables are stripped: GIT_CONFIG_*, ELAN_HOME and PATH are
    inherited (the service's safe.directory pair lives in GIT_CONFIG_*)."""
    own = str(_own_build_dir(checkout))
    entries = [p for p in _lake_env(checkout, "LEAN_PATH").split(":") if p and p != own]
    toolchain = Path(_lake_env(checkout, "LEAN_SYSROOT"))
    src = _lake_env(checkout, "LEAN_SRC_PATH") or str(checkout)
    return Context(
        state_dir=state_dir,
        lean_path=":".join(entries),
        lean_src_path=src,
        lean_options=lean_options(checkout),
        compile_timeout_s=compile_timeout_s,
        host=sandbox.Host(toolchain, checkout),
    )


def lean_path_roots(lean_path: str, checkout: Path | None = None) -> frozenset[str]:
    """The module roots on `lean_path`: `X` for each `X.olean` and each directory `X`
    that starts uppercase (a project library is UpperCamelCase, so a lowercase name
    cannot collide). The checkout's own build directory is left out: it is not a package."""
    own = str(_own_build_dir(checkout)) if checkout is not None else None
    roots: set[str] = set()
    for entry in lean_path.split(":"):
        if not entry or entry == own:
            continue
        try:
            children = list(Path(entry).iterdir())
        except OSError:
            continue
        for child in children:
            if child.is_file() and child.name.endswith(".olean"):
                roots.add(child.name.split(".", 1)[0])
            elif child.is_dir():
                roots.add(child.name)
    roots = {r for r in roots if r[:1].isupper()}
    return frozenset(roots)


# --- request structure: target, splice, import order -----------------------------------


@dataclass(frozen=True)
class Located:
    """Where `CheckProofs.lean locate` found the target's body: UTF-8 byte offsets into
    the module's file, whether the body is `sorry` or `by sorry`, and the declaration's
    first line."""

    start: int
    end: int
    is_sorry: bool
    decl_line: int


def splice(text: str, located: Located, candidate: str) -> tuple[str, tuple[int, int]]:
    """`text` with exactly the located byte range replaced by `candidate`, and the
    (first, last) line of the target declaration in the result."""
    raw = text.encode("utf-8")
    cand = candidate.encode("utf-8")
    out = raw[: located.start] + cand + raw[located.end :]
    last = out.count(b"\n", 0, located.start + len(cand)) + 1
    return out.decode("utf-8"), (located.decl_line, last)


def _module_path(module: str) -> str:
    return module.replace(".", "/") + ".lean"


def import_order(files: dict[str, str], module: str) -> list[str]:
    """The request modules the target imports (itself last), each after its imports.
    A module outside the target's closure is never built: nothing reads it."""
    names = {p[: -len(".lean")].replace("/", ".") for p in files if p.endswith(".lean")}
    order: list[str] = []
    state: dict[str, int] = {}

    def visit(name: str) -> None:
        if state.get(name) == 2:
            return
        if state.get(name) == 1:
            raise ValueError(f"import cycle through {name}")
        state[name] = 1
        for dep in IMPORT_RE.findall(files[_module_path(name)]):
            if dep in names:
                visit(dep)
        state[name] = 2
        order.append(name)

    visit(module)
    return order


# --- validation (R13, step `request`) ------------------------------------------------


def _field_findings(request: dict, candidate_required: bool) -> list[str]:
    out: list[str] = []
    for key in FIELDS:
        if key not in request:
            if key != "candidate" or candidate_required:
                out.append(f"field {key} is missing")
        elif key == "files":
            files = request[key]
            if not isinstance(files, dict):
                out.append("field files must be an object of path to text")
            else:
                out += [
                    f"files[{p!r}] must be text"
                    for p, v in files.items()
                    if not isinstance(p, str) or not isinstance(v, str)
                ]
        elif not isinstance(request[key], str):
            out.append(f"field {key} must be text")
        elif key == "candidate" and not request[key].strip():
            out.append("field candidate is empty")
    return out


def _library_findings(project: str, roots: frozenset[str]) -> list[str]:
    if PROJECT_RE.fullmatch(project) is None:
        return [f"project {project!r} does not match [a-z][a-z0-9-]*"]
    lib = checker.lib_name(project)
    if lib in RESERVED_LIBS:
        return [f"library {lib} is a reserved name"]
    if lib in roots:
        return [f"library {lib} is a module root on the worker's LEAN_PATH"]
    return []


def _first_component(path: str) -> str:
    """The library a `.lean` path belongs to: its first directory, or for the library's
    root module `<Lib>.lean` the file's own name."""
    head = path.split("/", 1)[0]
    return head.removesuffix(".lean") if "/" not in path else head


def _path_findings(files: dict[str, str], lib: str) -> list[str]:
    out: list[str] = []
    for path in files:
        if path == "forbidden.json":
            continue
        if PATH_RE.fullmatch(path) is None:
            out.append(f"path {path!r} is not forbidden.json or a Lean module path")
        elif _first_component(path) != lib:
            out.append(f"path {path!r}: first component is not the library {lib}")
    return out


def _forbidden_json_findings(files: dict[str, str], scratch_dir: Path) -> list[str]:
    if "forbidden.json" not in files:
        return ["forbidden.json is missing"]
    with tempfile.TemporaryDirectory(dir=scratch_dir, prefix="validate-") as tmp:
        (Path(tmp) / "forbidden.json").write_text(
            files["forbidden.json"], encoding="utf-8"
        )
        # The checker asks git whether the file is tracked as a link, so the scratch
        # directory must be a repository (an empty one: nothing is tracked).
        env = {k: v for k, v in os.environ.items() if k not in GIT_VARS}
        subprocess.run(
            ["git", "init", "-q", tmp],
            env=env,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            check=True,
        )
        return checker._forbidden_load(Path(tmp), ".")[1]


def candidate_token_findings(candidate: object) -> list[str]:
    """A forbidden token in a candidate: used for a /check candidate and, before any
    check, for each candidate the model wrote."""
    if isinstance(candidate, str) and (m := FORBIDDEN_RE.search(candidate)):
        return [f"candidate: contains forbidden token {m.group()!r}"]
    return []


def _token_findings(files: dict[str, str], candidate: object) -> list[str]:
    out = [
        f"{path}: contains forbidden token {m.group()!r}"
        for path, text in files.items()
        if (m := FORBIDDEN_RE.search(text))
    ]
    return out + candidate_token_findings(candidate)


def _target_findings(files: dict[str, str], module: str, theorem: str) -> list[str]:
    if MODULE_RE.fullmatch(module) is None or _module_path(module) not in files:
        return [f"module {module!r} is not a module of the request"]
    if checker.LEAN_NAME_RE.fullmatch(theorem) is None:
        return [f"theorem {theorem!r} is not a Lean name"]
    try:
        import_order(files, module)
    except ValueError as exc:
        return [str(exc)]
    return []


def validate(
    request: dict,
    lean_path_roots: frozenset[str],
    *,
    candidate_required: bool = True,
    sandbox_unavailable: str | None = None,
    scratch_dir: Path,
) -> list[str]:
    """Every R13 refusal at step `request`; empty when the request is acceptable.
    `sandbox_unavailable` is the failed self-test's detail, None when it passed.
    `scratch_dir` (required, so nothing is written outside the state directory, R18)
    holds the transient copy of forbidden.json the checker reads."""
    found = _field_findings(request, candidate_required)
    if found:
        return found
    files: dict[str, str] = request["files"]
    out: list[str] = []
    if sandbox_unavailable is not None:
        out.append(f"sandbox unavailable: {sandbox_unavailable}")
    lib_findings = _library_findings(request["project"], lean_path_roots)
    out += lib_findings
    if len(files) > MAX_FILES:
        out.append(f"{len(files)} files; at most {MAX_FILES}")
    if PROJECT_RE.fullmatch(request["project"]):
        out += _path_findings(files, checker.lib_name(request["project"]))
    out += _forbidden_json_findings(files, scratch_dir)
    out += _token_findings(files, request.get("candidate"))
    if not out:
        out += _target_findings(files, request["module"], request["theorem"])
    return out


# --- one candidate's job ----------------------------------------------------------


@dataclass
class _Job:
    dir: Path
    src: Path
    lib: Path
    orig: Path


def _join_paths(first: Path, rest: str) -> str:
    """`first` then the non-empty entries of `rest`: never a trailing empty entry,
    which Lean reads as the current directory."""
    return ":".join(p for p in (str(first), *rest.split(":")) if p)


@dataclass
class _Run:
    """One candidate's state: context, job, time budget and unpack budget."""

    ctx: Context
    job: _Job
    deadline: float
    unpack_budget: sandbox.UnpackBudget = field(default_factory=sandbox.UnpackBudget)

    def remaining(self) -> float:
        return self.deadline - time.monotonic()

    def sandboxed(
        self,
        step: str,
        cmd: list[str],
        stdout_cap: int = sandbox.STDOUT_CAP,
    ) -> sandbox.RunResult:
        ctx, job = self.ctx, self.job
        left = self.remaining()
        if left <= 0:
            raise Refused(
                "timeout",
                f"compile_timeout_s ({ctx.compile_timeout_s}) exhausted before {step}",
            )
        env = {
            "LEAN_SYSROOT": str(ctx.host.toolchain),
            "LEAN_PATH": _join_paths(job.lib, ctx.lean_path),
            "LEAN_SRC_PATH": _join_paths(job.src, ctx.lean_src_path),
            "PATH": f"{ctx.host.toolchain}/bin:/usr/bin",
        }
        argv = sandbox.bwrap_argv(ctx.host, sandbox.Step([job.dir], env, cmd))
        try:
            res = ctx.runner(argv, left, ctx.cancel, stdout_cap)
        except OSError as exc:
            raise Refused(step, f"sandbox did not start: {exc}") from exc
        if res.cancelled:
            raise Cancelled
        if res.timed_out:
            raise Refused(
                "timeout",
                f"compile_timeout_s ({ctx.compile_timeout_s}) expired during {step}",
            )
        if res.stdout_overflow:
            raise Refused(step, f"{step} stdout exceeded {stdout_cap} bytes")
        return res

    def check_mode(
        self, step: str, mode: str, module: str, *rest: str
    ) -> sandbox.RunResult:
        script = self.ctx.host.checkout / "scripts" / "CheckProofs.lean"
        cmd = [
            "lean", "--run", str(script), "--root", str(self.job.dir / "root"),
            "--src", str(self.job.src), mode, module, *rest,
        ]  # fmt: skip
        return self.sandboxed(step, cmd)


def _text(data: bytes | bytearray) -> str:
    return bytes(data).decode(errors="replace")


def _tail(res: sandbox.RunResult) -> str:
    text = (_text(res.stdout) + "\n" + _text(res.stderr)).strip()
    return text[-DETAIL_KEEP:]


_BUILD_SCRIPT = """\
d=$(mktemp -d) || exit 1
cd "$1" || exit 1
rel=$2
shift 2
mkdir -p "$d/$(dirname "$rel")" || exit 1
lean --json "$@" -o "$d/$rel.olean" -i "$d/$rel.ilean" -c "$d/$rel.c" "$rel.lean" >&2 || exit 1
cd "$d" || exit 1
find . -type f -printf '%P\\0' | tar --null -T - -cf -
"""


def _messages(stderr: bytes | bytearray) -> list[dict]:
    out: list[dict] = []
    for line in _text(stderr).splitlines():
        if not line.startswith("{"):
            continue
        try:
            msg = json.loads(line)
        except ValueError:
            continue
        if isinstance(msg, dict):
            out.append(msg)
    return out


def _describe(msg: dict) -> str:
    pos = msg.get("pos") or {}
    return (
        f"{msg.get('fileName')}:{pos.get('line')}:{pos.get('column')}: "
        f"{msg.get('severity')}: {msg.get('data')}"
    )


def _build_findings(
    res: sandbox.RunResult, region: tuple[int, int] | None
) -> list[str]:
    """Errors anywhere, and warnings positioned inside the target declaration. A
    `sorry` warning is left to the axiom check, so a sibling's sorry never refuses and a
    target's sorry is refused where it belongs, at `axioms`."""
    out: list[str] = []
    for msg in _messages(res.stderr):
        line = (msg.get("pos") or {}).get("line")
        if msg.get("severity") == "error" or (
            msg.get("severity") == "warning"
            and region is not None
            and msg.get("kind") != "hasSorry"
            and isinstance(line, int)
            and region[0] <= line <= region[1]
        ):
            out.append(_describe(msg))
    return out


def _located(res: sandbox.RunResult, theorem: str) -> Located | None:
    """The one `locate` success the program prints (two exact lines, exit 0), else None."""
    lines = _text(res.stdout).splitlines()
    if res.rc != 0 or len(lines) != 2:
        return None
    found = LOCATE_RE.fullmatch(lines[0])
    line = LOCATE_LINE_RE.fullmatch(lines[1])
    if found is None or line is None or {found[1], line[1]} != {theorem}:
        return None
    return Located(int(found[2]), int(found[3]), found[4] == "sorry", int(line[2]))


def _locate(run: _Run, module: str, theorem: str, size: int) -> Located:
    """Ask Lean where the target's body is (CheckProofs.lean `locate`, in the sandbox,
    after the initializer scan). A refusal, a target that is not a `sorry` stub and a range outside
    the file are all refused at `preflight`."""
    res = run.check_mode("preflight", "locate", module, theorem)
    located = _located(res, theorem)
    if located is None or not 0 <= located.start <= located.end <= size:
        raise Refused("preflight", _tail(res))
    if not located.is_sorry:
        raise Refused(
            "preflight", f"target theorem {theorem}: body is not `sorry` or `by sorry`"
        )
    return located


def _target_region(run: _Run, plan: _Plan, candidate: str | None) -> tuple[int, int]:
    """Locate the target in the module's unspliced file, splice the candidate into
    exactly that range when there is one, and return the target's line region."""
    rel = _module_path(plan.module)
    text = plan.files[rel]
    located = _locate(run, plan.module, plan.theorem, len(text.encode("utf-8")))
    spliced, region = splice(text, located, "sorry" if candidate is None else candidate)
    if candidate is not None:
        (run.job.src / rel).write_text(spliced, encoding="utf-8")
    return region


def _prepass(run: _Run, module: str, target_args: list[str]) -> None:
    res = run.check_mode("prepass", "candidate-pre", module, *target_args)
    if (
        res.rc != 0
        or f"candidate-pre {module} ok" not in _text(res.stdout).splitlines()
    ):
        raise Refused("prepass", _tail(res))


def _build(run: _Run, module: str, region: tuple[int, int] | None) -> None:
    rel = module.replace(".", "/")
    flags = [f"-D{o}" for o in run.ctx.lean_options]
    cmd = ["/usr/bin/bash", "-c", _BUILD_SCRIPT, "build", str(run.job.src), rel, *flags]
    res = run.sandboxed("build", cmd, stdout_cap=sandbox.STREAM_CAP)
    if res.stderr_overflow:
        raise Refused(
            "build",
            f"{module}: build messages exceeded {sandbox.STDERR_KEEP} bytes of stderr",
        )
    findings = _build_findings(res, region)
    if findings:
        joined = "\n".join(findings)
        raise Refused("build", joined[-DETAIL_KEEP:], findings=joined)
    if res.rc != 0:
        raise Refused("build", f"{module}: lean exited {res.rc}: {_tail(res)}")
    try:
        sandbox.unpack(res.stdout, rel, run.job.lib, run.unpack_budget)
    except sandbox.UnpackRefused as exc:
        raise Refused("build", exc.reason) from exc


def _replay(run: _Run, module: str) -> None:
    res = run.check_mode("replay", "replay", module)
    if res.rc != 0 or f"replayed {module}" not in _text(res.stdout).splitlines():
        raise Refused("replay", _tail(res))


def _syntax(run: _Run, module: str) -> None:
    res = run.check_mode("syntax", "syntax", module, *run.ctx.lean_options)
    if res.rc != 0:
        raise Refused("syntax", _tail(res))


def _verdict(
    run: _Run, module: str, theorem: str, pairs: list[str], expected: str | None
) -> str:
    """`candidate` on the target; returns its type hash. With `expected` None (the
    pre-flight) the target's own `sorryAx` refusal is the one that is accepted."""
    res = run.check_mode("axioms", "candidate", module, theorem, *pairs)
    lines = _text(res.stdout).splitlines()
    hashes = [m.group(1) for ln in lines if (m := TYPE_HASH_RE.fullmatch(ln))]
    refusals = [
        ln
        for ln in lines
        if ln.startswith("candidate: ") and not TYPE_HASH_RE.fullmatch(ln)
    ]
    sorry_only = [f"candidate: {theorem}: axiom sorryAx not permitted"]
    if expected is None:
        # The pre-flight accepts exactly the target's own `sorryAx` refusal. A clean
        # check means the target is not a `sorry` stub, so `splice` put the candidate
        # somewhere it is not compiled: refuse rather than certify an unchecked proof.
        if res.rc == 1 and len(hashes) == 1 and refusals == sorry_only:
            return hashes[0]
        if res.rc == 0 and not refusals:
            raise Refused(
                "preflight", "target is not a sorry stub: pre-flight found no sorryAx"
            )
    ok_line = f"candidate {theorem} ok"
    if res.rc == 0 and ok_line in lines and len(hashes) == 1 and not refusals:
        if expected is not None and hashes[0] != expected:
            raise Refused(
                "forbidden",
                f"type mismatch: the target's type hash is {hashes[0]}, the pre-flight's {expected}",
            )
        return hashes[0]
    axiom_lines = [ln for ln in refusals if "axiom" in ln and "not permitted" in ln]
    step = "axioms" if axiom_lines else "forbidden"
    raise Refused(step, _tail(res))


@dataclass
class _Plan:
    lib_dir: str
    files: dict[str, str]
    module: str
    theorem: str
    order: list[str]
    pairs: list[str]


def _lf(text: str) -> str:
    """`text` with `\\r\\n` read as `\\n`, as Lean reads it, so that Lean's byte offsets are
    offsets into the file written. A `\\r\\r\\n` would be read twice and is refused."""
    out = text.replace("\r\n", "\n")
    if "\r\n" in out:
        raise ValueError("the target module has a `\\r\\r\\n` line ending")
    return out


def _plan(request: dict) -> _Plan:
    files: dict[str, str] = dict(request["files"])
    target_rel = _module_path(request["module"])
    files[target_rel] = _lf(files[target_rel])
    table = json.loads(files["forbidden.json"])["forbidden"]
    pairs = [part for name, mod in table.items() for part in (name, mod)]
    return _Plan(
        request["project"],
        files,
        request["module"],
        request["theorem"],
        import_order(files, request["module"]),
        pairs,
    )


def _write_job(job: _Job, plan: _Plan) -> None:
    """Write the request's files under the job, unspliced; the target's file also goes to
    `orig`."""
    target_rel = _module_path(plan.module)
    for rel, text in plan.files.items():
        if rel == target_rel:
            (job.orig / rel).parent.mkdir(parents=True, exist_ok=True)
            (job.orig / rel).write_text(text, encoding="utf-8")
        dest = job.src / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(text, encoding="utf-8")


def _stages(run: _Run, plan: _Plan, candidate: str | None, expected: str | None) -> str:
    original = str(run.job.orig / _module_path(plan.module))
    for module in plan.order:
        is_target = module == plan.module
        extra = ["--target", plan.theorem, "--original", original] if is_target else []
        region = _target_region(run, plan, candidate) if is_target else None
        _prepass(run, module, extra)
        _build(run, module, region)
    if expected is None and plan.pairs:
        res = run.check_mode("preflight", "forbidden-names", *plan.pairs)
        if res.rc != 0:
            raise Refused("forbidden", _tail(res))
    for module in plan.order:
        _replay(run, module)
    for module in plan.order:
        _syntax(run, module)
    return _verdict(run, plan.module, plan.theorem, plan.pairs, expected)


@contextlib.contextmanager
def _job_dir(ctx: Context) -> Iterator[_Job]:
    """A fresh job directory under the state dir, with its `src`, `lib` and `orig`
    subdirectories made, deleted when the block ends."""
    jobs = ctx.state_dir / "jobs"
    jobs.mkdir(parents=True, exist_ok=True)
    root = Path(tempfile.mkdtemp(dir=jobs, prefix="job-"))
    try:
        job = _Job(
            root,
            root / "src",
            root / "root" / ".lake" / "build" / "lib" / "lean",
            root / "orig",
        )
        for d in (job.src, job.lib, job.orig):
            d.mkdir(parents=True, exist_ok=True)
        yield job
    finally:
        try:
            shutil.rmtree(root)
        except OSError as exc:  # cleanup: a leaked job must not mask the result
            log.error("could not delete job directory %s: %s", root, exc)


def _execute(
    ctx: Context,
    request: dict,
    candidate: str | None,
    expected: str | None,
    on_build_refused: Callable[[_Job, _Plan, Refused], None] | None = None,
) -> str:
    """Run one candidate (None: the request as posed) in a fresh job directory that is
    deleted afterwards. Returns the target's type hash or raises Refused. A build refusal
    first goes to `on_build_refused` with the job still on disk, then is raised."""
    plan = _plan(request)
    with _job_dir(ctx) as job:
        _write_job(job, plan)
        run = _Run(ctx, job, time.monotonic() + ctx.compile_timeout_s)
        try:
            return _stages(run, plan, candidate, expected)
        except Refused as exc:
            if on_build_refused is not None and exc.step == "build":
                on_build_refused(job, plan, exc)
            raise


def run_signatures(
    ctx: Context,
    request: dict,
    names: list[str],
    budget: int | None = None,
    timeout_s: float | None = None,
) -> sandbox.RunResult:
    """Run CheckProofs.lean's `signatures` mode on the request's target module, in a fresh job
    directory that is deleted afterwards. The request's files are written unspliced and no
    sibling is built, so the mode serves only modules that import core (Init, Std, Lean) and
    nothing built: the tests and the /health probe, not a project's own modules. `names` go to
    the mode verbatim, a leading `!` included. Raises Refused on a timeout and Cancelled when
    the job is cancelled, as every sandboxed step does."""
    files: dict[str, str] = dict(request["files"])
    target_rel = _module_path(request["module"])
    if target_rel in files:  # an absent target is the mode's refusal to report
        files[target_rel] = _lf(files[target_rel])
    plan = _Plan(
        request["project"], files, request["module"], request["theorem"], [], []
    )
    with _job_dir(ctx) as job:
        _write_job(job, plan)
        deadline = time.monotonic() + (timeout_s or ctx.compile_timeout_s)
        run = _Run(ctx, job, deadline)
        budget_args = [] if budget is None else ["--budget", str(budget)]
        return run.check_mode(
            "lookup", "signatures", plan.module, plan.theorem, *budget_args, *names
        )


@dataclass
class CheckOutcome:
    """`check_with_lookup`'s result: `check`'s verdict, plus the grounding feedback of a
    build refusal (None otherwise), the lookup's status (`none` when none ran), the names
    it was given and its wall time."""

    result: dict[str, str]
    feedback: str | None = None
    lookup: str = "none"
    names: list[str] = field(default_factory=list)
    lookup_s: float = 0.0


def _run_lookup(
    ctx: Context, job: _Job, plan: _Plan, names: list[str], forbidden: list[str]
) -> tuple[str, str, float]:
    """The R5 mode in the check's own job (siblings built) under a fresh deadline:
    (status, text, seconds). Any failure but Cancelled is a `failed:` status: an `exit`,
    `no done line` or `done` failure is logged with the last 500 characters of the mode's stdout
    and stderr, a `refused:<step>` failure with the refusal's detail, and any other exception with
    `log.exception`; Cancelled propagates."""
    run = _Run(ctx, job, time.monotonic() + ctx.compile_timeout_s)
    started = time.monotonic()
    out = ""
    try:
        res = run.check_mode("lookup", "signatures", plan.module, plan.theorem, *names)
        out = _text(res.stdout) + _text(res.stderr)
        status, text = lookup.parse_lookup(
            _text(res.stdout), len(names), forbidden, res.rc
        )
    except Cancelled:
        raise
    except Refused as exc:
        status, text, out = f"failed:refused:{exc.step}", "", exc.detail
    except Exception as exc:  # any other failure: the attempt stays refused:build
        status, text = f"failed:error:{type(exc).__name__}", ""
        log.exception("lookup %s", status.removeprefix("failed:"))
        return status, text, time.monotonic() - started
    if status.startswith("failed:"):
        log.warning("lookup %s: %s", status.removeprefix("failed:"), out[-500:])
    return status, text, time.monotonic() - started


def check_with_lookup(
    ctx: Context,
    request: dict,
    candidate: str,
    type_hash: str,
    forbidden: list[str],
) -> CheckOutcome:
    """`check`, and on a build refusal the R6 lookup in the same job before it is removed
    (the `_execute` hook). The result is `check`'s; `feedback` is R7's text for /prove."""
    outcomes: list[CheckOutcome] = []

    def on_build_refused(job: _Job, plan: _Plan, exc: Refused) -> None:
        outcomes.append(_build_outcome(ctx, job, plan, candidate, exc, forbidden))

    try:
        _execute(ctx, request, candidate, type_hash, on_build_refused)
    except ValueError as exc:
        return CheckOutcome(_refusal("request", str(exc)))
    except Refused as exc:
        return outcomes[0] if outcomes else CheckOutcome(_refusal(exc.step, exc.detail))
    return CheckOutcome({"status": "pass"})


def _build_outcome(
    ctx: Context,
    job: _Job,
    plan: _Plan,
    candidate: str,
    exc: Refused,
    forbidden: list[str],
) -> CheckOutcome:
    result = _refusal(exc.step, exc.detail)
    if exc.findings is None:
        errors = lookup.cap(exc.detail, lookup.ERROR_CAP)
    else:
        errors = lookup.error_blocks(exc.findings)
    names = lookup.collect_names(candidate, exc.findings or "", forbidden)
    if not names:
        return CheckOutcome(result, errors)
    status, text, seconds = _run_lookup(ctx, job, plan, names, forbidden)
    return CheckOutcome(
        result, lookup.feedback(errors, status, text), status, names, seconds
    )


def preflight(ctx: Context, request: dict) -> Preflight:
    """Design §3 step 0: the pipeline on the request as posed. The only refusal it
    accepts is the target's own `sorryAx`; any other is returned at step `preflight`
    (a pre-pass refusal keeps its own step, R21)."""
    try:
        return Preflight(type_hash=_execute(ctx, request, None, None))
    except ValueError as exc:
        return Preflight(refusal=_refusal("request", str(exc)))
    except Refused as exc:
        if exc.step in ("prepass", "preflight"):
            return Preflight(refusal=_refusal(exc.step, exc.detail))
        return Preflight(refusal=_refusal("preflight", f"{exc.step}: {exc.detail}"))


def check(
    ctx: Context, request: dict, candidate: str, type_hash: str
) -> dict[str, str]:
    """Check `candidate` against the target; `type_hash` is the pre-flight's."""
    try:
        _execute(ctx, request, candidate, type_hash)
    except ValueError as exc:
        return _refusal("request", str(exc))
    except Refused as exc:
        return _refusal(exc.step, exc.detail)
    return {"status": "pass"}


def run_check(
    ctx: Context,
    request: dict,
    roots: frozenset[str],
    *,
    sandbox_unavailable: str | None = None,
) -> dict[str, str]:
    """`POST /check`: validate, pre-flight, then the candidate."""
    findings = validate(
        request,
        roots,
        sandbox_unavailable=sandbox_unavailable,
        scratch_dir=ctx.state_dir,
    )
    if findings:
        return _refusal("request", "; ".join(findings))
    pre = preflight(ctx, request)
    if pre.refusal is not None or pre.type_hash is None:
        return pre.refusal or _refusal("preflight", "no type hash recorded")
    return check(ctx, request, request["candidate"], pre.type_hash)
