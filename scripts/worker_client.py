#!/usr/bin/env python3
"""Client of the Lean worker (R20, R31; the request is R13's, /prove is R14's).

    worker_client.py health
    worker_client.py check <project> <theorem> <candidate-file>
    worker_client.py prove <project> <theorem> [--engine {qwen4,opus,fable}] [--apply]
    worker_client.py selftest

`<project>` is a project directory of this repository (`euclid`); the client reads its
`.lean` files and `forbidden.json` from the working tree, leaves out `challenge/`, and sets
the target theorem's body to `sorry` in memory. `check` and `prove` never write the tree;
`prove --apply` splices a closed proof into the module file and is the one write.

`MATH_PROOFS_WORKER_URL` names the worker (default http://127.0.0.1:8082); proxy settings
are ignored. `--apply` refuses a module file that changed since the request was read, and
writes through a temp file and os.replace, keeping the file's line endings.

Exit codes (R20): 0 `pass` or `closed`; 1 `refused` or `open`; 2 usage error, or a target
whose body cannot be located; 3 worker busy; 4 `--apply` cannot write; 5 Mathlib rev mismatch
or missing, or no readable local manifest; 6 HTTP 400, 404 or 413; 7 no worker answers
/health; 8 sandbox (or, for `prove`, the model) unhealthy, or a frontier `--engine`
whose /health `frontier_ok` is not true (`frontier engine unavailable: <reason>`);
9 HTTP 5xx, a check or prove timeout, or an answer the client cannot read; 130 interrupted.

Standard library only (R23).
"""

from __future__ import annotations

import argparse
import http.client
import json
import os
import re
import shutil
import sys
import tempfile
import urllib.error
import urllib.request
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from http import HTTPStatus
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
FIXTURE_DIR = REPO_ROOT / "tests" / "fixtures" / "worker-fixture"
URL_ENV = "MATH_PROOFS_WORKER_URL"
DEFAULT_URL = "http://127.0.0.1:8082"
HEALTH_TIMEOUT_S = 30.0
CHECK_TIMEOUT_S = 1800.0
# 8 attempts of (900 s model + 2 x 300 s compile), plus slack: /prove is synchronous.
PROVE_TIMEOUT_S = 8 * (900.0 + 2 * 300.0) + 600.0

ENGINES = ("qwen4", "opus", "fable")
FRONTIER_ENGINES = frozenset({"opus", "fable"})
EXIT_USAGE = 2
EXIT_BUSY = 3
EXIT_APPLY = 4
EXIT_MISMATCH = 5
EXIT_REQUEST = 6
EXIT_NO_WORKER = 7
EXIT_UNHEALTHY = 8
EXIT_SERVER = 9
EXIT_INTERRUPTED = 130

CHECK_STATUSES = frozenset({"pass", "refused"})
PROVE_STATUSES = frozenset({"closed", "open", "refused"})
REQUEST_ERRORS = (
    HTTPStatus.BAD_REQUEST,
    HTTPStatus.NOT_FOUND,
    HTTPStatus.REQUEST_ENTITY_TOO_LARGE,
)

SELFTEST_GOOD = "fun n => Nat.add_zero n"
SELFTEST_CITING = "fun n => (Nat.add_comm n 0).trans (Nat.zero_add n)"
EUCLID_THEOREM = "Euclid.exists_prime_gt"

_OPENERS = "([{⟨"
_CLOSERS = ")]}⟩"


class ClientError(Exception):
    """A failure with its exit code; the message goes to stderr."""

    def __init__(self, code: int, message: str) -> None:
        super().__init__(message)
        self.code = code
        self.message = message


def worker_url(env: Mapping[str, str]) -> str:
    return env.get(URL_ENV) or DEFAULT_URL


# --- the worker's HTTP API ------------------------------------------------------------


@dataclass(frozen=True)
class Reply:
    """An HTTP answer; `body` is None when it is not a JSON object."""

    status: int
    body: dict | None

    @property
    def fields(self) -> dict:
        return self.body if self.body is not None else {}


def _parse(raw: bytes) -> dict | None:
    try:
        value = json.loads(raw)
    except ValueError:
        return None
    return value if isinstance(value, dict) else None


class Client:
    def __init__(self, url: str) -> None:
        self.url = url.rstrip("/")

    def call(
        self, path: str, payload: dict | None, timeout: float, timeout_code: int
    ) -> Reply:
        """GET `path`, or POST `payload` there. A timeout exits `timeout_code`; any other
        failure to get an HTTP answer means no worker is there (7)."""
        data = None if payload is None else json.dumps(payload).encode("utf-8")
        request = urllib.request.Request(
            self.url + path,
            data=data,
            method="GET" if data is None else "POST",
            headers={} if data is None else {"Content-Type": "application/json"},
        )
        try:
            # An empty ProxyHandler: the worker is addressed directly, never via http_proxy.
            opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
            with opener.open(request, timeout=timeout) as resp:
                return Reply(resp.status, _parse(resp.read()))
        except urllib.error.HTTPError as err:
            return Reply(err.code, _parse(err.read()))
        except (OSError, http.client.HTTPException) as err:
            if isinstance(err, TimeoutError) or isinstance(
                getattr(err, "reason", None), TimeoutError
            ):
                raise self._timeout(timeout, timeout_code) from err
            raise self._lost(path, err, timeout_code) from err

    def _lost(self, path: str, err: Exception, code: int) -> ClientError:
        """No answer at all: no worker for /health, a worker that went away after it."""
        if code == EXIT_NO_WORKER:
            return self._timeout(0.0, code)
        return ClientError(
            code, f"lean worker at {self.url} stopped answering during {path}: {err}"
        )

    def _timeout(self, timeout: float, code: int) -> ClientError:
        if code == EXIT_NO_WORKER:
            return ClientError(
                code,
                f"no lean worker at {self.url}: set {URL_ENV} (worker/DEPLOY.md)",
            )
        return ClientError(
            code, f"lean worker at {self.url} gave no answer within {timeout:g} s"
        )


def _status_error(reply: Reply) -> ClientError:
    detail = reply.fields.get("detail", "")
    if reply.status in REQUEST_ERRORS:
        return ClientError(
            EXIT_REQUEST, f"worker answered HTTP {reply.status}: {detail}"
        )
    if reply.status >= HTTPStatus.INTERNAL_SERVER_ERROR:
        return ClientError(
            EXIT_SERVER, f"worker answered HTTP {reply.status}: {detail}"
        )
    return ClientError(EXIT_SERVER, f"unexpected HTTP {reply.status} from the worker")


def local_mathlib_rev(root: Path = REPO_ROOT) -> str:
    try:
        manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
        for package in manifest["packages"]:
            if package["name"] == "mathlib":
                return str(package["rev"])
    except (OSError, ValueError, KeyError, TypeError) as err:
        raise ClientError(
            EXIT_MISMATCH,
            f"cannot read the local Mathlib rev from lake-manifest.json: {err}",
        ) from err
    raise ClientError(EXIT_MISMATCH, "lake-manifest.json has no mathlib package")


def require_healthy(client: Client, engine: str | None) -> dict:
    """The worker's /health, or the R20 exit for a mismatch (5) or an unhealthy worker (8)."""
    reply = client.call("/health", None, HEALTH_TIMEOUT_S, EXIT_NO_WORKER)
    if reply.status != HTTPStatus.OK:
        raise _status_error(reply)
    if reply.body is None:
        raise ClientError(EXIT_SERVER, "unreadable /health answer from the worker")
    health = reply.body
    local = local_mathlib_rev()
    remote = health.get("mathlib_rev")
    if remote != local:
        shown = remote if isinstance(remote, str) and remote else "missing"
        raise ClientError(
            EXIT_MISMATCH,
            f"worker Mathlib {shown} != local {local}; "
            "bump the worker's pinned math-proofs SHA",
        )
    if health.get("sandbox_ok") is not True:
        detail = health.get("sandbox_detail") or "sandbox_ok is false"
        raise ClientError(
            EXIT_UNHEALTHY, f"lean worker unhealthy: {detail}; report to the operator"
        )
    if engine in FRONTIER_ENGINES:
        if health.get("frontier_ok") is not True:
            reason = health.get("frontier_reason") or "frontier_ok missing"
            raise ClientError(EXIT_UNHEALTHY, f"frontier engine unavailable: {reason}")
    elif engine is not None and health.get("model_reachable") is not True:
        raise ClientError(
            EXIT_UNHEALTHY,
            "lean worker unhealthy: model_reachable is false; report to the operator",
        )
    return health


def _busy_message(body: dict) -> str:
    if "project" in body and "theorem" in body:
        return f"lean worker busy: proving {body['project']} {body['theorem']}; retry later"
    return "lean worker busy: retry later"


def result_of(reply: Reply, allowed: frozenset[str]) -> dict:
    """The body of a 200 answer whose status is in `allowed`; else the R20 exit."""
    body = reply.fields
    if reply.status == HTTPStatus.SERVICE_UNAVAILABLE and body.get("status") == "busy":
        raise ClientError(EXIT_BUSY, _busy_message(body))
    if reply.status != HTTPStatus.OK:
        raise _status_error(reply)
    if reply.body is None or body.get("status") not in allowed:
        raise ClientError(
            EXIT_SERVER, f"unexpected answer from the worker: {json.dumps(reply.body)}"
        )
    proof = body.get("proof")
    if body["status"] == "closed" and not (isinstance(proof, str) and proof.strip()):
        raise ClientError(EXIT_SERVER, "worker answered closed without a proof")
    return body


def exit_for(result: dict) -> int:
    return 0 if result["status"] in ("pass", "closed") else 1


# --- reading a project ----------------------------------------------------------------


_DECL_END = re.compile(r"\n(?=\S)")
_BINDER = re.compile(r"\b(?:let|have)\b")
_CHAR_LITERAL = re.compile(r"'(?:[^'\\\n]|\\[^\n][^'\n]*)'")


def _line_comment_end(text: str, at: int) -> int:
    stop = text.find("\n", at)
    return len(text) if stop < 0 else stop


def _block_comment_end(text: str, at: int) -> int:
    """Index just past the block comment opening at `at`; `/- -/` nests."""
    depth = 0
    i = at
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif text.startswith("-/", i):
            depth -= 1
            i += 2
            if depth == 0:
                return i
        else:
            i += 1
    return len(text)


def _string_end(text: str, at: int) -> int:
    i = at + 1
    while i < len(text):
        if text[i] == "\\":
            i += 2
        elif text[i] == '"':
            return i + 1
        else:
            i += 1
    return len(text)


def _opaque_span(text: str, at: int) -> tuple[int, bool] | None:
    """(end, is_comment) of the comment, string or character literal starting at `at`."""
    if text.startswith("--", at):
        return _line_comment_end(text, at), True
    if text.startswith("/-", at):
        return _block_comment_end(text, at), True
    if text[at] == '"':
        return _string_end(text, at), False
    char = _CHAR_LITERAL.match(text, at) if text[at] == "'" else None
    return (char.end(), False) if char else None


def _code_view(text: str) -> str:
    """`text` with each comment blanked (newlines kept) and each string or character
    literal turned into `_`, so brackets, `:=` and column 0 can be read off it with the
    same indices."""
    out: list[str] = []
    i = 0
    while i < len(text):
        span = _opaque_span(text, i)
        if span is None:
            out.append(text[i])
            i += 1
            continue
        end, is_comment = span
        chunk = text[i:end]
        out.append(re.sub(r"[^\n]", " ", chunk) if is_comment else "_" * len(chunk))
        i = end
    return "".join(out)


def _decl_pattern(theorem: str) -> re.Pattern[str]:
    last = theorem.rsplit(".", 1)[-1]
    return re.compile(
        r"(?m)^[ \t]*(?:@\[[^\]\n]*\][ \t]*)*(?:(?:private|protected|nonrec)[ \t]+)*"
        r"theorem[ \t]+(?:[A-Za-z_][A-Za-z0-9_']*\.)*"
        + re.escape(last)
        + r"(?![A-Za-z0-9_'.])"
    )


def _top_level_assign(view: str, start: int, limit: int) -> int:
    """Index of the first `:=` in `view[start:limit]` outside every bracket. A `let` or
    `have` outside brackets before it makes the choice a guess, so it is refused."""
    depth = 0
    outside: list[str] = []
    for at in range(start, limit):
        char = view[at]
        depth += (char in _OPENERS) - (char in _CLOSERS)
        if depth != 0:
            continue
        if view.startswith(":=", at):
            if _BINDER.search("".join(outside)):
                raise ValueError("the statement has a let or have before its `:=`")
            return at
        outside.append(char)
    raise ValueError("no `:=` found")


def _body_span(text: str, theorem: str) -> tuple[int, int] | None:
    """(start, end) of the body of `theorem`'s one declaration in `text`: after the first
    `:=` outside every bracket, up to the last code character before the next declaration
    (the next line with code in column 0). Comments and strings are never read as code.
    None when it is not declared; a ValueError when its body cannot be located."""
    view = _code_view(text)
    found = list(_decl_pattern(theorem).finditer(view))
    if not found:
        return None
    if len(found) > 1:
        raise ValueError(f"theorem {theorem} is declared {len(found)} times")
    stop = _DECL_END.search(view, found[0].end())
    limit = stop.start() if stop else len(view)
    assign = _top_level_assign(view, found[0].end(), limit) + len(":=")
    if not view[assign:limit].strip():
        raise ValueError("the body is empty: it starts in column 0")
    return assign, assign + len(view[assign:limit].rstrip())


@dataclass(frozen=True)
class Project:
    """A project as the worker needs it: the request fields, and where the target lives."""

    name: str
    theorem: str
    module: str
    module_file: Path
    module_text: str
    original_body: str
    files: dict[str, str]

    def request(self) -> dict:
        return {
            "project": self.name,
            "files": self.files,
            "module": self.module,
            "theorem": self.theorem,
        }


def _read_raw(path: Path) -> str:
    """The file's text with its line endings untouched."""
    with path.open(encoding="utf-8", newline="") as handle:
        return handle.read()


def _is_plain(path: Path, root: Path, rel: Path) -> bool:
    """`path` lies at `rel` under the resolved `root` with no symlink on the way."""
    return path.resolve() == root / rel


def _note_skipped(path: Path) -> None:
    print(f"worker_client.py: skipped symlink {path}", file=sys.stderr)


def _solution_files(root: Path) -> dict[str, str]:
    real = root.resolve()
    files: dict[str, str] = {}
    for path in sorted(root.rglob("*.lean")):
        rel = path.relative_to(root)
        if rel.parts[0] == "challenge" or any(p.startswith(".") for p in rel.parts):
            continue
        if _is_plain(path, real, rel):
            files[rel.as_posix()] = _read_raw(path)
        else:
            _note_skipped(path)
    forbidden = root / "forbidden.json"
    if forbidden.is_file():
        if _is_plain(forbidden, real, Path("forbidden.json")):
            files["forbidden.json"] = _read_raw(forbidden)
        else:
            _note_skipped(forbidden)
    return files


def _find_target(files: dict[str, str], theorem: str) -> tuple[str, tuple[int, int]]:
    hits = []
    for rel, text in files.items():
        if not rel.endswith(".lean"):
            continue
        try:
            span = _body_span(text, theorem)
        except ValueError as err:
            raise ValueError(f"cannot locate the body of {theorem} in {rel}") from err
        if span is not None:
            hits.append((rel, span))
    if len(hits) != 1:
        raise ValueError(f"theorem {theorem} is declared in {len(hits)} files, not one")
    return hits[0]


def _lf(text: str) -> str:
    return text.replace("\r\n", "\n")


def load_project(arg: str, theorem: str) -> Project:
    """The project directory `arg` (relative to the repository root, or absolute), read
    from the working tree with the target's body replaced by `sorry`. The request carries
    LF line endings; the module's own text is kept for `--apply`."""
    root = REPO_ROOT / arg
    if not root.is_dir():
        raise ValueError(f"project directory {root} does not exist")
    try:
        raw = _solution_files(root)
        rel, (start, end) = _find_target(raw, theorem)
    except (OSError, UnicodeDecodeError) as err:
        raise ValueError(f"cannot read project {arg}: {err}") from err
    text = raw[rel]
    sent = {**raw, rel: text[:start] + " sorry" + text[end:]}
    return Project(
        name=root.name,
        theorem=theorem,
        module=rel.removesuffix(".lean").replace("/", "."),
        module_file=root / rel,
        module_text=text,
        original_body=_lf(text[start:end]).strip(),
        files={name: _lf(body) for name, body in sent.items()},
    )


def _apply_error(path: Path, reason: object) -> ClientError:
    return ClientError(EXIT_APPLY, f"cannot apply the proof to {path}: {reason}")


def _replace_atomically(path: Path, text: str) -> None:
    """Write `text` to `path` through a temp file beside it and os.replace."""
    fd, name = tempfile.mkstemp(dir=path.parent, prefix=f".{path.name}.", suffix=".tmp")
    temp = Path(name)
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="") as handle:
            handle.write(text)
        shutil.copymode(path, temp)
        os.replace(temp, path)
    finally:
        temp.unlink(missing_ok=True)


def apply_proof(project: Project, proof: str) -> None:
    """Replace the target's body in the module file with `proof`, in the file's own line
    endings. Refuses when the file is no longer the text the request was built from."""
    path = project.module_file
    try:
        text = _read_raw(path)
        if text != project.module_text:
            raise _apply_error(path, "the file changed since the request was read")
        span = _body_span(text, project.theorem)
        if span is None:
            raise ValueError(f"theorem {project.theorem} is gone from the file")
        eol = "\r\n" if "\r\n" in text else "\n"
        body = _lf(proof).strip().replace("\n", eol)
        _replace_atomically(path, text[: span[0]] + " " + body + text[span[1] :])
    except (OSError, ValueError) as err:
        raise _apply_error(path, err) from err


# --- commands -------------------------------------------------------------------------


def _print(result: dict) -> None:
    print(json.dumps(result))


def cmd_health(client: Client, args: argparse.Namespace) -> int:
    _print(require_healthy(client, engine=None))
    return 0


def cmd_check(client: Client, args: argparse.Namespace) -> int:
    project = load_project(args.project, args.theorem)
    try:
        candidate = Path(args.candidate_file).read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as err:
        raise ValueError(f"cannot read the candidate file: {err}") from err
    require_healthy(client, engine=None)
    reply = client.call(
        "/check",
        {**project.request(), "candidate": candidate},
        CHECK_TIMEOUT_S,
        EXIT_SERVER,
    )
    result = result_of(reply, CHECK_STATUSES)
    _print(result)
    return exit_for(result)


def cmd_prove(client: Client, args: argparse.Namespace) -> int:
    project = load_project(args.project, args.theorem)
    require_healthy(client, engine=args.engine)
    result = result_of(
        client.call(
            "/prove",
            {**project.request(), "engine": args.engine},
            PROVE_TIMEOUT_S,
            EXIT_SERVER,
        ),
        PROVE_STATUSES,
    )
    _print(result)
    if args.apply and result["status"] == "closed":
        apply_proof(project, str(result["proof"]))
    return exit_for(result)


def _selftest_cases() -> list[tuple[str, Project, str, str, str | None]]:
    """(name, project, candidate, expected status, expected step) per R31."""
    fixture = load_project(str(FIXTURE_DIR), "headline")
    euclid = load_project("euclid", EUCLID_THEOREM)
    return [
        ("fixture: known-good candidate", fixture, SELFTEST_GOOD, "pass", None),
        (
            "fixture: citation of Nat.add_comm",
            fixture,
            SELFTEST_CITING,
            "refused",
            "forbidden",
        ),
        ("euclid: the real proof", euclid, euclid.original_body, "pass", None),
    ]


def cmd_selftest(client: Client, args: argparse.Namespace) -> int:
    cases = _selftest_cases()
    health = require_healthy(client, engine=None)
    failures = 0
    for name, project, candidate, status, step in cases:
        reply = client.call(
            "/check",
            {**project.request(), "candidate": candidate},
            CHECK_TIMEOUT_S,
            EXIT_SERVER,
        )
        body = result_of(reply, CHECK_STATUSES)
        if body["status"] == status and body.get("step") == step:
            print(f"selftest: {name}: ok")
        else:
            failures += 1
            print(
                f"selftest: {name}: FAIL, expected {status} {step or ''}, got {json.dumps(body)}"
            )
    if health.get("lookup_ok") is not True:
        print(f"selftest: lookup: WARN, {health.get('lookup_detail', '')}")
    if failures:
        return 1
    print(f"selftest: ok ({len(cases)}/{len(cases)})")
    return 0


# --- entry point ----------------------------------------------------------------------


def _parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="worker_client.py",
        description=f"Client of the Lean worker; {URL_ENV} names it (default {DEFAULT_URL}).",
    )
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser(
        "health", help="print /health; exit 5, 7 or 8 when the worker is unfit"
    )
    check = sub.add_parser(
        "check", help="check one candidate against the target theorem"
    )
    check.add_argument("project")
    check.add_argument("theorem")
    check.add_argument("candidate_file")
    prove = sub.add_parser("prove", help="ask the worker's model for a proof")
    prove.add_argument("project")
    prove.add_argument("theorem")
    prove.add_argument(
        "--engine",
        choices=ENGINES,
        default="qwen4",
        help="the engine that proves: qwen4 (default), opus or fable",
    )
    prove.add_argument(
        "--apply", action="store_true", help="splice a closed proof into the file"
    )
    sub.add_parser("selftest", help="check the fixture and euclid against the worker")
    return parser


COMMANDS = {
    "health": cmd_health,
    "check": cmd_check,
    "prove": cmd_prove,
    "selftest": cmd_selftest,
}


def main(argv: Sequence[str] | None = None) -> int:
    args = _parser().parse_args(argv)
    client = Client(worker_url(os.environ))
    try:
        return COMMANDS[args.command](client, args)
    except ValueError as err:
        print(f"worker_client.py: {err}", file=sys.stderr)
        return EXIT_USAGE
    except ClientError as err:
        print(err.message, file=sys.stderr)
        return err.code
    except KeyboardInterrupt:
        # For prove, closing the socket on the way out cancels the worker's job; /check has no
        # disconnect watcher, so a check already running completes on the worker.
        print("interrupted", file=sys.stderr)
        return EXIT_INTERRUPTED


if __name__ == "__main__":
    sys.exit(main())
