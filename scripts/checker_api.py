"""The part of `scripts/check_project_readmes.py` that other scripts call, typed.

The planner and the renderer both read the declared projects through the checker.
This module owns the one `Checker` Protocol that describes that surface, so pyright
checks every call against it, and the loader that returns the checker as that type.
Callers put the repository root on `sys.path` first (they run under `python3 -I`,
which has no script directory on it), then import this module.
"""

from pathlib import Path
from typing import Protocol, cast


class Checker(Protocol):
    """The checker functions the planner and the renderer use."""

    InputError: type[Exception]

    def declared_libs(self, root: Path) -> list[tuple[str, str]]: ...

    def valid_projects(self, libs: list[tuple[str, str]]) -> list[str]: ...


def load_checker() -> Checker:
    """The checker module, typed as `Checker`."""
    from scripts import check_project_readmes

    return cast(Checker, check_project_readmes)
