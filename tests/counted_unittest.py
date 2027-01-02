"""`python3 -m unittest`, with one more line at the end that accounts for every test.

    Accounted: found=5 ran=3 skipped_with_class=2 missing=0

tests/run_parallel.py reads it. `Ran N tests` alone cannot show a run that stopped early:
a class or module that skips itself in setUpClass or setUpModule lowers N as well.
"""

from __future__ import annotations

import os
import sys
import unittest
from collections.abc import Iterator

# As with `python3 -m unittest`: the current folder, not the folder of this file.
sys.path[0] = os.getcwd()


def _cases(
    suite: unittest.TestSuite | unittest.TestCase,
) -> Iterator[unittest.TestCase]:
    if isinstance(suite, unittest.TestCase):
        yield suite
        return
    for item in suite:
        yield from _cases(item)


def _class_name(case: unittest.TestCase) -> str:
    return f"{type(case).__module__}.{type(case).__qualname__}"


class AccountedResult(unittest.TextTestResult):
    """Also keeps which tests started, and which classes and modules skipped themselves."""

    def __init__(self, *args, **kwargs) -> None:
        super().__init__(*args, **kwargs)
        self.started: set[int] = set()
        self.skipped_whole: set[str] = set()

    def startTest(self, test: unittest.TestCase) -> None:
        self.started.add(id(test))
        super().startTest(test)

    def addSkip(self, test: unittest.TestCase, reason: str) -> None:
        # unittest reports these as "setUpClass (module.Class)" and "setUpModule (module)"
        what, _, name = test.id().partition(" (")
        if what in ("setUpClass", "setUpModule"):
            self.skipped_whole.add(name.removesuffix(")"))
        super().addSkip(test, reason)


class AccountedRunner(unittest.TextTestRunner):
    resultclass = AccountedResult

    def run(self, test: unittest.TestSuite | unittest.TestCase) -> AccountedResult:
        # Kept alive here: a suite drops each test after running it, and ids are reused.
        cases = list(_cases(test))
        result = super().run(test)
        assert isinstance(result, AccountedResult)
        left = [case for case in cases if id(case) not in result.started]
        skipped = [
            case
            for case in left
            if _class_name(case) in result.skipped_whole
            or type(case).__module__ in result.skipped_whole
        ]
        self.stream.writeln(
            f"Accounted: found={len(cases)} ran={len(cases) - len(left)} "
            f"skipped_with_class={len(skipped)} missing={len(left) - len(skipped)}"
        )
        self.stream.flush()
        return result


if __name__ == "__main__":
    unittest.main(module=None, testRunner=AccountedRunner)
