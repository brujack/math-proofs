"""The stage-1 forbidden-token filter, shared by the checker and the Lean worker.

Standard library only: the worker imports this file without the rest of the repo.
"""

import re

FORBIDDEN_WORDS = (
    "native_decide",
    "bv_decide",
    "bv_check",
    "skipKernelTC",
    "implemented_by",
    "extern",
)
# These end at their `?`, so a name that continues after it is still a hit.
FORBIDDEN_QUERY_TACTICS = ("exact?", "apply?", "simp?", "simp_all?", "rw?", "aesop?")
# A raw-text pre-filter: nothing is blanked, comments and strings included, so it can
# only over-report. `example`, `axiom`, `unsafe` and `prelude` need Lean's own parser
# and are refused by R17, not here. The left boundary follows Lean's identifier-start
# characters (ASCII letters and `_`), not Python's `\w`: a digit, `\u03bb`, `\u00b2` or
# any other Unicode letter before a token is deliberately a boundary, since
# `iterate 1native_decide` is the tactic after a numeral. That over-reports, which fails
# closed. `.` and `\u00ab` are boundaries too, so `debug.\u00abskipKernelTC\u00bb` matches.
LEFT_EDGE = r"(?<![A-Za-z_])"
FORBIDDEN_RE = re.compile(
    "|".join(
        [
            LEFT_EDGE + "(?:" + "|".join(FORBIDDEN_WORDS) + r")(?!\w)",
            LEFT_EDGE
            + "(?:"
            + "|".join(re.escape(t) for t in FORBIDDEN_QUERY_TACTICS)
            + ")",
            r"\+\s*native(?!\w)",
            LEFT_EDGE + r"native\s*:=",
        ]
    )
)
