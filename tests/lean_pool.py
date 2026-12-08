"""Pool size for the Lean probe suites, bounded by available memory.

A probe case runs `lean`, and a `lean --run` of scripts/CheckProofs.lean imports
`Lean`. Measured 2026-12-08 as the drop in system MemAvailable over
tests/test_check_proofs_lean.py (summed RSS overcounts: every `lean` maps the same
.olean files): 37.9 GiB with one worker per case (76), 11.1 GiB with 7, about
1.6 GiB a worker. One worker per case overran the 16 GB hosted runner, which killed
`make test-python` with SIGTERM mid-suite, so the pool is sized by MemAvailable.
"""

from pathlib import Path

# Measured about 1.6 GiB a worker, rounded up so the estimate errs toward fewer workers.
BYTES_PER_WORKER = 2 * 1024**3
MEMINFO = Path("/proc/meminfo")


def _available_bytes(meminfo_path: Path) -> int | None:
    """MemAvailable in bytes, or None when the file or the field is unreadable."""
    try:
        text = meminfo_path.read_text(encoding="ascii")
    except (OSError, UnicodeDecodeError):
        return None
    for line in text.splitlines():
        key, _, rest = line.partition(":")
        if key != "MemAvailable":
            continue
        fields = rest.split()
        if len(fields) != 2 or fields[1] != "kB" or not fields[0].isdigit():
            return None
        return int(fields[0]) * 1024
    return None


def workers(cases: int, cap: int | None = None, meminfo_path: Path = MEMINFO) -> int:
    """Threads for a pool running `cases` probe cases: one per case, at most `cap`,
    and at most one per BYTES_PER_WORKER of available memory. Unknown memory (no
    /proc/meminfo, as on macOS) runs serially. Never below 1, which
    ThreadPoolExecutor requires."""
    limit = max(cases, 1)
    if cap is not None:
        limit = min(limit, cap)
    available = _available_bytes(meminfo_path)
    by_memory = 1 if available is None else available // BYTES_PER_WORKER
    return max(1, min(limit, by_memory))
