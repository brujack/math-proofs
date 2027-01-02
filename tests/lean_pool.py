"""Pool size for the Lean probe suites, bounded by available memory and usable CPUs.

A probe case runs `lean`, and a `lean --run` of scripts/CheckProofs.lean imports
`Lean`. Measured 2026-12-08 as the drop in system MemAvailable over
tests/test_check_proofs_lean.py (summed RSS overcounts: every `lean` maps the same
.olean files): 37.9 GiB with one worker per case (76), 11.1 GiB with 7, about
1.6 GiB a worker. One worker per case overran the 16 GB hosted runner, which killed
`make test-python` with SIGTERM mid-suite, so the pool is sized by MemAvailable.

Memory alone is not enough. Measured 2026-12-09 with `taskset -c 0,1` (the hosted
runner has 2 vCPUs): the suite took 2061 s and 25 tests in tests/test_worker.py (since split into test_worker_*.py) failed
with `compile_timeout_s (240) expired`, because a pool sized by memory on a large host
ran many `lean` processes at once on 2 CPUs and starved each past its budget. The pool
is therefore also capped by the CPUs this process may use.
"""

import os
from pathlib import Path

# Measured about 1.6 GiB a worker, rounded up so the estimate errs toward fewer workers.
BYTES_PER_WORKER = 2 * 1024**3
MEMINFO = Path("/proc/meminfo")


def available_bytes(meminfo_path: Path = MEMINFO) -> int | None:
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


def usable_cpus() -> int:
    """CPUs this process may run on: the affinity mask where the OS has one (so
    `taskset` counts), else os.cpu_count(). At least 1."""
    getaffinity = getattr(os, "sched_getaffinity", None)
    count = len(getaffinity(0)) if getaffinity is not None else os.cpu_count()
    return max(1, count or 1)


def workers(
    cases: int,
    cap: int | None = None,
    meminfo_path: Path = MEMINFO,
    cpus: int | None = None,
) -> int:
    """Threads for a pool running `cases` probe cases: one per case, at most `cap`,
    at most one per usable CPU (`cpus`, default usable_cpus()), and at most one per
    BYTES_PER_WORKER of available memory. Unknown memory (no /proc/meminfo, as on
    macOS) runs serially. Never below 1, which ThreadPoolExecutor requires."""
    limit = max(cases, 1)
    if cap is not None:
        limit = min(limit, cap)
    limit = min(limit, max(1, usable_cpus() if cpus is None else cpus))
    available = available_bytes(meminfo_path)
    by_memory = 1 if available is None else available // BYTES_PER_WORKER
    return max(1, min(limit, by_memory))
