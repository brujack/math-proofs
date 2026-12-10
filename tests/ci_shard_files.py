"""Lists the test files of one CI shard, one per line, for `make test-python PY_SHARD=`.

The shards live in tests/ci_shards.json (shard name -> test file names). An unknown
shard, a shards file that is not a name-to-list mapping, or a listed file that does
not exist is an error: a shard that quietly ran fewer files would pass CI green.
"""

import argparse
import json
import sys
from pathlib import Path

TESTS = Path(__file__).resolve().parent


class ShardError(Exception):
    """The shard cannot be resolved to existing test files."""


def shard_files(name: str, shards_path: Path, tests_dir: Path) -> list[str]:
    try:
        raw = json.loads(shards_path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as exc:
        raise ShardError(f"cannot read shards file {shards_path}: {exc}") from exc
    if not isinstance(raw, dict) or not all(
        isinstance(v, list) and all(isinstance(f, str) for f in v) for v in raw.values()
    ):
        raise ShardError(f"{shards_path} must map shard names to lists of file names")
    if name not in raw:
        raise ShardError(
            f"unknown shard '{name}' (known shards: {', '.join(sorted(raw))})"
        )
    files: list[str] = raw[name]
    missing = [f for f in files if not (tests_dir / f).is_file()]
    if missing:
        raise ShardError(f"shard '{name}' lists missing files: {', '.join(missing)}")
    return files


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("shard")
    parser.add_argument("--shards", type=Path, default=TESTS / "ci_shards.json")
    parser.add_argument("--tests-dir", type=Path, default=TESTS)
    args = parser.parse_args(argv)
    try:
        files = shard_files(args.shard, args.shards, args.tests_dir)
    except ShardError as exc:
        print(f"test-python: {exc}", file=sys.stderr)
        return 1
    print("\n".join(files))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
