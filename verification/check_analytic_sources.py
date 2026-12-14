#!/usr/bin/env python3
"""Verify the pinned sources used by the Siegel–Walfisz and Mertens proof bridges."""

from hashlib import sha256
import json
from pathlib import Path
import subprocess


def main() -> None:
    root = Path(__file__).resolve().parents[1]
    record = json.loads((root / "verification/analytic_sources.json").read_text())
    packages = root / ".lake/packages"
    for item in record["dependencies"]:
        package = packages / item["name"]
        revision = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=package, text=True
        ).strip()
        if revision != item["revision"]:
            raise SystemExit(f"Unexpected revision for {item['name']}: {revision}")
    for item in record["modules"]:
        source = packages / item["package"] / item["path"]
        if sha256(source.read_bytes()).hexdigest() != item["sha256"]:
            raise SystemExit(f"Modified analytic source: {item['module']}")
    print(
        f"Verified {len(record['modules'])} analytic source files "
        f"at {len(record['dependencies'])} pinned repository revisions."
    )


if __name__ == "__main__":
    main()
