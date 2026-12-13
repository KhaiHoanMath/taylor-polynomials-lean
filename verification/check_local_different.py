#!/usr/bin/env python3
"""Check the recorded adapted local-different sources and attribution files."""

from hashlib import sha256
import json
from pathlib import Path


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    directory = root / "verification/local_different"
    count = 0
    for manifest in sorted(directory.glob("provenance*.json")):
        record = json.loads(manifest.read_text())
        for filename, expected in record["adapted_sources"].items():
            path = root / filename
            actual = sha256(path.read_bytes()).hexdigest()
            if actual != expected:
                raise SystemExit(f"Local-different source hash mismatch: {filename}")
            count += 1
    if not count:
        raise SystemExit("No recorded local-different sources found")
    for filename in ("LICENSE", "NOTICE", "ATTRIBUTION.md", "SOURCE.md", "port.patch"):
        if not (directory / filename).is_file():
            raise SystemExit(f"Missing local-different attribution: {filename}")
    print(f"Verified {count} adapted local-different source files and their attribution records.")


if __name__ == "__main__":
    main()
