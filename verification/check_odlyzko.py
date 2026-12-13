#!/usr/bin/env python3
"""Verify the complete pinned Poitou--Odlyzko source slice and its provenance."""

from hashlib import sha256
import json
from pathlib import Path


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    directory = root / "verification/odlyzko"
    record = json.loads((directory / "provenance.json").read_text())
    expected_files = set(record["adapted_sources"])
    actual_files = {
        str(path.relative_to(root))
        for path in (root / "TaylorGalois/Odlyzko").rglob("*.lean")
    }
    if actual_files != expected_files:
        raise SystemExit(
            f"Odlyzko source coverage mismatch: "
            f"unrecorded={sorted(actual_files - expected_files)}, "
            f"missing={sorted(expected_files - actual_files)}"
        )
    for filename, expected in {
        **record["adapted_sources"], **record["attribution_files"]
    }.items():
        if sha256((root / filename).read_bytes()).hexdigest() != expected:
            raise SystemExit(f"Odlyzko source hash mismatch: {filename}")
    if set(record["source_mapping"]) != expected_files:
        raise SystemExit("Incomplete Odlyzko source-to-port mapping")
    for adapted, upstream in record["source_mapping"].items():
        # Reverse precisely the recorded import relocation and compatibility fix.
        original = (root / adapted).read_text().replace(
            "TaylorGalois.Odlyzko.", "FLT.Slop.Odlyzko."
        )
        if adapted.endswith("/Theta/TracePairing.lean"):
            original = original.replace(
                "(RingHom.equivRatAlgHom K ℂ)", "RingHom.equivRatAlgHom"
            )
        if sha256(original.encode()).hexdigest() != record["upstream_sources"][upstream]:
            raise SystemExit(f"Odlyzko upstream reconstruction mismatch: {adapted}")
    for filename in ("LICENSE", "SOURCE.md", "port.patch"):
        if not (directory / filename).is_file():
            raise SystemExit(f"Missing Odlyzko attribution: {filename}")
    print(
        f"Verified all {len(actual_files)} adapted Poitou--Odlyzko source files, "
        "their reconstructed upstream hashes, patch and license."
    )


if __name__ == "__main__":
    main()
