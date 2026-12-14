#!/usr/bin/env python3
"""Verify the focused Hensel port and reconstruct all pinned upstream files."""
from hashlib import sha1, sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def git_blob_hash(data: bytes) -> str:
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    directory = root / "verification/shift_hensel"
    record = json.loads((directory / "provenance.json").read_text())
    adapted = "TaylorGalois/FactorialShiftDiscriminantHensel.lean"
    if set(record["adapted_sources"]) != {adapted}:
        raise SystemExit("Hensel adapted-source coverage mismatch")
    order = record["upstream_order"]
    if len(order) != 3 or len(set(order)) != 3 or set(order) != set(record["upstream_sources"]) \
            or set(order) != set(record["upstream_git_blobs"]):
        raise SystemExit("Hensel upstream-source coverage mismatch")
    for name, digest in {**record["adapted_sources"], **record["attribution_files"]}.items():
        if sha256((root / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Hensel source hash mismatch: {name}")
    if sha256((directory / "port.patch").read_bytes()).hexdigest() != record["patch_sha256"]:
        raise SystemExit("Hensel compatibility patch hash mismatch")
    if git_blob_hash((directory / "LICENSE").read_bytes()) != record["license_git_blob"]:
        raise SystemExit("Hensel upstream license mismatch")
    with TemporaryDirectory(prefix="hensel-provenance-") as scratch:
        target = Path(scratch)
        source = target / "Hensel.lean"
        source.write_bytes((root / adapted).read_bytes())
        subprocess.run(["git", "apply", "--reverse", "--whitespace=nowarn",
                        str(directory / "port.patch")], cwd=target, check=True)
        remaining = source.read_bytes()
        if sha256(remaining).hexdigest() != record["combined_upstream_sha256"]:
            raise SystemExit("Hensel upstream concatenation mismatch")
        for name in order:
            begin = ("/- BEGIN " + name + " -/\n").encode()
            end = ("/- END " + name + " -/\n").encode()
            if not remaining.startswith(begin):
                raise SystemExit(f"Hensel missing source boundary: {name}")
            original, found, remaining = remaining[len(begin):].partition(end)
            if not found or sha256(original).hexdigest() != record["upstream_sources"][name]:
                raise SystemExit(f"Hensel upstream reconstruction mismatch: {name}")
            if git_blob_hash(original) != record["upstream_git_blobs"][name]:
                raise SystemExit(f"Hensel upstream Git blob mismatch: {name}")
        if remaining:
            raise SystemExit("Hensel unexpected bytes after final upstream source")
    print("Verified one adapted Hensel module, three exact reconstructed upstream sources "
          "and Git blobs, compatibility patch, and Apache-2.0 license.")


if __name__ == "__main__":
    main()
