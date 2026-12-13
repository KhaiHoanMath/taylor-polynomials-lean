#!/usr/bin/env python3
"""Verify the attributed Sylvester-Schur port and reconstruct all upstream Git blobs."""

from hashlib import sha1, sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def git_blob_hash(data: bytes) -> str:
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    directory = root / "verification/sylvester_schur"
    record = json.loads((directory / "provenance.json").read_text())
    expected = set(record["adapted_sources"])
    actual = {str(p.relative_to(root)) for p in
              (root / "TaylorGalois/SylvesterSchur").glob("*.lean")}
    if actual != expected or set(record["source_mapping"]) != expected:
        raise SystemExit("Sylvester-Schur source coverage mismatch")
    originals = set(record["source_mapping"].values())
    if originals != set(record["upstream_sources"]) or originals != set(record["upstream_git_blobs"]):
        raise SystemExit("Incomplete upstream source record")
    for filename, digest in {**record["adapted_sources"], **record["attribution_files"]}.items():
        if sha256((root / filename).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Sylvester-Schur source hash mismatch: {filename}")
    if git_blob_hash((directory / "LICENSE").read_bytes()) != record["license_git_blob"]:
        raise SystemExit("Sylvester-Schur upstream license mismatch")
    with TemporaryDirectory(prefix="sylvester-provenance-") as scratch:
        target = Path(scratch)
        for filename in expected:
            path = target / filename
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes((root / filename).read_bytes())
        subprocess.run(["git", "apply", "--reverse", "--whitespace=nowarn",
                        str(directory / "port.patch")], cwd=target, check=True)
        for adapted, upstream in record["source_mapping"].items():
            data = (target / adapted).read_bytes()
            if sha256(data).hexdigest() != record["upstream_sources"][upstream]:
                raise SystemExit(f"Upstream reconstruction mismatch: {adapted}")
            if git_blob_hash(data) != record["upstream_git_blobs"][upstream]:
                raise SystemExit(f"Upstream Git blob mismatch: {upstream}")
    print(f"Verified {len(expected)} adapted Sylvester-Schur sources, exact reconstructed "
          "upstream bytes and Git blobs, compatibility patch, and Apache-2.0 license.")


if __name__ == "__main__":
    main()
