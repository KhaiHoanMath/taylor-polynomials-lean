#!/usr/bin/env python3
"""Verify the attributed Nagura port and reconstruct the exact upstream source."""

from hashlib import sha1, sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def git_blob_hash(data: bytes) -> str:
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    directory = root / "verification/nagura"
    record = json.loads((directory / "provenance.json").read_text())
    expected = {"TaylorGalois/FactorialNagura.lean"}
    if set(record["adapted_sources"]) != expected or set(record["source_mapping"]) != expected:
        raise SystemExit("Nagura source coverage mismatch")
    originals = set(record["source_mapping"].values())
    if originals != set(record["upstream_sources"]) or originals != set(record["upstream_git_blobs"]):
        raise SystemExit("Incomplete upstream source record")
    for filename, digest in {**record["adapted_sources"], **record["attribution_files"]}.items():
        if sha256((root / filename).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Nagura source hash mismatch: {filename}")
    for name in ["LICENSE", "NOTICE"]:
        if git_blob_hash((directory / name).read_bytes()) != record[name.lower() + "_git_blob"]:
            raise SystemExit(f"Nagura upstream {name} mismatch")
    with TemporaryDirectory(prefix="nagura-provenance-") as scratch:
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
    print("Verified the adapted Nagura source, exact reconstructed upstream bytes and "
          "Git blob, compatibility patch, Apache-2.0 license, and upstream notice.")


if __name__ == "__main__":
    main()
