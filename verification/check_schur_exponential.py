#!/usr/bin/env python3
"""Check the Schur port and reconstruct its exact pinned upstream source."""
from hashlib import sha1, sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def git_blob_hash(data: bytes) -> str:
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def concatenate(root: Path, filenames: list[str]) -> bytes:
    return b"".join(("/- BEGIN " + name + " -/\n").encode() +
                    (root / name).read_bytes() +
                    ("/- END " + name + " -/\n").encode()
                    for name in filenames)


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    directory = root / "verification/schur_exponential"
    record = json.loads((directory / "provenance.json").read_text())
    files = record["module_order"]
    expected = set(record["adapted_sources"])
    actual = {str(p.relative_to(root)) for p in
              (root / "TaylorGalois/SchurExponential").glob("*.lean")}
    if actual != expected or set(files) != expected or len(files) != len(expected):
        raise SystemExit("Schur exponential source coverage mismatch")
    for filename, digest in {**record["adapted_sources"], **record["attribution_files"]}.items():
        if sha256((root / filename).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Schur exponential source hash mismatch: {filename}")
    if git_blob_hash((directory / "LICENSE").read_bytes()) != record["license_git_blob"]:
        raise SystemExit("Schur exponential upstream license mismatch")
    with TemporaryDirectory(prefix="schur-exponential-provenance-") as scratch:
        target = Path(scratch)
        source = target / "Schur.lean"
        source.write_bytes(concatenate(root, files))
        subprocess.run(["git", "apply", "--reverse", "--whitespace=nowarn",
                        str(directory / "port.patch")], cwd=target, check=True)
        data = source.read_bytes()
        if sha256(data).hexdigest() != record["upstream_sha256"]:
            raise SystemExit("Schur exponential upstream reconstruction mismatch")
        if git_blob_hash(data) != record["upstream_git_blob"]:
            raise SystemExit("Schur exponential upstream Git blob mismatch")
    print(f"Verified {len(files)} adapted Schur exponential modules, exact reconstructed "
          "upstream source and Git blob, compatibility patch, and Apache-2.0 license.")


if __name__ == "__main__":
    main()
