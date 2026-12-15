#!/usr/bin/env python3
"""Check the exact attributed finite Dusart sources and reversible adaptation."""

from hashlib import sha1, sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def blob_hash(data: bytes) -> str:
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main() -> None:
    directory = Path(__file__).resolve().parent
    root = directory.parent.parent
    record = json.loads((directory / "provenance.json").read_text())
    expected = {"TaylorGalois/DusartFinite/PrimeGaps.lean",
                "TaylorGalois/DusartFinite/Pocklington.lean"}
    expected.update(f"TaylorGalois/DusartFinite/Ladder{i:02d}.lean" for i in range(1, 17))
    actual = {str(p.relative_to(root)) for p in (root / "TaylorGalois/DusartFinite").glob("*.lean")}
    if actual != expected or set(record["adapted_sources"]) != expected or set(record["source_mapping"]) != expected:
        raise SystemExit("Finite Dusart source coverage mismatch")
    original = set(record["source_mapping"].values())
    if original != set(record["upstream_sources"]) or original != set(record["upstream_git_blobs"]):
        raise SystemExit("Incomplete finite Dusart upstream record")
    for filename, digest in {**record["adapted_sources"], **record["attribution_files"]}.items():
        if sha256((root / filename).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Finite Dusart source hash mismatch: {filename}")
    if blob_hash((directory / "LICENSE").read_bytes()) != record["license_git_blob"]:
        raise SystemExit("Finite Dusart upstream license mismatch")
    with TemporaryDirectory(prefix="dusart-finite-provenance-") as scratch:
        target = Path(scratch)
        for filename in expected:
            path = target / filename
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes((root / filename).read_bytes())
        subprocess.run(["git", "apply", "--reverse", "--unidiff-zero", "--whitespace=nowarn",
                        str(directory / "port.patch")], cwd=target, check=True)
        for adapted, upstream in record["source_mapping"].items():
            data = (target / adapted).read_bytes()
            if sha256(data).hexdigest() != record["upstream_sources"][upstream]:
                raise SystemExit(f"Finite Dusart reconstruction mismatch: {adapted}")
            if blob_hash(data) != record["upstream_git_blobs"][upstream]:
                raise SystemExit(f"Finite Dusart Git blob mismatch: {upstream}")
    print("Verified all 18 finite Dusart source files, exact upstream bytes and Git blobs, "
          "reversible adaptation, and Apache-2.0 license.")


if __name__ == "__main__":
    main()
