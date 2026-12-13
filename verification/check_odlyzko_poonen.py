#!/usr/bin/env python3
"""Verify the pinned Mahler source slice, exact patch, license, and upstream hashes."""

from argparse import ArgumentParser
from hashlib import sha1, sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def git_blob_hash(data: bytes) -> str:
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--upstream-checkout", type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent.parent
    directory = root / "verification/odlyzko_poonen"
    record = json.loads((directory / "provenance.json").read_text())
    expected = set(record["adapted_sources"])
    actual = {str(p.relative_to(root)) for p in
              (root / "TaylorGalois/OdlyzkoPoonen").rglob("*.lean")}
    if actual != expected:
        raise SystemExit(f"Mahler source coverage mismatch: unrecorded={sorted(actual-expected)}, "
                         f"missing={sorted(expected-actual)}")
    if set(record["source_mapping"]) != expected:
        raise SystemExit("Incomplete Mahler source mapping")
    originals = set(record["source_mapping"].values())
    if originals != set(record["upstream_sources"]) or originals != set(record["upstream_git_blobs"]):
        raise SystemExit("Incomplete original-source hash record")
    for filename, digest in {**record["adapted_sources"], **record["attribution_files"]}.items():
        if sha256((root / filename).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Mahler source hash mismatch: {filename}")
    if args.upstream_checkout:
        head = subprocess.check_output(["git", "rev-parse", "HEAD"],
                                       cwd=args.upstream_checkout, text=True).strip()
        if head != record["commit"]:
            raise SystemExit(f"Wrong upstream commit: {head}")
    with TemporaryDirectory(prefix="mahler-provenance-") as scratch:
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
                raise SystemExit(f"Mahler upstream reconstruction mismatch: {adapted}")
            if git_blob_hash(data) != record["upstream_git_blobs"][upstream]:
                raise SystemExit(f"Mahler upstream Git blob mismatch: {upstream}")
            if args.upstream_checkout:
                original = subprocess.check_output(
                    ["git", "show", f'{record["commit"]}:{upstream}'], cwd=args.upstream_checkout)
                if data != original:
                    raise SystemExit(f"Pinned checkout differs: {upstream}")
    print(f"Verified {len(expected)} adapted Mahler source files, exact reconstructed "
          "upstream bytes and Git blobs, compatibility patch, and license.")


if __name__ == "__main__":
    main()
