#!/usr/bin/env python3
"""Check the seven attributed weighted-sieve ports and exact upstream bytes."""
from hashlib import sha1, sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def git_blob_hash(data: bytes) -> str:
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    directory = root / "verification/atlas_bt"
    record = json.loads((directory / "provenance.json").read_text())
    if record.get("repository") != "facebookresearch/atlas-lean" or \
            record.get("revision") != "2e04be24f8f987230120bb39cf7448a51cb2217a":
        raise SystemExit("Atlas BT pinned upstream revision mismatch")
    mapping = record["mapping"]
    expected = {str(p.relative_to(root)) for p in
                (root / "TaylorGalois/SharpBrunTitchmarsh").glob("*.lean")
                if p.name != "Interval.lean"}
    if set(mapping) != expected or set(record["adapted_sources"]) != expected:
        raise SystemExit("Atlas BT source coverage mismatch")
    if set(mapping.values()) != set(record["upstream_sources"]) or \
            set(mapping.values()) != set(record["upstream_git_blobs"]):
        raise SystemExit("Atlas BT upstream-source coverage mismatch")
    for name, digest in {**record["adapted_sources"], **record["attribution_files"]}.items():
        if sha256((root / name).read_bytes()).hexdigest() != digest:
            raise SystemExit(f"Atlas BT source hash mismatch: {name}")
    patch = directory / "port.patch"
    if sha256(patch.read_bytes()).hexdigest() != record["patch_sha256"]:
        raise SystemExit("Atlas BT compatibility patch hash mismatch")
    if git_blob_hash((directory / "LICENSE").read_bytes()) != record["license_git_blob"]:
        raise SystemExit("Atlas BT upstream license mismatch")
    if git_blob_hash((directory / "NOTICE").read_bytes()) != record["notice_git_blob"]:
        raise SystemExit("Atlas BT upstream NOTICE mismatch")
    with TemporaryDirectory(prefix="atlas-bt-provenance-") as scratch:
        target = Path(scratch)
        for adapted in mapping:
            (target / Path(adapted).name).write_bytes((root / adapted).read_bytes())
        subprocess.run(["git", "apply", "--reverse", "--whitespace=nowarn", str(patch)],
                       cwd=target, check=True)
        for adapted, upstream in mapping.items():
            data = (target / Path(adapted).name).read_bytes()
            if sha256(data).hexdigest() != record["upstream_sources"][upstream]:
                raise SystemExit(f"Atlas BT upstream reconstruction mismatch: {upstream}")
            if git_blob_hash(data) != record["upstream_git_blobs"][upstream]:
                raise SystemExit(f"Atlas BT upstream Git blob mismatch: {upstream}")
    print("Verified seven Atlas weighted-sieve ports, exact reconstructed upstream bytes "
          "and Git blobs, compatibility patch, and original license and NOTICE.")


if __name__ == "__main__":
    main()
