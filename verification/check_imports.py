#!/usr/bin/env python3
"""Ensure every project source is included in the aggregate Lean build/audit."""

from collections import Counter
from pathlib import Path
import re


def main() -> None:
    root = Path(__file__).resolve().parents[1]
    sources = {
        ".".join(path.relative_to(root).with_suffix("").parts)
        for path in (root / "TaylorGalois").rglob("*.lean")
    }
    aggregate = (root / "TaylorGalois.lean").read_text(encoding="utf-8")
    imported = re.findall(r"^import\s+(TaylorGalois\.\S+)\s*$", aggregate, re.M)
    duplicates = sorted(name for name, count in Counter(imported).items() if count > 1)
    missing = sorted(sources - set(imported))
    stale = sorted(set(imported) - sources)
    errors = []
    if missing:
        errors.append("Sources excluded from the build/audit: " + ", ".join(missing))
    if stale:
        errors.append("Imports with no source: " + ", ".join(stale))
    if duplicates:
        errors.append("Duplicate imports: " + ", ".join(duplicates))
    if not sources:
        errors.append("No project source modules found")
    if errors:
        raise SystemExit("\n".join(errors))
    print(f"All {len(sources)} project source modules are included exactly once.")


if __name__ == "__main__":
    main()
