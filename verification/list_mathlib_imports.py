#!/usr/bin/env python3
"""List the pinned mathlib cache roots used by all project source modules."""

from pathlib import Path


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    modules: set[str] = set()
    for path in sorted((root / "TaylorGalois").rglob("*.lean")):
        for line in path.read_text().splitlines():
            words = line.split()
            if words[:1] == ["public"]:
                words = words[1:]
            if words[:1] == ["import"]:
                modules.update(word for word in words[1:] if word.startswith("Mathlib."))
    modules.update(
        line.strip()
        for line in (root / "verification/analytic_mathlib_imports.txt").read_text().splitlines()
        if line.strip()
    )
    print("\n".join(sorted(modules)))


if __name__ == "__main__":
    main()
