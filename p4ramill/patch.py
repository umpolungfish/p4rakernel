#!/usr/bin/env python3
from __future__ import annotations

from pathlib import Path

ROOT = Path.cwd()
MATHLIB = ROOT / ".lake" / "packages" / "mathlib" / "Mathlib"

LOCAL_SLICES = [
    ("Imscribing/Millennium/TrilatticeBSD11a1Global.lean", 190, 260),
    ("Imscribing/Millennium/BSD_W11a1_Modularity.lean", 235, 295),
    ("Imscribing/Millennium/TrilatticeBSD11a1Analytic.lean", 300, 345),
]

MATHLIB_SLICES = [
    ("NumberTheory/NumberField/ClassNumber.lean", 120, 230),
    ("NumberTheory/NumberField/Units/Basic.lean", 1, 210),
    ("NumberTheory/NumberField/Units/DirichletTheorem.lean", 450, 560),
    ("NumberTheory/NumberField/Ideal/KummerDedekind.lean", 1, 260),
    ("NumberTheory/NumberField/Discriminant/Basic.lean", 130, 260),
]


def show(base: Path, rel: str, lo: int, hi: int) -> None:
    p = base / rel
    if not p.exists():
        print(f"=== {rel} (MISSING) ===")
        return
    lines = p.read_text(encoding="utf-8", errors="replace").splitlines()
    hi_c = min(hi, len(lines))
    print(f"\n=== {rel}:{lo}-{hi_c} (total {len(lines)}) ===")
    for i in range(lo, hi_c + 1):
        print(f"{i:4d}: {lines[i - 1]}")


def main() -> int:
    for rel, lo, hi in LOCAL_SLICES:
        show(ROOT, rel, lo, hi)
    for rel, lo, hi in MATHLIB_SLICES:
        show(MATHLIB, rel, lo, hi)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())