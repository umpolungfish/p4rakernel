#!/usr/bin/env python3
from __future__ import annotations

from pathlib import Path

ROOT = Path.cwd()

SLICES = [
    ("Imscribing/Millennium/TrilatticeBSD.lean", 870, 925),
    ("Imscribing/Millennium/TrilatticeBSDCoreProofs.lean", 915, 1015),
    ("Imscribing/Millennium/TrilatticeBSD11a1Global.lean", 1, 135),
    ("Imscribing/Millennium/TrilatticeBSD11a1Analytic.lean", 330, 410),
    ("Imscribing/Millennium/TrilatticeBSDCoreProofs.lean", 3580, 3760),
]


def main() -> int:
    for rel, lo, hi in SLICES:
        p = ROOT / rel
        if not p.exists():
            print(f"=== {rel} (MISSING) ===")
            continue
        lines = p.read_text(encoding="utf-8").splitlines()
        hi_c = min(hi, len(lines))
        print(f"\n=== {rel}:{lo}-{hi_c} ===")
        for i in range(lo, hi_c + 1):
            print(f"{i:4d}: {lines[i - 1]}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())