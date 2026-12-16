#!/usr/bin/env python3
from pathlib import Path
import subprocess
import sys

ROOT = Path.cwd()
PATCHER = ROOT / "patch_d12_decide.py"
src = PATCHER.read_text()

replacements = [
    (
        "  | zero => exact ⟨one_dvd a, one_dvd b⟩\n",
        "  | zero => unfold gcdSafe; exact ⟨one_dvd a, one_dvd b⟩\n",
    ),
    (
        "  set g  := gcdE8 g1 v.odd\n  split_ifs with h\n",
        "  set g  := gcdE8 g1 v.odd\n  dsimp only\n  split_ifs with h\n",
    ),
    (
        "@[irreducible] private def ofPairListAux :",
        "private def ofPairListAux :",
    ),
]

for old, new in replacements:
    assert old in src, f"Pattern not found:\n{old}"
    src = src.replace(old, new)

PATCHER.write_text(src)
print("Patched patch_d12_decide.py (v4) successfully.")
raise SystemExit(subprocess.run([sys.executable, str(PATCHER)], cwd=ROOT).returncode)