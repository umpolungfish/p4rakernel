#!/usr/bin/env python3
"""inspect_phase2.py — read-only context dump for Phase-2 axiom-closure cleanup."""
import pathlib, re

root = pathlib.Path(".").resolve()
imsc = root / "Imscribing"

print("=== 1. .audit_report.txt ===")
rep = root / ".audit_report.txt"
print(rep.read_text(encoding="utf-8") if rep.exists() else "[missing]")

print("=== 2. Imscribing/Millennium/BSD.lean ===")
bsd = imsc / "Millennium/BSD.lean"
if bsd.exists():
    print(bsd.read_text(encoding="utf-8"))

print("=== 3. BSDResolutionClosure & NeronTateHeightData defs ===")
rx_def = re.compile(r"(?:structure|def|inductive)\s+(?:BSDResolutionClosure|NeronTateHeightData|BSDRankCertificate|BSDRankConjecture)\b")
for f in sorted(imsc.rglob("*.lean")):
    lines = f.read_text(encoding="utf-8").splitlines()
    for i, line in enumerate(lines):
        if rx_def.search(line):
            lo, hi = max(0, i - 1), min(len(lines), i + 35)
            print(f"--- {f.relative_to(root)}:{lo+1}..{hi} ---")
            for j in range(lo, hi):
                print(f"{j+1:5d}: {lines[j]}")

print("=== 4. Imports of BSD / IGMorphism / IGFunctor / TierCrossing ===")
rx_imp = re.compile(r"^\s*import\s+Imscribing\.(?:Millennium\.BSD|IGMorphism|IGFunctor|Primitives\.TierCrossing)\b")
for f in sorted(imsc.rglob("*.lean")):
    for i, line in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
        if rx_imp.search(line):
            print(f"  {f.relative_to(root)}:{i}: {line}")