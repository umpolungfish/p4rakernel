#!/usr/bin/env python3
import re
from pathlib import Path

TYPES = {
    "GlobalMinimalModel", "exists_globalMinimalModel", "MordellWeilGroup",
    "RationalPoints", "ellipticTorsionSubgroup", "ellipticTorsionSubgroup_finite",
    "unconditionalNTPairing", "NeronTateHeightData", "NaiveHeightQuadEstimate",
    "unconditionalNeronTateHeightData", "unconditionalNeronTateHeightData_of_fg",
    "PrimePowerSelmerTower", "KummerSelmerShaAtLevel", "E_mod_pn",
    "FreeMordellWeilLevel", "SelmerCorankBalance", "RealPeriodData",
    "ShaObstructionData", "LocalTamagawaData", "HasseWeilDirichletData",
    "LFunction", "EllipticCurveBSDInvariants", "BSDArithmeticFactors",
}
FILES = [
    "BSD.lean", "BSD_Global_Bridge.lean", "TrilatticeBSD.lean",
    "TrilatticeBSDArithmetic.lean", "TrilatticeBSDArithmeticGeometry.lean",
    "TrilatticeBSDLeadingTerm.lean", "TrilatticeBSDCoreProofs.lean",
    "TrilatticeBSDUnconditional.lean",
]
DECL_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|scoped\s+|local\s+)*"
    r"(def|abbrev|theorem|lemma|axiom|opaque|instance|structure|inductive|class)\s+([A-Za-z0-9_.']+)?",
)
TOP_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|scoped\s+|local\s+)*"
    r"(?:def|abbrev|theorem|lemma|axiom|opaque|instance|structure|inductive|class|"
    r"namespace|section|end|open|variable|universe|set_option|attribute|#)"
)
mdir = Path("Imscribing/Millennium")
for f in sorted(mdir.rglob("*.lean")):
    lines = f.read_text(encoding="utf-8").splitlines()
    i, n = 0, len(lines)
    while i < n:
        s = lines[i].strip()
        m = DECL_RE.match(s)
        if m and not lines[i].startswith(" "):
            name = (m.group(2) or "").split(".")[-1]
            j = i + 1
            while j < n and not (lines[j] and not lines[j][0].isspace() and TOP_RE.match(lines[j].strip())):
                j += 1
            if name in TYPES:
                print(f"\n[{f.name}:{i+1}]\n" + "\n".join(lines[i:j]).rstrip())
            i = j
            continue
        i += 1
for fn in FILES:
    fp = mdir / fn
    if not fp.exists():
        continue
    print(f"\n=== {fn} ===")
    for idx, ln in enumerate(fp.read_text(encoding="utf-8").splitlines(), 1):
        if fn == "TrilatticeBSDCoreProofs.lean" and idx < 2750:
            continue
        m = DECL_RE.match(ln)
        if m and not ln.startswith(" ") and "W11a1" not in (m.group(2) or ""):
            print(f"  L{idx}: {ln.strip()}")
