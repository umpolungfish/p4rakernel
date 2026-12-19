cat << 'EOF' > patch_bsd_universal_components.py
#!/usr/bin/env python3
"""Inspect UniversalBSDCurveData component types and emit/verify BSD_Universal_Components.lean."""

from __future__ import annotations
import argparse, re, shutil, subprocess, sys
from dataclasses import dataclass
from pathlib import Path
from typing import List, Optional, Tuple

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

TARGET_TYPES = {
    "GlobalMinimalModel", "exists_globalMinimalModel", "MordellWeilGroup",
    "RationalPoints", "ellipticTorsionSubgroup", "ellipticTorsionSubgroup_finite",
    "unconditionalNTPairing", "NeronTateHeightData", "NaiveHeightQuadEstimate",
    "unconditionalNeronTateHeightData", "unconditionalNeronTateHeightData_of_fg",
    "PrimePowerSelmerTower", "KummerSelmerShaAtLevel", "E_mod_pn",
    "FreeMordellWeilLevel", "SelmerCorankBalance", "RealPeriodData",
    "ShaObstructionData", "LocalTamagawaData", "HasseWeilDirichletData",
    "LFunction", "EllipticCurveBSDInvariants", "BSDArithmeticFactors",
}

INSPECT_FILES = [
    "BSD.lean", "BSD_Global_Bridge.lean", "TrilatticeBSD.lean",
    "TrilatticeBSDArithmetic.lean", "TrilatticeBSDArithmeticGeometry.lean",
    "TrilatticeBSDLeadingTerm.lean", "TrilatticeBSDCoreProofs.lean",
    "TrilatticeBSDUnconditional.lean",
]

DECL_START_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|scoped\s+|local\s+)*"
    r"(def|abbrev|theorem|lemma|axiom|opaque|instance|structure|inductive|class)\s+([A-Za-z0-9_.']+)?",
)

@dataclass
class DeclEntry:
    file: Path
    line: int
    kind: str
    name: str
    namespace: Optional[str]
    block: str

def locate_millennium_dir(start: Path) -> Tuple[Path, Path]:
    for root, mdir in [
        (start, start / "Imscribing" / "Millennium"),
        (start / "p4ramill", start / "p4ramill" / "Imscribing" / "Millennium"),
    ]:
        if mdir.is_dir():
            return root, mdir
    raise FileNotFoundError(f"Could not find Imscribing/Millennium under {start}")

def strip_lean_comments(text: str) -> str:
    out, depth, i, n = [], 0, 0, len(text)
    while i < n:
        if depth == 0 and text.startswith("--", i):
            nl = text.find("\n", i)
            if nl == -1:
                break
            out.append("\n")
            i = nl + 1
        elif text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth > 0 and text.startswith("-/", i):
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(text[i])
            elif text[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)

def extract_decls(file_path: Path) -> List[DeclEntry]:
    raw_lines = file_path.read_text(encoding="utf-8").splitlines()
    clean_lines = strip_lean_comments("\n".join(raw_lines)).splitlines()
    entries: List[DeclEntry] = []
    ns_stack: List[str] = []
    top_cmd_re = re.compile(
        r"^(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|scoped\s+|local\s+)*"
        r"(?:def|abbrev|theorem|lemma|axiom|opaque|instance|structure|inductive|class|"
        r"namespace|section|end|open|variable|universe|set_option|attribute|#)"
    )
    n, i = len(clean_lines), 0
    while i < n:
        line = clean_lines[i]
        m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.']+)", line)
        if m_ns:
            ns_stack.append(m_ns.group(1))
            i += 1
            continue
        m_end = re.match(r"^\s*end\s+([A-Za-z0-9_.']+)", line)
        if m_end and ns_stack:
            end_tok = m_end.group(1)
            if ns_stack[-1] == end_tok or ns_stack[-1].endswith("." + end_tok):
                ns_stack.pop()
                i += 1
                continue
        start_line, probe = i, line.strip()
        if probe.startswith("@[") and not DECL_START_RE.match(probe) and i + 1 < n:
            probe = clean_lines[i + 1].strip()
            if DECL_START_RE.match(probe):
                i += 1
        m_decl = DECL_START_RE.match(probe)
        if m_decl and not line.startswith(" "):
            kind = m_decl.group(1)
            name = m_decl.group(2) or "<anonymous>"
            if kind == "instance" and name == ":":
                name = "<anonymous_instance>"
            j = i + 1
            while j < n:
                nxt = clean_lines[j]
                if nxt and not nxt[0].isspace() and top_cmd_re.match(nxt.strip()):
                    break
                j += 1
            entries.append(DeclEntry(
                file=file_path, line=start_line + 1, kind=kind, name=name,
                namespace=".".join(ns_stack) if ns_stack else None,
                block="\n".join(raw_lines[start_line:j]).rstrip(),
            ))
            i = j
            continue
        i += 1
    return entries

def inspect_components(mdir: Path) -> None:
    print("=== TARGET COMPONENT TYPE DEFINITIONS ===")
    for f in sorted(mdir.rglob("*.lean")):
        for d in extract_decls(f):
            if d.name in TARGET_TYPES or d.name.split(".")[-1] in TARGET_TYPES:
                print(f"\n[{f.name}:{d.line}] (ns={d.namespace})\n{d.block}")
    for fname in INSPECT_FILES:
        fpath = mdir / fname
        if not fpath.exists():
            continue
        decls = extract_decls(fpath)
        print(f"\n=== SIGNATURE INDEX: {fname} ({len(decls)} declarations) ===")
        for d in decls:
            if (fname == "TrilatticeBSDCoreProofs.lean" and d.line < 2750) or "W11a1" in d.name:
                continue
            sig = " ".join(strip_lean_comments(d.block).split(":=", 1)[0].split())
            print(f"  L{d.line}: {sig[:217] + '...' if len(sig) > 220 else sig}")

LEAN_COMPONENTS_FILE = """import Imscribing.Millennium.BSD
import Imscribing.Millennium.BSD_Resolution
import Imscribing.Millennium.BSD_Unconditional
import Imscribing.Millennium.TrilatticeBSD
import Imscribing.Millennium.TrilatticeBSDCoreProofs
import Imscribing.Millennium.TrilatticeBSDResolution
import Imscribing.Millennium.TrilatticeBSDUnconditional

namespace Imscribing.Millennium.BSDResolution

open Millennium.BSD
open Imscribing.Millennium.TrilatticeBSD
open Imscribing.Millennium.TrilatticeBSD.Resolution

/-- 1. Mordell-Weil finite generation and positive-definite Néron-Tate pairing on a free basis. -/
structure MordellWeilBasisWitness (W : WeierstrassCurve ℚ) [W.IsElliptic] where
  rank : ℕ
  freeBasis : Fin rank → RationalPoints W
  basis_generates_quotient :
    ∀ P : RationalPoints W,
      ∃ c : Fin rank → ℤ,
        P - ∑ i : Fin rank, c i • freeBasis i ∈ ellipticTorsionSubgroup W
  gram_posDef :
    (Matrix.of fun i j =>
      unconditionalNTPairing W (freeBasis i) (freeBasis j)).PosDef

/-- 2. Prime-power Selmer tower matching the Mordell-Weil rank. -/
structure SelmerTowerWitness (W : WeierstrassCurve ℚ) [W.IsElliptic] (r : ℕ) where
  p : ℕ
  tower : PrimePowerSelmerTower W p r

/-- 3. Archimedean period, Tate-Shafarevich, and finite-prime Tamagawa data. -/
structure ArithmeticLocalWitness (W : WeierstrassCurve ℚ) [W.IsElliptic] where
  periodData : RealPeriodData W
  shaData : ShaObstructionData W
  tamagawaData : ∀ q : ℕ, [Fact q.Prime] → LocalTamagawaData W q

/-- 4. Analytic continuation, leading-term normal form of `LFunction W`, and BSD volume identity. -/
structure LFunctionLeadingWitness
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (mw : MordellWeilBasisWitness W)
    (sel : SelmerTowerWitness W mw.rank)
    (loc : ArithmeticLocalWitness W) where
  leadingCoeff : ℂ
  normalForm :
    EllipticLeadingTermNormalForm W
      (Classical.choice (exists_globalMinimalModel W))
      (LFunction W) mw.rank leadingCoeff
  hLeading :
    leadingCoeff =
      Complex.ofReal
        ({ minimal := Classical.choice (exists_globalMinimalModel W)
           heightData :=
             unconditionalNeronTateHeightData W mw.freeBasis
               mw.basis_generates_quotient mw.gram_posDef
           periodData := loc.periodData
           shaData := loc.shaData
           tamagawaData := loc.tamagawaData
           torsionFinite := ellipticTorsionSubgroup_finite W
           selmerData := sel.tower.toSelmerCorankBalance
           sha_corank_zero := rfl } :
          EllipticCurveBSDInvariants W mw.rank).toBSDArithmeticFactors.arithmeticVolume

/-- Assemble `UniversalBSDCurveData W` from the four modular witnesses. -/
noncomputable def UniversalBSDCurveData.ofModularWitnesses
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (mw : MordellWeilBasisWitness W)
    (sel : SelmerTowerWitness W mw.rank)
    (loc : ArithmeticLocalWitness W)
    (lf : LFunctionLeadingWitness W mw sel loc) :
    UniversalBSDCurveData W where
  p := sel.p
  r := mw.rank
  tower := sel.tower
  freeBasis := mw.freeBasis
  basis_generates_quotient := mw.basis_generates_quotient
  gram_posDef := mw.gram_posDef
  periodData := loc.periodData
  shaData := loc.shaData
  tamagawaData := loc.tamagawaData
  leadingCoeff := lf.leadingCoeff
  normalForm := lf.normalForm
  hLeading := lf.hLeading

/-- Modular closure of `BSDRankConjecture` and `BSDFullConjecture` from component witnesses. -/
theorem bsd_full_of_modular_witnesses
    (hMW : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic], Nonempty (MordellWeilBasisWitness W))
    (hSel : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] (mw : MordellWeilBasisWitness W),
      Nonempty (SelmerTowerWitness W mw.rank))
    (hLoc : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic], Nonempty (ArithmeticLocalWitness W))
    (hLF : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic]
      (mw : MordellWeilBasisWitness W)
      (sel : SelmerTowerWitness W mw.rank)
      (loc : ArithmeticLocalWitness W),
      Nonempty (LFunctionLeadingWitness W mw sel loc)) :
    BSDFullConjecture := by
  refine bsd_unconditional_full_of_data ?_
  intro W inst
  rcases hMW W with ⟨mw⟩
  rcases hSel W mw with ⟨sel⟩
  rcases hLoc W with ⟨loc⟩
  rcases hLF W mw sel loc with ⟨lf⟩
  exact ⟨UniversalBSDCurveData.ofModularWitnesses mw sel loc lf⟩

end Imscribing.Millennium.BSDResolution

#print axioms Imscribing.Millennium.BSDResolution.UniversalBSDCurveData.ofModularWitnesses
#print axioms Imscribing.Millennium.BSDResolution.bsd_full_of_modular_witnesses
"""

def write_and_verify(p4ramill_root: Path, mdir: Path, verify: bool) -> int:
    out = mdir / "BSD_Universal_Components.lean"
    changed = not (out.exists() and out.read_text(encoding="utf-8") == LEAN_COMPONENTS_FILE)
    if changed:
        if out.exists():
            shutil.copy2(out, out.with_suffix(out.suffix + ".bak"))
        out.write_text(LEAN_COMPONENTS_FILE, encoding="utf-8")
    print(f"Wrote {out} (changed={changed}).")
    if not verify:
        return 0
    proc = subprocess.run(
        ["lake", "env", "lean", str(out.relative_to(p4ramill_root))],
        cwd=p4ramill_root, text=True, capture_output=True,
    )
    sys.stdout.write(proc.stdout)
    sys.stderr.write(proc.stderr)
    if proc.returncode != 0:
        return proc.returncode
    combined = proc.stdout + "\n" + proc.stderr
    for decl, ax_str in re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", combined):
        bad = {a.strip() for a in ax_str.split(",") if a.strip()} - ALLOWED_AXIOMS
        if bad:
            sys.stderr.write(f"ERROR: {decl} depends on disallowed axioms: {sorted(bad)}\n")
            return 2
    return 0

def main() -> int:
    parser = argparse.ArgumentParser(description="Inspect BSD component definitions and emit BSD_Universal_Components.lean.")
    parser.add_argument("--root", type=Path, default=Path("."))
    parser.add_argument("--inspect-components", action="store_true")
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    p4ramill_root, mdir = locate_millennium_dir(args.root.resolve())
    if args.inspect_components:
        inspect_components(mdir)
    return write_and_verify(p4ramill_root, mdir, verify=args.verify)

if __name__ == "__main__":
    raise SystemExit(main())
# === END OF SCRIPT ===
EOF
python3 patch_bsd_universal_components.py --inspect-components --verify