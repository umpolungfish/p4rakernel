#!/usr/bin/env python3
"""
Audit existing general-curve component constructors across Imscribing/Millennium/
and extend Imscribing/Millennium/BSD_Unconditional.lean with the Lean 4
UniversalBSDCurveData -> BSDRankConjecture / BSDFullConjecture reduction bridge.
"""

from __future__ import annotations

import argparse
import re
import shutil
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple


ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
UNI_BEGIN = "-- === BEGIN UNIVERSAL DATA ASSEMBLY ==="
UNI_END = "-- === END UNIVERSAL DATA ASSEMBLY ==="

DECL_START_RE = re.compile(
    r"^(?:@\[[^\]]*\]\s*)*"
    r"(?:private\s+|protected\s+|noncomputable\s+|unsafe\s+|scoped\s+|local\s+)*"
    r"(def|abbrev|theorem|lemma|axiom|opaque|instance|structure|inductive|class)\s+"
    r"([A-Za-z0-9_.']+)?",
)

COMPONENT_PATTERNS: Dict[str, str] = {
    "PrimePowerSelmerTower": r"\bPrimePowerSelmerTower\b",
    "RealPeriodData": r"\bRealPeriodData\b",
    "ShaObstructionData": r"\bShaObstructionData\b",
    "LocalTamagawaData": r"\bLocalTamagawaData\b",
    "NeronTateHeightData": r"\bNeronTateHeightData\b",
    "EllipticLeadingTermNormalForm": r"\bEllipticLeadingTermNormalForm\b",
    "LFunction": r"\bLFunction\b",
    "UniversalBSDCurveData": r"\bUniversalBSDCurveData\b",
    "BSDResolutionClosure": r"\bBSDResolutionClosure\b",
}


@dataclass
class DeclEntry:
    file: Path
    line: int
    kind: str
    name: str
    namespace: Optional[str]
    block: str

    @property
    def qualified(self) -> str:
        if self.namespace and not self.name.startswith(self.namespace + "."):
            return f"{self.namespace}.{self.name}"
        return self.name


def locate_millennium_dir(start: Path) -> Tuple[Path, Path]:
    for root, mdir in [
        (start, start / "Imscribing" / "Millennium"),
        (start / "p4ramill", start / "p4ramill" / "Imscribing" / "Millennium"),
    ]:
        if mdir.is_dir():
            return root, mdir
    raise FileNotFoundError(
        f"Could not find Imscribing/Millennium under {start} or {start / 'p4ramill'}"
    )


def strip_lean_comments(text: str) -> str:
    out: List[str] = []
    depth = 0
    i = 0
    n = len(text)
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

    n = len(clean_lines)
    i = 0
    while i < n:
        line = clean_lines[i]
        stripped = line.strip()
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

        start_line = i
        probe = stripped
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
            block = "\n".join(raw_lines[start_line:j]).rstrip()
            entries.append(
                DeclEntry(
                    file=file_path,
                    line=start_line + 1,
                    kind=kind,
                    name=name,
                    namespace=".".join(ns_stack) if ns_stack else None,
                    block=block,
                )
            )
            i = j
            continue
        i += 1
    return entries


def split_top_level_colon(head: str) -> Tuple[str, str]:
    depth = 0
    for idx, ch in enumerate(head):
        if ch in "([{":
            depth += 1
        elif ch in ")]}" and depth > 0:
            depth -= 1
        elif ch == ":" and depth == 0:
            return head[:idx], head[idx + 1 :]
    return head, ""


def decl_signature_head(block: str) -> str:
    return strip_lean_comments(block).split(":=", 1)[0]


def scan_general_constructors(mdir: Path) -> Tuple[Dict[str, List[DeclEntry]], Optional[DeclEntry]]:
    hits: Dict[str, List[DeclEntry]] = {k: [] for k in COMPONENT_PATTERNS}
    universal_data_hit: Optional[DeclEntry] = None

    for f in sorted(mdir.rglob("*.lean")):
        if f.name == "BSD_Unconditional.lean":
            continue
        for d in extract_decls(f):
            if d.kind not in ("def", "abbrev", "theorem", "lemma", "instance"):
                continue
            head = decl_signature_head(d.block)
            binders, ret = split_top_level_colon(head)
            if "W11a1" in head:
                continue
            for comp, pat in COMPONENT_PATTERNS.items():
                if re.search(pat, ret):
                    hits[comp].append(d)
                    if (
                        comp == "UniversalBSDCurveData"
                        and re.search(r"\(\s*W\s*:\s*WeierstrassCurve\s+ℚ\s*\)", binders)
                        and universal_data_hit is None
                    ):
                        universal_data_hit = d
    return hits, universal_data_hit


def render_universal_assembly_block(universal_data_hit: Optional[DeclEntry]) -> str:
    lines: List[str] = [
        UNI_BEGIN,
        "namespace Imscribing.Millennium.BSDResolution",
        "",
        "open Millennium.BSD",
        "open Imscribing.Millennium.TrilatticeBSD",
        "open Imscribing.Millennium.TrilatticeBSD.Resolution",
        "",
        "/-- Exact minimal arithmetic-analytic bundle required to inhabit",
        "    `BSDResolutionClosure W` at `minimal = Classical.choice (exists_globalMinimalModel W)`",
        "    and `L = LFunction W` via `unconditionalBSDResolutionClosure_of_tower`. -/",
        "structure UniversalBSDCurveData (W : WeierstrassCurve ℚ) [W.IsElliptic] where",
        "  p : ℕ",
        "  r : ℕ",
        "  tower : PrimePowerSelmerTower W p r",
        "  freeBasis : Fin r → RationalPoints W",
        "  basis_generates_quotient :",
        "    ∀ P : RationalPoints W,",
        "      ∃ c : Fin r → ℤ,",
        "        P - ∑ i : Fin r, c i • freeBasis i ∈ ellipticTorsionSubgroup W",
        "  gram_posDef :",
        "    (Matrix.of fun i j =>",
        "      unconditionalNTPairing W (freeBasis i) (freeBasis j)).PosDef",
        "  periodData : RealPeriodData W",
        "  shaData : ShaObstructionData W",
        "  tamagawaData : ∀ q : ℕ, [Fact q.Prime] → LocalTamagawaData W q",
        "  leadingCoeff : ℂ",
        "  normalForm :",
        "    EllipticLeadingTermNormalForm W",
        "      (Classical.choice (exists_globalMinimalModel W))",
        "      (LFunction W) r leadingCoeff",
        "  hLeading :",
        "    leadingCoeff =",
        "      Complex.ofReal",
        "        ({ minimal := Classical.choice (exists_globalMinimalModel W)",
        "           heightData :=",
        "             unconditionalNeronTateHeightData W freeBasis",
        "               basis_generates_quotient gram_posDef",
        "           periodData := periodData",
        "           shaData := shaData",
        "           tamagawaData := tamagawaData",
        "           torsionFinite := ellipticTorsionSubgroup_finite W",
        "           selmerData := tower.toSelmerCorankBalance",
        "           sha_corank_zero := rfl } : EllipticCurveBSDInvariants W r).toBSDArithmeticFactors.arithmeticVolume",
        "",
        "noncomputable def UniversalBSDCurveData.toBSDResolutionClosure",
        "    {W : WeierstrassCurve ℚ} [W.IsElliptic]",
        "    (d : UniversalBSDCurveData W) :",
        "    BSDResolutionClosure W :=",
        "  unconditionalBSDResolutionClosure_of_tower W d.tower d.freeBasis",
        "    d.basis_generates_quotient d.gram_posDef d.periodData d.shaData d.tamagawaData",
        "    (ellipticTorsionSubgroup_finite W) (LFunction W) d.leadingCoeff",
        "    d.normalForm d.hLeading",
        "",
        "theorem UniversalBSDCurveData.minimal_eq",
        "    {W : WeierstrassCurve ℚ} [W.IsElliptic] (d : UniversalBSDCurveData W) :",
        "    d.toBSDResolutionClosure.witness.invariants.minimal =",
        "      Classical.choice (exists_globalMinimalModel W) :=",
        "  rfl",
        "",
        "theorem UniversalBSDCurveData.L_eq",
        "    {W : WeierstrassCurve ℚ} [W.IsElliptic] (d : UniversalBSDCurveData W) :",
        "    d.toBSDResolutionClosure.witness.L = LFunction W :=",
        "  rfl",
        "",
        "theorem bsd_unconditional_rank_of_data",
        "    (hData : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],",
        "      Nonempty (UniversalBSDCurveData W)) :",
        "    BSDRankConjecture := by",
        "  refine bsd_rank_of_universal_closure ?_",
        "  intro W inst",
        "  rcases hData W with ⟨d⟩",
        "  exact ⟨d.toBSDResolutionClosure, d.minimal_eq, d.L_eq⟩",
        "",
        "theorem bsd_unconditional_full_of_data",
        "    (hData : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],",
        "      Nonempty (UniversalBSDCurveData W)) :",
        "    BSDFullConjecture := by",
        "  refine bsd_full_of_universal_closure ?_",
        "  intro W inst",
        "  rcases hData W with ⟨d⟩",
        "  exact ⟨d.toBSDResolutionClosure, d.minimal_eq, d.L_eq⟩",
        "",
    ]

    targets = [
        "Imscribing.Millennium.BSDResolution.UniversalBSDCurveData.toBSDResolutionClosure",
        "Imscribing.Millennium.BSDResolution.bsd_unconditional_rank_of_data",
        "Imscribing.Millennium.BSDResolution.bsd_unconditional_full_of_data",
    ]

    if universal_data_hit is not None:
        head = decl_signature_head(universal_data_hit.block)
        _, ret = split_top_level_colon(head)
        is_nonempty = bool(re.search(r"\bNonempty\b", ret))
        lines.extend([
            "theorem bsd_unconditional_rank : BSDRankConjecture :=",
            "  bsd_unconditional_rank_of_data (fun W _ =>"
            + (f" {universal_data_hit.qualified} W)" if is_nonempty else f" ⟨{universal_data_hit.qualified} W⟩)"),
            "",
            "theorem bsd_unconditional_full : BSDFullConjecture :=",
            "  bsd_unconditional_full_of_data (fun W _ =>"
            + (f" {universal_data_hit.qualified} W)" if is_nonempty else f" ⟨{universal_data_hit.qualified} W⟩)"),
            "",
        ])
        targets.extend([
            "Imscribing.Millennium.BSDResolution.bsd_unconditional_rank",
            "Imscribing.Millennium.BSDResolution.bsd_unconditional_full",
        ])

    lines.extend([
        "end Imscribing.Millennium.BSDResolution",
        "",
        *[f"#print axioms {t}" for t in targets],
        UNI_END,
    ])
    return "\n".join(lines) + "\n"


def ensure_core_import(text: str) -> str:
    required = "Imscribing.Millennium.TrilatticeBSDCoreProofs"
    if re.search(rf"^\s*import\s+{re.escape(required)}\b", text, flags=re.MULTILINE):
        return text
    lines = text.splitlines(keepends=True)
    last_imp = -1
    for i, ln in enumerate(lines):
        if re.match(r"^\s*import\s+", ln):
            last_imp = i
    if last_imp >= 0:
        lines.insert(last_imp + 1, f"import {required}\n")
        return "".join(lines)
    return f"import {required}\n" + text


def apply_to_bsd_unconditional(
    uncond_file: Path,
    block: str,
    dry_run: bool,
) -> bool:
    if not uncond_file.exists():
        raise FileNotFoundError(
            f"{uncond_file} does not exist; run patch_bsd_unconditional.py --verify first."
        )
    orig = uncond_file.read_text(encoding="utf-8")
    updated = ensure_core_import(orig)
    pat = re.compile(re.escape(UNI_BEGIN) + r".*?" + re.escape(UNI_END) + r"\n?", flags=re.DOTALL)
    if pat.search(updated):
        updated = pat.sub(block, updated, count=1)
    else:
        if updated and not updated.endswith("\n"):
            updated += "\n"
        updated += "\n" + block

    if dry_run:
        print(updated)
        return updated != orig

    if updated == orig:
        return False
    shutil.copy2(uncond_file, uncond_file.with_suffix(uncond_file.suffix + ".bak"))
    uncond_file.write_text(updated, encoding="utf-8")
    return True


def verify_with_lean(p4ramill_root: Path, uncond_file: Path, require_uncond: bool) -> int:
    rel = uncond_file.relative_to(p4ramill_root)
    proc = subprocess.run(
        ["lake", "env", "lean", str(rel)],
        cwd=p4ramill_root,
        text=True,
        capture_output=True,
    )
    sys.stdout.write(proc.stdout)
    sys.stderr.write(proc.stderr)
    if proc.returncode != 0:
        return proc.returncode
    combined = proc.stdout + "\n" + proc.stderr
    seen: Set[str] = set()
    for decl, ax_str in re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", combined):
        seen.add(decl)
        axs = {a.strip() for a in ax_str.split(",") if a.strip()}
        bad = axs - ALLOWED_AXIOMS
        if bad:
            sys.stderr.write(f"ERROR: {decl} uses disallowed axioms: {sorted(bad)}\n")
            return 2
    req = {
        "Imscribing.Millennium.BSDResolution.bsd_unconditional_rank_of_data",
        "Imscribing.Millennium.BSDResolution.bsd_unconditional_full_of_data",
    }
    if require_uncond:
        req.update({
            "Imscribing.Millennium.BSDResolution.bsd_unconditional_rank",
            "Imscribing.Millennium.BSDResolution.bsd_unconditional_full",
        })
    missing = req - seen
    if missing:
        sys.stderr.write(f"ERROR: Missing #print axioms for: {sorted(missing)}\n")
        return 3
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Audit general-curve BSD component constructors and patch UniversalBSDCurveData bridge."
    )
    parser.add_argument("--root", type=Path, default=Path("."), help="Repo or p4ramill root")
    parser.add_argument("--dry-run", action="store_true", help="Print updated BSD_Unconditional.lean")
    parser.add_argument("--verify", action="store_true", help="Run `lake env lean` and verify axioms")
    args = parser.parse_args()

    p4ramill_root, mdir = locate_millennium_dir(args.root.resolve())
    hits, universal_data_hit = scan_general_constructors(mdir)

    print("=== General-Curve (non-W11a1) Component Constructor Inventory ===")
    for comp, entries in hits.items():
        print(f"  {comp}: {len(entries)} hit(s)")
        for d in entries[:10]:
            print(f"    - [{d.file.name}:{d.line}] {d.qualified}")
        if len(entries) > 10:
            print(f"    ... (+{len(entries) - 10} more)")

    block = render_universal_assembly_block(universal_data_hit)
    uncond_file = mdir / "BSD_Unconditional.lean"
    changed = apply_to_bsd_unconditional(uncond_file, block, dry_run=args.dry_run)
    if not args.dry_run:
        print(
            f"\nUpdated {uncond_file} "
            f"(changed={changed}, universal_data_hit={universal_data_hit.qualified if universal_data_hit else None})."
        )

    if args.verify and not args.dry_run:
        return verify_with_lean(p4ramill_root, uncond_file, require_uncond=(universal_data_hit is not None))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())