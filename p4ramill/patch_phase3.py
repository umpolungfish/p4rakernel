#!/usr/bin/env python3
"""
patch_phase3.py

1. Tightens `coates_wiles_axiom` and `bsd_rank_zero_cm` in Imscribing/Millennium/BSD.lean
   from `True → True` to `HasCM W → analyticRank W = 0` (if no external callers pass `trivial`).
2. Prints `.audit_phase2_dump.txt` and scans all of Imscribing/ for exhaustive IGProtocol
   pattern matches.
3. Builds `Imscribing.Millennium.BSD` and `Imscribing.AuditBSD`.
"""

from __future__ import annotations

import argparse
import datetime
import difflib
import pathlib
import re
import shutil
import subprocess
import sys

BSD_REL = pathlib.Path("Imscribing/Millennium/BSD.lean")
DUMP_REL = pathlib.Path(".audit_phase2_dump.txt")

CM_PATCH_TARGET = """/-- Coates-Wiles theorem axiom (MathlibGap). -/
axiom coates_wiles_axiom (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (_ : True) (_ : True) : BSDRankCertificate W

/-- Gross-Zagier + Kolyvagin theorem axiom (MathlibGap). -/
axiom gross_zagier_kolyvagin_axiom (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (_ : analyticRank W ≤ 1) : BSDRankCertificate W

theorem bsd_rank_zero_cm (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (h_cm : True) (h_L : True)
    : BSDRankCertificate W :=
  coates_wiles_axiom W h_cm h_L"""

CM_PATCH_REPLACEMENT = """/-- Complex multiplication over ℚ: `W.j` lies in the 13 rational CM j-invariants. -/
def HasCM (W : WeierstrassCurve ℚ) [W.IsElliptic] : Prop :=
  W.j ∈ ({0, 1728, -3375, 8000, -32768, 54000, 287496, -884736,
          -12288000, 16581375, -884736000, -147197952000, -262537412640768000} : Finset ℚ)

/-- Coates-Wiles theorem axiom (MathlibGap). -/
axiom coates_wiles_axiom (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (_ : HasCM W) (_ : analyticRank W = 0) : BSDRankCertificate W

/-- Gross-Zagier + Kolyvagin theorem axiom (MathlibGap). -/
axiom gross_zagier_kolyvagin_axiom (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (_ : analyticRank W ≤ 1) : BSDRankCertificate W

theorem bsd_rank_zero_cm (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (h_cm : HasCM W) (h_L : analyticRank W = 0)
    : BSDRankCertificate W :=
  coates_wiles_axiom W h_cm h_L"""


def find_external_cw_callers(root: pathlib.Path) -> list[str]:
    hits: list[str] = []
    rx = re.compile(r"\b(?:bsd_rank_zero_cm|coates_wiles_axiom)\b")
    for f in sorted((root / "Imscribing").rglob("*.lean")):
        rel = f.relative_to(root)
        if rel in (BSD_REL, pathlib.Path("Imscribing/Millennium/BSD_Defs.lean")):
            continue
        for i, ln in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
            if rx.search(ln) and not ln.lstrip().startswith("--"):
                hits.append(f"{rel}:{i}: {ln}")
    return hits


def main() -> int:
    parser = argparse.ArgumentParser(description="Tighten Coates-Wiles preconditions and inspect IGProtocol usage.")
    parser.add_argument("--root", type=pathlib.Path, default=pathlib.Path("."))
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--build", action="store_true")
    args = parser.parse_args()

    root = args.root.resolve()
    stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
    backup_dir = root / ".audit_patch_backups" / stamp

    # 1. Tighten coates_wiles_axiom / bsd_rank_zero_cm if no external callers break
    cw_callers = find_external_cw_callers(root)
    bsd_path = root / BSD_REL
    bsd_text = bsd_path.read_text(encoding="utf-8")
    if cw_callers:
        print("[skip-cw] External callers of coates_wiles_axiom / bsd_rank_zero_cm found:")
        for c in cw_callers:
            print("  " + c)
    elif CM_PATCH_TARGET in bsd_text:
        new_bsd = bsd_text.replace(CM_PATCH_TARGET, CM_PATCH_REPLACEMENT, 1)
        sys.stdout.writelines(
            difflib.unified_diff(
                bsd_text.splitlines(keepends=True),
                new_bsd.splitlines(keepends=True),
                fromfile=f"a/{BSD_REL}",
                tofile=f"b/{BSD_REL}",
            )
        )
        if not args.dry_run:
            bkp = backup_dir / BSD_REL
            bkp.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(bsd_path, bkp)
            bsd_path.write_text(new_bsd, encoding="utf-8")
            print(f"[patched] {BSD_REL}")
    else:
        print(f"[info] {BSD_REL} already patched or differs from expected block")

    # 2. Print .audit_phase2_dump.txt if present
    dump_path = root / DUMP_REL
    print("\n=== .audit_phase2_dump.txt ===")
    if dump_path.exists():
        print(dump_path.read_text(encoding="utf-8"))
    else:
        print("[missing .audit_phase2_dump.txt]")

    # 3. Full-tree IGProtocol constructor match scan (including Ob3ects/)
    print("=== Full-tree IGProtocol constructor pattern matches (outside IGMorphism.lean) ===")
    pat_rx = re.compile(r"\|\s*\.(?:refl|arrow|seq|prod|withGram|withMem)\b")
    matches: list[str] = []
    for f in sorted((root / "Imscribing").rglob("*.lean")):
        rel = f.relative_to(root)
        if rel == pathlib.Path("Imscribing/IGMorphism.lean"):
            continue
        for i, ln in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
            if pat_rx.search(ln):
                matches.append(f"  {rel}:{i}: {ln}")
    print(f"Total external matches: {len(matches)}")
    for m in matches[:40]:
        print(m)

    # 4. Build both BSD and AuditBSD
    if args.build and not args.dry_run:
        print("\n[build] running `lake build Imscribing.Millennium.BSD Imscribing.AuditBSD`...")
        proc = subprocess.run(
            ["lake", "build", "Imscribing.Millennium.BSD", "Imscribing.AuditBSD"],
            cwd=root,
            check=False,
        )
        return proc.returncode
    return 0


if __name__ == "__main__":
    raise SystemExit(main())