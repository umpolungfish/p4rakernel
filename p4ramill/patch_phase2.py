#!/usr/bin/env python3
"""
patch_phase2.py

1. Splits Imscribing/Millennium/BSD.lean into:
   - Imscribing/Millennium/BSD_Defs.lean (definitions & axiom-free theorems)
   - Imscribing/Millennium/BSD.lean      (imports BSD_Defs; houses the 4 BSD axioms + 4 wrappers)
2. Switches Imscribing/Millennium/BSD_Resolution.lean (and TrilatticeBSDLeadingTerm.lean
   when it does not reference the 4 BSD axioms) from `import Imscribing.Millennium.BSD`
   to `import Imscribing.Millennium.BSD_Defs`.
3. Writes `.audit_phase2_dump.txt` with the remaining short slices needed to demote
   the 5 IGMorphism/IGFunctor axioms and flatten `liftNeronTateBilin`.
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
BSD_DEFS_REL = pathlib.Path("Imscribing/Millennium/BSD_Defs.lean")
BSD_RES_REL = pathlib.Path("Imscribing/Millennium/BSD_Resolution.lean")
LEADING_TERM_REL = pathlib.Path("Imscribing/Millennium/TrilatticeBSDLeadingTerm.lean")
IG_MORPHISM_REL = pathlib.Path("Imscribing/IGMorphism.lean")
AUDIT_BSD_REL = pathlib.Path("Imscribing/AuditBSD.lean")

BSD_AXIOM_SYMBOLS = (
    "mordell_weil_axiom",
    "mordell_weil",
    "bsd_rank_axiom",
    "bsd_certificate",
    "coates_wiles_axiom",
    "bsd_rank_zero_cm",
    "gross_zagier_kolyvagin_axiom",
    "bsd_rank_at_most_one",
)

# Exact blocks to move out of BSD_Defs.lean into BSD.lean
BSD_REMOVE_PATTERNS = [
    r"(?m)^axiom[ \t]+mordell_weil_axiom\b[\s\S]*?AddGroup\.FG[ \t]+\(MordellWeilGroup[ \t]+W\)[ \t]*\n",
    r"(?m)^theorem[ \t]+mordell_weil\b[\s\S]*?mordell_weil_axiom[ \t]+W[ \t]*\n",
    r"(?m)^axiom[ \t]+bsd_rank_axiom\b[^\n]*\n",
    r"(?m)^theorem[ \t]+bsd_certificate\b[\s\S]*?bsd_rank_axiom[ \t]*\n",
    r"(?m)^axiom[ \t]+coates_wiles_axiom\b[\s\S]*?BSDRankCertificate[ \t]+W[ \t]*\n",
    r"(?m)^axiom[ \t]+gross_zagier_kolyvagin_axiom\b[\s\S]*?BSDRankCertificate[ \t]+W[ \t]*\n",
    r"(?m)^theorem[ \t]+bsd_rank_zero_cm\b[\s\S]*?coates_wiles_axiom[ \t]+W[ \t]+h_cm[ \t]+h_L[ \t]*\n",
    r"(?m)^theorem[ \t]+bsd_rank_at_most_one\b[\s\S]*?gross_zagier_kolyvagin_axiom[ \t]+W[ \t]+h[ \t]*\n",
]

BSD_WRAPPER_FILE = """-- Imscribing/Millennium/BSD.lean
-- Isolated classical/open BSD axioms; algebraic/analytic definitions live in BSD_Defs.lean.

import Imscribing.Millennium.BSD_Defs

set_option linter.unusedVariables false

open WeierstrassCurve

namespace Millennium.BSD

/-- Mordell-Weil theorem axiom (MathlibGap). -/
axiom mordell_weil_axiom (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    AddGroup.FG (MordellWeilGroup W)

theorem mordell_weil (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    AddGroup.FG (MordellWeilGroup W) :=
  mordell_weil_axiom W

/-- BSD rank conjecture axiom (OpenProblem). -/
axiom bsd_rank_axiom : BSDRankConjecture

theorem bsd_certificate : BSDRankConjecture :=
  bsd_rank_axiom

/-- Coates-Wiles theorem axiom (MathlibGap). -/
axiom coates_wiles_axiom (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (_ : True) (_ : True) : BSDRankCertificate W

/-- Gross-Zagier + Kolyvagin theorem axiom (MathlibGap). -/
axiom gross_zagier_kolyvagin_axiom (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (_ : analyticRank W ≤ 1) : BSDRankCertificate W

theorem bsd_rank_zero_cm (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (h_cm : True) (h_L : True)
    : BSDRankCertificate W :=
  coates_wiles_axiom W h_cm h_L

theorem bsd_rank_at_most_one (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (h : analyticRank W ≤ 1) :
    BSDRankCertificate W :=
  gross_zagier_kolyvagin_axiom W h

end Millennium.BSD
"""


def show_diff(rel: pathlib.Path, old: str, new: str) -> None:
    sys.stdout.writelines(
        difflib.unified_diff(
            old.splitlines(keepends=True),
            new.splitlines(keepends=True),
            fromfile=f"a/{rel}",
            tofile=f"b/{rel}",
        )
    )


def backup_and_write(
    root: pathlib.Path,
    rel: pathlib.Path,
    new_text: str,
    backup_dir: pathlib.Path,
    dry_run: bool,
) -> None:
    target = root / rel
    old_text = target.read_text(encoding="utf-8") if target.exists() else ""
    if old_text == new_text:
        print(f"[unchanged] {rel}")
        return
    show_diff(rel, old_text, new_text)
    if not dry_run:
        if target.exists():
            bkp = backup_dir / rel
            bkp.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(target, bkp)
        target.write_text(new_text, encoding="utf-8")
        print(f"[written]   {rel}")
    else:
        print(f"[dry-run]   {rel}")


def build_bsd_defs(bsd_text: str) -> tuple[str, bool]:
    if "import Imscribing.Millennium.BSD_Defs" in bsd_text:
        return bsd_text, False
    defs_text = bsd_text
    for pat in BSD_REMOVE_PATTERNS:
        rx = re.compile(pat)
        if not rx.search(defs_text):
            print(f"[warn] pattern not matched in BSD.lean: {pat}", file=sys.stderr)
            return bsd_text, False
        defs_text = rx.sub("", defs_text, count=1)
    # Double-check no `axiom ` remains in BSD_Defs.lean
    if re.search(r"(?m)^\s*axiom\s+", defs_text):
        print("[warn] unexpected `axiom` remains in BSD_Defs candidate; aborting split", file=sys.stderr)
        return bsd_text, False
    return defs_text, True


def switch_import_to_defs(root: pathlib.Path, rel: pathlib.Path, backup_dir: pathlib.Path, dry_run: bool) -> None:
    p = root / rel
    if not p.exists():
        return
    text = p.read_text(encoding="utf-8")
    sym_rx = re.compile(r"\b(?:" + "|".join(BSD_AXIOM_SYMBOLS) + r")\b")
    # Check non-comment lines for usage of any of the 8 BSD axiom/wrapper symbols
    code_lines = [ln for ln in text.splitlines() if not ln.lstrip().startswith("--")]
    if sym_rx.search("\n".join(code_lines)):
        print(f"[keep-bsd]  {rel} references BSD axiom/wrapper symbol; keeping BSD import")
        return
    new_text = re.sub(
        r"(?m)^([ \t]*import[ \t]+Imscribing\.Millennium\.BSD)\b",
        r"\1_Defs",
        text,
    )
    backup_and_write(root, rel, new_text, backup_dir, dry_run)


def dump_phase2_context(root: pathlib.Path) -> str:
    out: list[str] = []

    def dump_slice(rel: pathlib.Path, lo: int, hi: int) -> None:
        p = root / rel
        out.append(f"=== {rel}:{lo}..{hi} ===")
        if not p.exists():
            out.append("  [missing]")
            return
        lines = p.read_text(encoding="utf-8").splitlines()
        for idx in range(max(0, lo - 1), min(len(lines), hi)):
            out.append(f"{idx + 1:5d}: {lines[idx]}")

    dump_slice(AUDIT_BSD_REL, 1, 45)
    dump_slice(IG_MORPHISM_REL, 190, 260)
    dump_slice(BSD_RES_REL, 1, 55)
    dump_slice(BSD_RES_REL, 280, 345)
    dump_slice(LEADING_TERM_REL, 1, 40)

    out.append("=== IGProtocol pattern matches across Imscribing/ (excluding Ob3ects/GateCheck) ===")
    pat_rx = re.compile(r"\|\s*\.(?:refl|arrow|seq|prod|withGram|withMem)\b")
    for f in sorted((root / "Imscribing").rglob("*.lean")):
        rel = f.relative_to(root)
        if "Ob3ects" in rel.parts:
            continue
        txt = f.read_text(encoding="utf-8").splitlines()
        hits = [f"  {rel}:{i}: {ln}" for i, ln in enumerate(txt, 1) if pat_rx.search(ln)]
        if hits:
            out.extend(hits[:30])

    out.append("=== Callers of bsd_rank_zero_cm / coates_wiles_axiom ===")
    cw_rx = re.compile(r"\b(?:bsd_rank_zero_cm|coates_wiles_axiom)\b")
    for f in sorted((root / "Imscribing").rglob("*.lean")):
        rel = f.relative_to(root)
        for i, ln in enumerate(f.read_text(encoding="utf-8").splitlines(), 1):
            if cw_rx.search(ln):
                out.append(f"  {rel}:{i}: {ln}")

    out.append("=== lakefile ===")
    for lf in ("lakefile.lean", "lakefile.toml"):
        p = root / lf
        if p.exists():
            out.append(f"--- {lf} ---")
            out.append(p.read_text(encoding="utf-8"))

    return "\n".join(out) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description="Split BSD_Defs from BSD axioms and dump Phase-3 context.")
    parser.add_argument("--root", type=pathlib.Path, default=pathlib.Path("."))
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--build", action="store_true")
    args = parser.parse_args()

    root = args.root.resolve()
    stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
    backup_dir = root / ".audit_patch_backups" / stamp

    bsd_path = root / BSD_REL
    bsd_text = bsd_path.read_text(encoding="utf-8")
    defs_text, ok = build_bsd_defs(bsd_text)
    if ok:
        backup_and_write(root, BSD_DEFS_REL, defs_text, backup_dir, args.dry_run)
        backup_and_write(root, BSD_REL, BSD_WRAPPER_FILE, backup_dir, args.dry_run)
    else:
        print(f"[info] {BSD_REL} already split or skipped")

    switch_import_to_defs(root, BSD_RES_REL, backup_dir, args.dry_run)
    switch_import_to_defs(root, LEADING_TERM_REL, backup_dir, args.dry_run)

    dump = dump_phase2_context(root)
    dump_path = root / ".audit_phase2_dump.txt"
    if not args.dry_run:
        dump_path.write_text(dump, encoding="utf-8")
        print(f"[dump]      wrote {dump_path}")
    else:
        print(dump)

    if args.build and not args.dry_run:
        print("[build]     running `lake build Imscribing.AuditBSD`...")
        proc = subprocess.run(["lake", "build", "Imscribing.AuditBSD"], cwd=root, check=False)
        return proc.returncode
    return 0


if __name__ == "__main__":
    raise SystemExit(main())