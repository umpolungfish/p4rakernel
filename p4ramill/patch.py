#!/usr/bin/env python3
"""
apply_bsd_audit_patch.py

1. Replaces `axiom grammar_physics_correspondence` in Imscribing/Primitives/TierCrossing.lean
   with a kernel-verified proof.
2. Instruments Imscribing/AuditBSD.lean with `#print axioms` and a `Lean.collectAxioms`
   per-declaration scanner over Imscribing.Millennium.BSD_Resolution.
3. Automatically patches `igProtoCopy_isDagger` if `igProtoDelta` already sets `isDagger := true`.
4. Extracts exact definitions/call-sites for IGProtocol, NeronTateHeightData,
   BSDResolutionClosure, and Millennium.BSD axioms into `.audit_report.txt` for safe follow-up.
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

TIER_CROSSING_REL = pathlib.Path("Imscribing/Primitives/TierCrossing.lean")
AUDIT_BSD_REL = pathlib.Path("Imscribing/AuditBSD.lean")
IG_FUNCTOR_REL = pathlib.Path("Imscribing/IGFunctor.lean")
IG_MORPHISM_REL = pathlib.Path("Imscribing/IGMorphism.lean")
BSD_REL = pathlib.Path("Imscribing/Millennium/BSD.lean")
BSD_RES_REL = pathlib.Path("Imscribing/Millennium/BSD_Resolution.lean")

AUDIT_BEGIN = "-- BEGIN_AUDIT_BSD_AXIOM_SCAN"
AUDIT_END = "-- END_AUDIT_BSD_AXIOM_SCAN"

AUDIT_BLOCK = f"""{AUDIT_BEGIN}
#print axioms Imscribing.Millennium.BSDResolution.bsd_master_closure
#print axioms Imscribing.Millennium.BSDResolution.bsd_ellipticRank_eq_analyticOrderAtOne
#print axioms Imscribing.Millennium.BSDResolution.bsd_closure_arithmeticRank_eq_ellipticRank
#print axioms Imscribing.Millennium.BSDResolution.bsd_rank_equals_ord_vanishing_of_witness
#print axioms Imscribing.Millennium.BSDResolution.bsd_leading_coefficient_identity

section AuditBSDPerDecl
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let targetMod : Name := `Imscribing.Millennium.BSD_Resolution
  let isStd (ax : Name) : Bool :=
    ax == `propext || ax == `Classical.choice || ax == `Quot.sound
  let candidates : Array Name := env.constants.fold (init := #[]) fun acc name cinfo =>
    let inTarget := env.getModuleFor? name == some targetMod
    if inTarget && !name.isInternal && !(cinfo matches .ctorInfo _ || cinfo matches .recInfo _) then
      acc.push name
    else
      acc
  let sorted := candidates.qsort (·.toString < ·.toString)
  for name in sorted do
    let axs ← liftCoreM (Lean.collectAxioms name)
    let nonStd := axs.filter (!isStd ·)
    if !nonStd.isEmpty then
      logInfo m!"[AXIOMS] {{name}} => {{nonStd.toList}}"
end AuditBSDPerDecl
{AUDIT_END}
"""


def show_diff(path: pathlib.Path, old: str, new: str) -> None:
    diff = difflib.unified_diff(
        old.splitlines(keepends=True),
        new.splitlines(keepends=True),
        fromfile=f"a/{path}",
        tofile=f"b/{path}",
    )
    sys.stdout.writelines(diff)


def backup_and_write(
    root: pathlib.Path,
    rel: pathlib.Path,
    new_text: str,
    backup_dir: pathlib.Path,
    dry_run: bool,
) -> bool:
    target = root / rel
    old_text = target.read_text(encoding="utf-8")
    if old_text == new_text:
        print(f"[unchanged] {rel}")
        return False
    show_diff(rel, old_text, new_text)
    if not dry_run:
        bkp = backup_dir / rel
        bkp.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(target, bkp)
        target.write_text(new_text, encoding="utf-8")
        print(f"[patched]   {rel} (backup: {bkp})")
    else:
        print(f"[dry-run]   {rel}")
    return True


def patch_tier_crossing(text: str) -> tuple[str, bool]:
    pattern = re.compile(
        r"(?m)^([ \t]*)axiom[ \t]+grammar_physics_correspondence\b[\s\S]*?Real\.log[ \t]+10[^\n]*\n?"
    )
    m = pattern.search(text)
    if not m:
        if re.search(r"(?m)^[ \t]*theorem[ \t]+grammar_physics_correspondence\b", text):
            return text, True
        return text, False
    indent = m.group(1)
    replacement = (
        f"{indent}theorem grammar_physics_correspondence :\n"
        f"{indent}    ∀ N > (0 : ℝ), ∃ mass_ratio > (0 : ℝ), Real.log mass_ratio = -(N * Real.log 10) := by\n"
        f"{indent}  intro N _\n"
        f"{indent}  exact ⟨Real.exp (-(N * Real.log 10)), Real.exp_pos _, Real.log_exp _⟩\n"
    )
    return text[: m.start()] + replacement + text[m.end() :], True


def patch_audit_bsd(text: str) -> str:
    out = text
    if not re.search(r"(?m)^[ \t]*import[ \t]+Lean\b", out):
        m_imp = re.search(r"(?m)^[ \t]*import[ \t]+", out)
        if m_imp:
            out = out[: m_imp.start()] + "import Lean\n" + out[m_imp.start() :]
        else:
            out = "import Lean\n\n" + out

    marker_re = re.compile(
        re.escape(AUDIT_BEGIN) + r"[\s\S]*?" + re.escape(AUDIT_END) + r"\n?",
        re.MULTILINE,
    )
    if marker_re.search(out):
        out = marker_re.sub(AUDIT_BLOCK, out, count=1)
    else:
        if not out.endswith("\n"):
            out += "\n"
        out += "\n" + AUDIT_BLOCK
    return out


def patch_ig_functor(text: str) -> tuple[str, bool]:
    """
    Replaces `axiom igProtoCopy_isDagger ...` with `theorem igProtoCopy_isDagger ... := rfl`
    only when `igProtoDelta` explicitly sets `isDagger := true`.
    """
    delta_match = re.search(
        r"(?ms)^[ \t]*(?:def|noncomputable[ \t]+def)[ \t]+igProtoDelta\b[\s\S]*?(?=^[ \t]*(?:def|theorem|lemma|axiom|structure|inductive|end|namespace|section|#)|\Z)",
        text,
    )
    if not delta_match or not re.search(r"isDagger\s*:=\s*true", delta_match.group(0)):
        return text, False

    ax_re = re.compile(
        r"(?m)^([ \t]*)axiom[ \t]+igProtoCopy_isDagger\b([\s\S]*?\.isDagger\s*=\s*true[^\n]*\n?)"
    )
    m = ax_re.search(text)
    if not m:
        return text, False
    indent, sig = m.group(1), m.group(2).rstrip("\n")
    replacement = f"{indent}theorem igProtoCopy_isDagger{sig} :=\n{indent}  rfl\n"
    return text[: m.start()] + replacement + text[m.end() :], True


def collect_inspection_report(root: pathlib.Path) -> str:
    sections: list[str] = []
    targets = [
        ("IGProtocol / paralogical_*", IG_MORPHISM_REL,
         r"(?:structure|inductive|def|axiom)\s+(?:IGProtocol|paralogical_dagger|paralogicalLift|igProtoDelta)\b"),
        ("igProtoDelta / igProtoCopy_isDagger", IG_FUNCTOR_REL,
         r"(?:def|axiom|theorem)\s+(?:igProtoDelta|igProtoCopy_isDagger)\b"),
        ("Millennium.BSD axioms", BSD_REL,
         r"(?:axiom|def|structure)\s+(?:coates_wiles_axiom|bsd_rank_axiom|gross_zagier_kolyvagin_axiom|mordell_weil_axiom|BSDRankCertificate|BSDRankConjecture)\b"),
        ("BSD_Resolution liftNeronTateBilin", BSD_RES_REL,
         r"(?:private\s+)?(?:noncomputable\s+)?def\s+liftNeronTateBilin\b"),
    ]
    for title, rel, regex in targets:
        p = root / rel
        sections.append(f"=== {title} ({rel}) ===")
        if not p.exists():
            sections.append("  [file not found]")
            continue
        lines = p.read_text(encoding="utf-8").splitlines()
        rx = re.compile(regex)
        hits = [i for i, line in enumerate(lines) if rx.search(line)]
        if not hits:
            sections.append("  [no direct match]")
            continue
        for idx in hits:
            lo = max(0, idx - 2)
            hi = min(len(lines), idx + 28)
            sections.append(f"--- lines {lo + 1}..{hi} ---")
            for j in range(lo, hi):
                sections.append(f"{j + 1:5d}: {lines[j]}")

    # Scan for callers of coates_wiles_axiom / bsd_rank_axiom across Imscribing/
    sections.append("=== References to BSD axioms across Imscribing/ ===")
    ref_rx = re.compile(r"\b(?:coates_wiles_axiom|bsd_rank_axiom|gross_zagier_kolyvagin_axiom|mordell_weil_axiom)\b")
    for lean_file in sorted((root / "Imscribing").rglob("*.lean")):
        for i, line in enumerate(lean_file.read_text(encoding="utf-8").splitlines(), 1):
            if ref_rx.search(line):
                sections.append(f"  {lean_file.relative_to(root)}:{i}: {line}")

    return "\n".join(sections) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(description="Patch TierCrossing.lean & AuditBSD.lean and inspect BSD axioms.")
    parser.add_argument("--root", type=pathlib.Path, default=pathlib.Path("."), help="Repo root containing Imscribing/")
    parser.add_argument("--dry-run", action="store_true", help="Print diffs without modifying files")
    parser.add_argument("--build", action="store_true", help="Run `lake build Imscribing.AuditBSD` after patching")
    args = parser.parse_args()

    root = args.root.resolve()
    if not (root / "Imscribing").is_dir():
        print(f"error: {root / 'Imscribing'} not found", file=sys.stderr)
        return 1

    stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
    backup_dir = root / ".audit_patch_backups" / stamp

    # 1. TierCrossing.lean
    tc_path = root / TIER_CROSSING_REL
    if tc_path.exists():
        tc_old = tc_path.read_text(encoding="utf-8")
        tc_new, ok = patch_tier_crossing(tc_old)
        if not ok:
            print(f"[warn] Could not match `axiom grammar_physics_correspondence` in {TIER_CROSSING_REL}")
        else:
            backup_and_write(root, TIER_CROSSING_REL, tc_new, backup_dir, args.dry_run)
    else:
        print(f"[warn] Missing {TIER_CROSSING_REL}")

    # 2. AuditBSD.lean
    ab_path = root / AUDIT_BSD_REL
    if ab_path.exists():
        ab_old = ab_path.read_text(encoding="utf-8")
        ab_new = patch_audit_bsd(ab_old)
        backup_and_write(root, AUDIT_BSD_REL, ab_new, backup_dir, args.dry_run)
    else:
        print(f"[warn] Missing {AUDIT_BSD_REL}")

    # 3. IGFunctor.lean (only if igProtoDelta already sets isDagger := true)
    igf_path = root / IG_FUNCTOR_REL
    if igf_path.exists():
        igf_old = igf_path.read_text(encoding="utf-8")
        igf_new, patched_igf = patch_ig_functor(igf_old)
        if patched_igf:
            backup_and_write(root, IG_FUNCTOR_REL, igf_new, backup_dir, args.dry_run)
        else:
            print(f"[info] {IG_FUNCTOR_REL}: `igProtoCopy_isDagger` left for inspection (see .audit_report.txt)")

    # 4. Write inspection report for remaining definitions & call-sites
    report = collect_inspection_report(root)
    report_path = root / ".audit_report.txt"
    if not args.dry_run:
        report_path.write_text(report, encoding="utf-8")
        print(f"[report]    wrote {report_path}")
    else:
        print(report)

    # 5. Optional build
    if args.build and not args.dry_run:
        print("[build]     running `lake build Imscribing.AuditBSD`...")
        proc = subprocess.run(
            ["lake", "build", "Imscribing.AuditBSD"],
            cwd=root,
            check=False,
        )
        return proc.returncode

    return 0


if __name__ == "__main__":
    raise SystemExit(main())