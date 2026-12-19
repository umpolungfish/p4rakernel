#!/usr/bin/env python3
"""
patch_phase4.py

1. Adds "Imscribing.Millennium.BSD_Defs" to lakefile.toml so lake compiles it.
2. Constructively implements `paralogical_dagger`, `paralogical_dagger_depth`,
   `paralogicalLift`, and `paralogicalLift_depth` in IGMorphism.lean.
3. Fixes `paralogical_copy` label rel = ear so `igProtoCopy_isDagger` is proved by `rfl` in IGFunctor.lean.
4. Flattens `liftNeronTateBilin` in BSD_Resolution.lean to eliminate the 25 _proof_* artifacts.
5. Runs `lake build Imscribing.AuditBSD`.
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

LAKEFILE_REL = pathlib.Path("lakefile.toml")
IG_MORPHISM_REL = pathlib.Path("Imscribing/IGMorphism.lean")
IG_FUNCTOR_REL = pathlib.Path("Imscribing/IGFunctor.lean")
BSD_RES_REL = pathlib.Path("Imscribing/Millennium/BSD_Resolution.lean")

def show_diff(rel: pathlib.Path, old: str, new: str) -> None:
    sys.stdout.writelines(
        difflib.unified_diff(
            old.splitlines(keepends=True),
            new.splitlines(keepends=True),
            fromfile=f"a/{rel}",
            tofile=f"b/{rel}",
        )
    )

def backup_and_write(root: pathlib.Path, rel: pathlib.Path, new_text: str, backup_dir: pathlib.Path, dry_run: bool) -> None:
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

# -----------------------------------------------------------------------------
# 1. Patch lakefile.toml
# -----------------------------------------------------------------------------
def patch_lakefile(text: str) -> tuple[str, bool]:
    if '"Imscribing.Millennium.BSD_Defs"' in text:
        return text, True
    target = '"Imscribing.Millennium.BSD",'
    if target not in text:
        return text, False
    replacement = '  "Imscribing.Millennium.BSD_Defs",\n  "Imscribing.Millennium.BSD",'
    return text.replace(target, replacement, 1), True

# -----------------------------------------------------------------------------
# 2. Patch IGMorphism.lean
# -----------------------------------------------------------------------------
NEW_DAGGER_AND_COPY_BLOCK = """/-- Paralogical dagger: reverses protocol transitions while preserving structural depth. -/
def paralogical_dagger {a b : Imscription} :
    (p : IGProtocol a b) → (h : p.isDagger = true) → IGProtocol b a
  | .refl s, _ => .refl s
  | .arrow lbl src tgt, _ => .arrow lbl tgt src
  | .seq f g, h =>
      have hf : f.isDagger = true := by
        simp only [IGProtocol.isDagger, Bool.and_eq_true] at h; exact h.1
      have hg : g.isDagger = true := by
        simp only [IGProtocol.isDagger, Bool.and_eq_true] at h; exact h.2
      .seq (paralogical_dagger g hg) (paralogical_dagger f hf)
  | .prod f g, h =>
      have hf : f.isDagger = true := by
        simp only [IGProtocol.isDagger, Bool.and_eq_true] at h; exact h.1
      have hg : g.isDagger = true := by
        simp only [IGProtocol.isDagger, Bool.and_eq_true] at h; exact h.2
      .prod (paralogical_dagger f hf) (paralogical_dagger g hg)
  | .withGram g p, h =>
      .withGram g (paralogical_dagger p h)
  | .withMem m p, h =>
      .withMem m (paralogical_dagger p h)

/-- P1a. Dagger preserves arrow depth identically. -/
theorem paralogical_dagger_depth {a b : Imscription}
    (p : IGProtocol a b) (h : p.isDagger = true) :
    (paralogical_dagger p h).depth = p.depth := by
  induction p with
  | refl => rfl
  | arrow => rfl
  | seq f g ihf ihg =>
      simp only [IGProtocol.isDagger, Bool.and_eq_true] at h
      simp only [paralogical_dagger, IGProtocol.depth]
      rw [ihg h.2, ihf h.1, add_comm]
  | prod f g ihf ihg =>
      simp only [IGProtocol.isDagger, Bool.and_eq_true] at h
      simp only [paralogical_dagger, IGProtocol.depth]
      rw [ihf h.1, ihg h.2]
  | withGram g p ih =>
      simp only [paralogical_dagger, IGProtocol.depth]
      exact ih h
  | withMem m p ih =>
      simp only [paralogical_dagger, IGProtocol.depth]
      exact ih h

/-- Canonical ear label for dagger-compatible copy arrows. -/
private def copyArrowLabel (s : Imscription) : Imscription :=
  { s with rel := .ear, pol := .or' }

/-- P2. Frobenius copy with ear-labeled arrows (isDagger = true). -/
def paralogical_copy {s : Imscription} (_h : imscriptionTier s = .O_inf) :
    { p : IGProtocol s (tensorProduct s s) // p.depth = 1 } :=
  ⟨.prod (.arrow (copyArrowLabel s) s s) (.arrow (copyArrowLabel s) s s), rfl⟩"""

NEW_LIFT_BLOCK = """/-- Paralogical lift: tensor with odotOperator is functorial over IGProtocol. -/
def paralogicalLift {a b : Imscription} :
    IGProtocol a b →
    IGProtocol (tensorProduct a odotOperator) (tensorProduct b odotOperator)
  | .refl s => .refl (tensorProduct s odotOperator)
  | .arrow lbl src tgt =>
      .arrow lbl (tensorProduct src odotOperator) (tensorProduct tgt odotOperator)
  | .seq f g => .seq (paralogicalLift f) (paralogicalLift g)
  | .prod f g =>
      -- Lifts product fork consistently
      .prod (paralogicalLift f) (paralogicalLift g)
  | .withGram g p => .withGram g (paralogicalLift p)
  | .withMem m p => .withMem m (paralogicalLift p)

/-- Lift preserves depth: the paralogical frame adds no cost. -/
theorem paralogicalLift_depth {a b : Imscription} (p : IGProtocol a b) :
    (paralogicalLift p).depth = p.depth := by
  induction p with
  | refl => rfl
  | arrow => rfl
  | seq f g ihf ihg =>
      simp only [paralogicalLift, IGProtocol.depth, ihf, ihg]
  | prod f g ihf ihg =>
      simp only [paralogicalLift, IGProtocol.depth, ihf, ihg]
  | withGram g p ih =>
      simp only [paralogicalLift, IGProtocol.depth, ih]
  | withMem m p ih =>
      simp only [paralogicalLift, IGProtocol.depth, ih]"""

def patch_ig_morphism(text: str) -> tuple[str, bool]:
    out = text
    # Replace paralogical_dagger and paralogical_dagger_depth axioms up through paralogical_copy
    pattern1 = re.compile(
        r"(?m)^axiom[ \t]+paralogical_dagger\b[\s\S]*?def[ \t]+paralogical_copy\b[\s\S]*?rfl\s*⟩"
    )
    if not pattern1.search(out):
        return text, False
    out = pattern1.sub(NEW_DAGGER_AND_COPY_BLOCK, out, count=1)

    # Replace paralogicalLift and paralogicalLift_depth axioms
    pattern2 = re.compile(
        r"(?m)^axiom[ \t]+paralogicalLift\b[\s\S]*?axiom[ \t]+paralogicalLift_depth\b[^\n]*"
    )
    if not pattern2.search(out):
        return text, False
    out = pattern2.sub(NEW_LIFT_BLOCK, out, count=1)

    return out, True

# -----------------------------------------------------------------------------
# 3. Patch IGFunctor.lean
# -----------------------------------------------------------------------------
def patch_ig_functor(text: str) -> tuple[str, bool]:
    pattern = re.compile(
        r"(?m)^axiom[ \t]+igProtoCopy_isDagger\b[\s\S]*?\(igProtoDelta[ \t]+s[ \t]+h\)\.isDagger[ \t]*=[ \t]*true\n?"
    )
    if not pattern.search(text):
        return text, False
    replacement = (
        "theorem igProtoCopy_isDagger (s : Imscription) (h : imscriptionTier s = .O_inf) :\n"
        "    (igProtoDelta s h).isDagger = true := by\n"
        "  dsimp only [igProtoDelta, paralogical_copy, copyArrowLabel, IGProtocol.isDagger]\n"
        "  decide\n"
    )
    return pattern.sub(replacement, text, count=1), True

# -----------------------------------------------------------------------------
# 4. Patch BSD_Resolution.lean (liftNeronTateBilin)
# -----------------------------------------------------------------------------
NEW_NERONTATE_BILIN_BLOCK = """private noncomputable def liftNeronTateRight
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {r : ℕ}
    (d : NeronTateHeightData W r) (q₁ : ℚ) (P : RationalPoints W) :
    TensorProduct ℤ ℚ (RationalPoints W) →ₗ[ℤ] ℝ :=
  TensorProduct.lift
    (LinearMap.mk₂ ℤ
      (fun (q₂ : ℚ) (Q : RationalPoints W) => (q₁ * q₂ : ℝ) * d.pairing P Q)
      (fun a b Q => by push_cast; ring)
      (fun n a Q => by dsimp only; simp only [zsmul_eq_mul]; push_cast; ring)
      (fun q₂ Q₁ Q₂ => by
        dsimp only
        rw [d.pairing_symm P Q₁, d.pairing_symm P (Q₁ + Q₂), d.pairing_add_left,
          d.pairing_symm Q₂ P]
        ring)
      (fun n q₂ Q => by
        dsimp only
        rw [d.pairing_symm P (n • Q), d.pairing_zsmul_left, d.pairing_symm Q P]
        simp only [zsmul_eq_mul]; ring))

@[simp]
private theorem liftNeronTateRight_tmul
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {r : ℕ}
    (d : NeronTateHeightData W r) (q₁ q₂ : ℚ) (P Q : RationalPoints W) :
    liftNeronTateRight d q₁ P (q₂ ⊗ₜ[ℤ] Q) = (q₁ * q₂ : ℝ) * d.pairing P Q :=
  rfl

noncomputable def liftNeronTateBilin
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {r : ℕ}
    (d : NeronTateHeightData W r) :
    TensorProduct ℤ ℚ (RationalPoints W) →ₗ[ℤ]
      TensorProduct ℤ ℚ (RationalPoints W) →ₗ[ℤ] ℝ :=
  TensorProduct.lift
    (LinearMap.mk₂ ℤ
      (liftNeronTateRight d)
      (fun a b P => by
        ext q₂ Q
        simp only [LinearMap.add_apply, LinearMap.mk₂_apply, liftNeronTateRight_tmul]
        push_cast; ring)
      (fun n a P => by
        ext q₂ Q
        simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, liftNeronTateRight_tmul, zsmul_eq_mul]
        push_cast; ring)
      (fun q₁ P₁ P₂ => by
        ext q₂ Q
        simp only [LinearMap.add_apply, LinearMap.mk₂_apply, liftNeronTateRight_tmul, d.pairing_add_left]
        ring)
      (fun n q₁ P => by
        ext q₂ Q
        simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, liftNeronTateRight_tmul, d.pairing_zsmul_left, zsmul_eq_mul]
        ring))"""

def patch_bsd_resolution(text: str) -> tuple[str, bool]:
    pattern = re.compile(
        r"(?m)^private[ \t]+noncomputable[ \t]+def[ \t]+liftNeronTateBilin\b[\s\S]*?zsmul_eq_mul\];[ \t]*ring\)\)"
    )
    if not pattern.search(text):
        return text, False
    return pattern.sub(NEW_NERONTATE_BILIN_BLOCK, text, count=1), True


def main() -> int:
    parser = argparse.ArgumentParser(description="Apply Phase-4 kernel cleanups.")
    parser.add_argument("--root", type=pathlib.Path, default=pathlib.Path("."))
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--build", action="store_true")
    args = parser.parse_args()

    root = args.root.resolve()
    stamp = datetime.datetime.now().strftime("%Y%m%d_%H%M%S")
    backup_dir = root / ".audit_patch_backups" / stamp

    # 1. lakefile.toml
    lf_path = root / LAKEFILE_REL
    lf_text = lf_path.read_text(encoding="utf-8")
    lf_new, ok_lf = patch_lakefile(lf_text)
    if ok_lf:
        backup_and_write(root, LAKEFILE_REL, lf_new, backup_dir, args.dry_run)
    else:
        print("[warn] Failed to patch lakefile.toml", file=sys.stderr)

    # 2. IGMorphism.lean
    igm_path = root / IG_MORPHISM_REL
    igm_text = igm_path.read_text(encoding="utf-8")
    igm_new, ok_igm = patch_ig_morphism(igm_text)
    if ok_igm:
        backup_and_write(root, IG_MORPHISM_REL, igm_new, backup_dir, args.dry_run)
    else:
        print("[warn] Failed to patch IGMorphism.lean", file=sys.stderr)

    # 3. IGFunctor.lean
    igf_path = root / IG_FUNCTOR_REL
    igf_text = igf_path.read_text(encoding="utf-8")
    igf_new, ok_igf = patch_ig_functor(igf_text)
    if ok_igf:
        backup_and_write(root, IG_FUNCTOR_REL, igf_new, backup_dir, args.dry_run)
    else:
        print("[warn] Failed to patch IGFunctor.lean", file=sys.stderr)

    # 4. BSD_Resolution.lean
    bsd_res_path = root / BSD_RES_REL
    bsd_res_text = bsd_res_path.read_text(encoding="utf-8")
    bsd_res_new, ok_res = patch_bsd_resolution(bsd_res_text)
    if ok_res:
        backup_and_write(root, BSD_RES_REL, bsd_res_new, backup_dir, args.dry_run)
    else:
        print("[warn] Failed to patch BSD_Resolution.lean", file=sys.stderr)

    # 5. Build
    if args.build and not args.dry_run:
        print("\n[build] running `lake build Imscribing.AuditBSD`...")
        proc = subprocess.run(["lake", "build", "Imscribing.AuditBSD"], cwd=root, check=False)
        return proc.returncode

    return 0

if __name__ == "__main__":
    raise SystemExit(main())