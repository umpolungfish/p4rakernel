#!/usr/bin/env python3
"""
patch_weld.py

Installs:
  Imscribing/YangMills/WeldSpectralBlock.lean
      elementary blocking arithmetic:  Delta/(1+2*Delta/kappa) < kappa/n0(Delta) < Delta
  Imscribing/Uroboraeus/SpectralWeldIntertwiner.lean
      conditional scaffolding: the missing continuum estimate is an explicit
      hypothesis (WeldInterface.hcomp), NOT a proved theorem.

Guardrails: refuses to emit text containing `sorry`, a bare `axiom` declaration,
or any identifier from the retracted draft. Backs up every file it modifies.
"""

from __future__ import annotations

import argparse
import datetime
import difflib
import re
import subprocess
import sys
from pathlib import Path

BLOCK_REL = Path("Imscribing/YangMills/WeldSpectralBlock.lean")
INTER_REL = Path("Imscribing/Uroboraeus/SpectralWeldIntertwiner.lean")

BLOCK_MOD = "Imscribing.YangMills.WeldSpectralBlock"
INTER_MOD = "Imscribing.Uroboraeus.SpectralWeldIntertwiner"

# Identifiers invented in the retracted draft. None exist in the repo or Mathlib.
FABRICATED = (
    "KreinCarrier", "WilsonHilbertSpace", "WilsonTransfer", "WilsonDirichletForm",
    "GaugeObservable", "BlockVariance", "EP_defect_norm", "SourceOperator",
    "SIC_dual", "gaugeVacuum", "SICFramePartition",
    "fp_frame_annihilates_ep_arity3", "wilson_transfer_fp_eigenvalue",
    "sic_povvm_tight_frame_lower_bound", "clink_arity3_defect_dominance",
    "SourceOperator_eq_smul_add_nilpotent",
)

BLOCK_SRC = r'''import Mathlib

/-!
# Blocking arithmetic for the weld scale

Elementary facts about `n₀(Δ) = ⌈κ/Δ⌉ + 1` and `κ / n₀(Δ)`.
This module contains no operator theory and proves no spectral gap for any
transfer operator; a contraction estimate must be supplied by another module.
-/

namespace Uroboraeus.YangMills

noncomputable section

/-- Blocking constant `κ = 2 log(52/27)`. -/
def kappa : ℝ := 2 * Real.log (52 / 27)

theorem kappa_pos : 0 < kappa := by
  have h1 : (1 : ℝ) < 52 / 27 := by norm_num
  have h2 : 0 < Real.log (52 / 27) := Real.log_pos h1
  unfold kappa
  linarith

/-- Target contraction `q = e^{-κ}`. -/
def q4D : ℝ := Real.exp (-kappa)

theorem q4D_pos : 0 < q4D := Real.exp_pos _

theorem q4D_lt_one : q4D < 1 := by
  have h : Real.exp (-kappa) < Real.exp 0 :=
    Real.exp_lt_exp.mpr (by linarith [kappa_pos])
  simpa [q4D] using h

/-- Number of blocking steps. -/
def spectralBlockSteps (Δ : ℝ) : ℕ := Int.toNat ⌈kappa / Δ⌉ + 1

theorem spectralBlockSteps_pos (Δ : ℝ) : 0 < spectralBlockSteps Δ := by
  unfold spectralBlockSteps
  omega

/-- Per-step welded quantity. -/
def weldedGap (Δ : ℝ) : ℝ := kappa / (spectralBlockSteps Δ)

theorem spectralBlockSteps_cast (Δ : ℝ) (hΔ : 0 < Δ) :
    (spectralBlockSteps Δ : ℝ) = (⌈kappa / Δ⌉ : ℝ) + 1 := by
  have h0 : (0 : ℤ) ≤ ⌈kappa / Δ⌉ := Int.ceil_nonneg (div_pos kappa_pos hΔ).le
  have h1 : ((Int.toNat ⌈kappa / Δ⌉ : ℕ) : ℤ) = ⌈kappa / Δ⌉ := Int.toNat_of_nonneg h0
  have h2 : ((Int.toNat ⌈kappa / Δ⌉ : ℕ) : ℝ) = (⌈kappa / Δ⌉ : ℝ) := by
    rw [← Int.cast_natCast, h1]
  unfold spectralBlockSteps
  push_cast
  linarith [h2]

theorem spectralBlockSteps_bounds (Δ : ℝ) (hΔ : 0 < Δ) :
    kappa / Δ ≤ (spectralBlockSteps Δ : ℝ) - 1 ∧
    (spectralBlockSteps Δ : ℝ) - 1 < kappa / Δ + 1 := by
  have hc := spectralBlockSteps_cast Δ hΔ
  have hlo := Int.le_ceil (kappa / Δ)
  have hhi := Int.ceil_lt_add_one (kappa / Δ)
  constructor <;> linarith

theorem weldedGap_pos (Δ : ℝ) (hΔ : 0 < Δ) : 0 < weldedGap Δ :=
  div_pos kappa_pos (by exact_mod_cast spectralBlockSteps_pos Δ)

theorem weldedGap_lt_self (Δ : ℝ) (hΔ : 0 < Δ) : weldedGap Δ < Δ := by
  have hn : (0 : ℝ) < (spectralBlockSteps Δ : ℝ) := by
    exact_mod_cast spectralBlockSteps_pos Δ
  have hlo := (spectralBlockSteps_bounds Δ hΔ).1
  have hΔ' : Δ ≠ 0 := ne_of_gt hΔ
  have hcancel : kappa / Δ * Δ = kappa := by field_simp
  have hmul : kappa ≤ Δ * ((spectralBlockSteps Δ : ℝ) - 1) := by
    have h := mul_le_mul_of_nonneg_left hlo hΔ.le
    rw [mul_comm Δ (kappa / Δ), hcancel] at h
    exact h
  show kappa / (spectralBlockSteps Δ : ℝ) < Δ
  rw [div_lt_iff₀ hn]
  nlinarith [hmul, hΔ]

theorem weldedGap_gt_bound (Δ : ℝ) (hΔ : 0 < Δ) :
    Δ / (1 + 2 * Δ / kappa) < weldedGap Δ := by
  have hκ := kappa_pos
  have hκ' : kappa ≠ 0 := ne_of_gt hκ
  have hΔ' : Δ ≠ 0 := ne_of_gt hΔ
  have hn : (0 : ℝ) < (spectralBlockSteps Δ : ℝ) := by
    exact_mod_cast spectralBlockSteps_pos Δ
  have hhi := (spectralBlockSteps_bounds Δ hΔ).2
  have hD : (0 : ℝ) < 1 + 2 * Δ / kappa := by positivity
  have hcancel : kappa / Δ * Δ = kappa := by field_simp
  have hexpand : kappa * (1 + 2 * Δ / kappa) = kappa + 2 * Δ := by
    field_simp <;> ring
  have hhi' : (spectralBlockSteps Δ : ℝ) < kappa / Δ + 2 := by linarith
  have hkey : Δ * (spectralBlockSteps Δ : ℝ) < kappa + 2 * Δ := by
    have h := mul_lt_mul_of_pos_right hhi' hΔ
    nlinarith [h, hcancel]
  show Δ / (1 + 2 * Δ / kappa) < kappa / (spectralBlockSteps Δ : ℝ)
  rw [div_lt_iff₀ hD, div_mul_eq_mul_div, lt_div_iff₀ hn, hexpand]
  exact hkey

end

end Uroboraeus.YangMills

#print axioms Uroboraeus.YangMills.kappa_pos
#print axioms Uroboraeus.YangMills.q4D_pos
#print axioms Uroboraeus.YangMills.q4D_lt_one
#print axioms Uroboraeus.YangMills.spectralBlockSteps_pos
#print axioms Uroboraeus.YangMills.spectralBlockSteps_cast
#print axioms Uroboraeus.YangMills.spectralBlockSteps_bounds
#print axioms Uroboraeus.YangMills.weldedGap_pos
#print axioms Uroboraeus.YangMills.weldedGap_lt_self
#print axioms Uroboraeus.YangMills.weldedGap_gt_bound
'''

INTER_SRC = r'''import Mathlib

/-!
# The spectral-weld interface (conditional scaffolding)

This module constructs **no** spectral weld for the Wilson transfer operator and
proves **no** mass gap.

`WeldInterface` records, as explicit hypotheses, the estimate identified as
outstanding in `YMMASSGAPPER.md` §26–27 (eq. (50)/(78)/(89)). The theorems proved
here are the elementary scalar consequences of those hypotheses. Producing a
`WeldInterface` for the actual Wilson block kernel — uniformly in the cutoff and
volume — is the open problem. Nothing in this file supplies it.
-/

namespace Uroboraeus.YangMills

noncomputable section

/-- Lattice regulator data. `s2` is the least weld coercivity `s_η(a)^2`
(in lattice units), `α` the block-influence norm. -/
structure Regulator where
  a  : ℝ
  g₀ : ℝ
  Λ  : ℝ
  s2 : ℝ
  α  : ℝ
  ha  : 0 < a
  hg₀ : 0 < g₀
  hΛ  : 0 < Λ

/-- RG normalization of the weld scale, `YMMASSGAPPER` (62). -/
def RGNorm (r : Regulator) (c : ℝ) : Prop :=
  r.s2 = 2 * r.a * c * r.Λ / r.g₀ ^ 2

/-- Under the RG normalization the electric prefactor times the weld coercivity
is the cutoff-independent energy `c · Λ`. Pure algebra. -/
theorem weld_energy_eq (r : Regulator) (c : ℝ) (h : RGNorm r c) :
    r.g₀ ^ 2 / (2 * r.a) * r.s2 = c * r.Λ := by
  have hg0 : r.g₀ ≠ 0 := ne_of_gt r.hg₀
  have ha0 : r.a ≠ 0 := ne_of_gt r.ha
  have hg2 : r.g₀ ^ 2 ≠ 0 := pow_ne_zero 2 hg0
  have ha2 : (2 : ℝ) * r.a ≠ 0 := mul_ne_zero (by norm_num) ha0
  have hden : (2 : ℝ) * r.a * r.g₀ ^ 2 ≠ 0 := mul_ne_zero ha2 hg2
  rw [h, div_mul_div_comm,
    show r.g₀ ^ 2 * (2 * r.a * c * r.Λ) = (c * r.Λ) * (2 * r.a * r.g₀ ^ 2) by ring,
    mul_div_assoc, div_self hden, mul_one]

/-- **The unproved interface.** `hcomp` is the welded block-composition estimate
(50); `hα` is the Dobrushin contraction (43). Both are hypotheses here. -/
structure WeldInterface (r : Regulator) where
  Δ    : ℝ
  hcomp : r.g₀ ^ 2 / (2 * r.a) * r.s2 * (1 - r.α) ≤ Δ
  hα   : r.α < 1

/-- Conditional form of (66): *if* the interface holds with the RG normalization,
the regulator gap is bounded below by `c · Λ · (1 − α)`. -/
theorem conditional_gap_bound (r : Regulator) (c : ℝ)
    (h : RGNorm r c) (w : WeldInterface r) :
    c * r.Λ * (1 - r.α) ≤ w.Δ := by
  have e := weld_energy_eq r c h
  have hc := w.hcomp
  rw [e] at hc
  exact hc

/-- Conditional positivity. The content is entirely in `WeldInterface`. -/
theorem conditional_gap_pos (r : Regulator) (c : ℝ) (hc : 0 < c)
    (h : RGNorm r c) (w : WeldInterface r) : 0 < w.Δ := by
  have h1 : (0 : ℝ) < 1 - r.α := by linarith [w.hα]
  have h2 : 0 < c * r.Λ * (1 - r.α) := mul_pos (mul_pos hc r.hΛ) h1
  linarith [conditional_gap_bound r c h w]

end

end Uroboraeus.YangMills

#print axioms Uroboraeus.YangMills.weld_energy_eq
#print axioms Uroboraeus.YangMills.conditional_gap_bound
#print axioms Uroboraeus.YangMills.conditional_gap_pos
'''

# Surgical replacement: from `theorem weld_energy_eq` to the next column-0 line.
ENERGY_RE = re.compile(r"^theorem\s+weld_energy_eq\b.*?(?=^\S)", re.DOTALL | re.MULTILINE)

ENERGY_NEW = r'''theorem weld_energy_eq (r : Regulator) (c : ℝ) (h : RGNorm r c) :
    r.g₀ ^ 2 / (2 * r.a) * r.s2 = c * r.Λ := by
  have hg0 : r.g₀ ≠ 0 := ne_of_gt r.hg₀
  have ha0 : r.a ≠ 0 := ne_of_gt r.ha
  have hg2 : r.g₀ ^ 2 ≠ 0 := pow_ne_zero 2 hg0
  have ha2 : (2 : ℝ) * r.a ≠ 0 := mul_ne_zero (by norm_num) ha0
  have hden : (2 : ℝ) * r.a * r.g₀ ^ 2 ≠ 0 := mul_ne_zero ha2 hg2
  rw [h, div_mul_div_comm,
    show r.g₀ ^ 2 * (2 * r.a * c * r.Λ) = (c * r.Λ) * (2 * r.a * r.g₀ ^ 2) by ring,
    mul_div_assoc, div_self hden, mul_one]

'''


class Refuse(Exception):
    """Raised instead of emitting content that would masquerade as a proof."""


def guard(text: str, label: str) -> None:
    if re.search(r"\bsorry\b", text):
        raise Refuse(f"{label}: contains `sorry`; refusing to write.")
    if re.search(r"(?m)^\s*axiom\s+", text):
        raise Refuse(f"{label}: declares an `axiom`; refusing to write.")
    hits = [name for name in FABRICATED if name in text]
    if hits:
        raise Refuse(f"{label}: fabricated identifiers {hits}; refusing to write.")


def backup(path: Path) -> Path:
    stamp = datetime.datetime.now().strftime("%Y%m%d-%H%M%S")
    dest = path.with_suffix(path.suffix + f".bak-{stamp}")
    dest.write_bytes(path.read_bytes())
    return dest


def show_diff(old: str, new: str, path: Path) -> None:
    sys.stdout.writelines(difflib.unified_diff(
        old.splitlines(keepends=True), new.splitlines(keepends=True),
        fromfile=f"{path} (current)", tofile=f"{path} (patched)"))


def install(root: Path, rel: Path, src: str, args) -> str:
    path = root / rel
    guard(src, str(rel))
    old = path.read_text(encoding="utf-8") if path.exists() else None

    if old == src:
        return "unchanged"

    if old is not None:
        bad = [n for n in FABRICATED if n in old]
        has_sorry = re.search(r"\bsorry\b", old) is not None
        if bad or has_sorry:
            reason = f"fabricated={bad}" if bad else "contains sorry"
            print(f"  ! {rel}: retracting draft content ({reason})")
        elif not args.force:
            raise Refuse(
                f"{rel}: existing content is neither the known draft nor the target.\n"
                f"    Inspect it, or re-run with --force to overwrite (backup is kept).")

    new = src
    if args.diff and old is not None:
        show_diff(old, new, path)

    if args.dry_run:
        return "would write"

    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        b = backup(path)
        print(f"  backup: {b.relative_to(root)}")
    path.write_text(new, encoding="utf-8")
    return "written"


def repair_energy(root: Path, args) -> str:
    """If the scaffolding is already present, replace only weld_energy_eq."""
    path = root / INTER_REL
    if not path.exists():
        return "absent"
    old = path.read_text(encoding="utf-8")
    if ENERGY_NEW.strip() in old:
        return "already patched"
    if not ENERGY_RE.search(old):
        return "no match"
    new = ENERGY_RE.sub(lambda _: ENERGY_NEW, old, count=1)
    guard(new, str(INTER_REL))
    if args.diff:
        show_diff(old, new, path)
    if args.dry_run:
        return "would patch weld_energy_eq"
    print(f"  backup: {backup(path).relative_to(root)}")
    path.write_text(new, encoding="utf-8")
    return "patched weld_energy_eq"


def build(root: Path, modules: list[str]) -> int:
    for mod in modules:
        print(f"\n$ lake build {mod}")
        try:
            rc = subprocess.run(["lake", "build", mod], cwd=root).returncode
        except FileNotFoundError:
            print("error: `lake` not found on PATH", file=sys.stderr)
            return 127
        if rc != 0:
            print(f"error: build failed for {mod} (exit {rc})", file=sys.stderr)
            return rc
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", type=Path, default=Path("."),
                    help="lake project root (default: cwd)")
    ap.add_argument("--targets", choices=["inter", "block", "both"], default="inter")
    ap.add_argument("--repair-only", action="store_true",
                    help="only rewrite weld_energy_eq; do not reinstall files")
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--diff", action="store_true", help="print unified diffs")
    ap.add_argument("--force", action="store_true", help="overwrite unknown content")
    ap.add_argument("--build", action="store_true", help="run lake build afterwards")
    args = ap.parse_args()

    root = args.root.resolve()
    if not ((root / "lakefile.lean").exists() or (root / "lakefile.toml").exists()):
        print(f"warning: no lakefile in {root}; continuing anyway", file=sys.stderr)

    print(f"root: {root}")
    todo: list[tuple[Path, str]] = []
    if args.targets in ("block", "both"):
        todo.append((BLOCK_REL, BLOCK_SRC))
    if args.targets in ("inter", "both"):
        todo.append((INTER_REL, INTER_SRC))
    # The intertwiner imports the blocking module; install it if absent.
    if (INTER_REL, INTER_SRC) in todo and not (root / BLOCK_REL).exists():
        print("  note: WeldSpectralBlock.lean missing; adding it")
        todo.insert(0, (BLOCK_REL, BLOCK_SRC))

    try:
        if args.repair_only:
            print(f"  {INTER_REL}: {repair_energy(root, args)}")
        else:
            for rel, src in todo:
                print(f"  {rel}: {install(root, rel, src, args)}")
    except Refuse as exc:
        print(f"\nREFUSED: {exc}", file=sys.stderr)
        return 2

    if args.build and not args.dry_run:
        mods = []
        if (root / BLOCK_REL).exists():
            mods.append(BLOCK_MOD)
        if any(rel == INTER_REL for rel, _ in todo) or args.repair_only:
            mods.append(INTER_MOD)
        rc = build(root, mods)
        if rc != 0:
            return rc

    print("\nInstalled status:")
    print("  WeldSpectralBlock       : proved ceiling arithmetic,")
    print("                            Δ/(1+2Δ/κ) < κ/n₀(Δ) < Δ. No operator theory.")
    print("  SpectralWeldIntertwiner : conditional only. WeldInterface.hcomp IS the")
    print("                            missing estimate (50); it is a hypothesis.")
    print("  Neither module proves the Yang–Mills mass gap.")
    return 0


if __name__ == "__main__":
    sys.exit(main())