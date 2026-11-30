#!/usr/bin/env python3
from __future__ import annotations

import os
import re
import subprocess
import sys
from collections import deque
from pathlib import Path

ROOT = Path.cwd()
PARENT = ROOT.parent
STAGE1_BIN = PARENT / "build" / "stage1" / "bin"
SCRATCH_A = ROOT / "Imscribing" / "Scratch" / "ProverScratch.lean"
SCRATCH_B = ROOT / "Imscribing" / "Scratch" / "ProverScratchB.lean"
CLAY_FILE = ROOT / "Imscribing" / "Millennium" / "Clay_WitnessedClosure.lean"
AG_FILE = ROOT / "Imscribing" / "Millennium" / "TrilatticeBSDArithmeticGeometry.lean"
REPORT_MD = ROOT / "COMPLETE_BSD_STATUS.md"

ALL_BSD_TARGETS = [
    "Imscribing.Millennium.BSD",
    "Imscribing.Millennium.BSD_Resolution",
    "Imscribing.Millennium.BSD_Witness",
    "Imscribing.Millennium.BSD_Complete_Witness",
    "Imscribing.Millennium.BSD_MathBridge",
    "Imscribing.Millennium.BSD_GateInhabitants",
    "Imscribing.Millennium.BSD_ABC_ThetaBridge",
    "Imscribing.Millennium.Clay_WitnessedClosure",
    "Imscribing.Millennium.TrilatticeBSD",
    "Imscribing.Millennium.TrilatticeBSDArithmetic",
    "Imscribing.Millennium.TrilatticeBSDCoreProofs",
    "Imscribing.Millennium.TrilatticeBSD11a1Fourier",
    "Imscribing.Millennium.TrilatticeBSD11a1Analytic",
    "Imscribing.Millennium.TrilatticeBSD11a1Global",
    "Imscribing.Millennium.TrilatticeBSDResolution",
    "Imscribing.Millennium.TrilatticeBSDUnconditional",
    "Imscribing.Millennium.TrilatticeBSDLeadingTerm",
    "Imscribing.Millennium.TrilatticeBSDArithmeticGeometry",
    "Imscribing.MillenniumParaconsistent.ParaconsistentBSD",
    "Imscribing.Primitives.BSD_2adic",
]

RANK_BRIDGE_SCRATCH = r'''import Imscribing.Millennium.BSD
import Imscribing.Millennium.TrilatticeBSDCoreProofs
import Imscribing.Millennium.TrilatticeBSDResolution

noncomputable section

namespace ScratchRankBridge

open Imscribing.Millennium.TrilatticeBSD
open Imscribing.Millennium.TrilatticeBSD.Resolution

def torsionSubgroup_fintype
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    Fintype (Millennium.BSD.TorsionSubgroup W) :=
  @Fintype.ofFinite _ (ellipticTorsionSubgroup_finite W)

private noncomputable def liftNeronTateBilin
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {r : ℕ}
    (d : NeronTateHeightData W r) :
    TensorProduct ℤ ℚ (RationalPoints W) →ₗ[ℤ]
      TensorProduct ℤ ℚ (RationalPoints W) →ₗ[ℤ] ℝ :=
  TensorProduct.lift
    (LinearMap.mk₂ ℤ
      (fun (q₁ : ℚ) (P : RationalPoints W) =>
        TensorProduct.lift
          (LinearMap.mk₂ ℤ
            (fun (q₂ : ℚ) (Q : RationalPoints W) => (q₁ * q₂ : ℝ) * d.pairing P Q)
            (fun a b Q => by push_cast; ring)
            (fun n a Q => by
              change (((n : ℤ) • a : ℚ) : ℝ) * _ = _
              rw [zsmul_eq_mul]; push_cast; ring)
            (fun q₂ Q₁ Q₂ => by
              rw [d.pairing_symm Q₁, d.pairing_symm (Q₁ + Q₂), d.pairing_add_left,
                d.pairing_symm Q₂]; ring)
            (fun n q₂ Q => by
              rw [d.pairing_symm, d.pairing_zsmul_left, d.pairing_symm]
              simp [zsmul_eq_mul]; ring)))
      (fun a b P => by
        ext q₂ Q
        simp [LinearMap.mk₂_apply]
        push_cast; ring)
      (fun n a P => by
        ext q₂ Q
        simp [LinearMap.mk₂_apply, zsmul_eq_mul]; push_cast; ring)
      (fun q₁ P₁ P₂ => by
        ext q₂ Q
        simp [LinearMap.mk₂_apply, d.pairing_add_left]; ring)
      (fun n q₁ P => by
        ext q₂ Q
        simp [LinearMap.mk₂_apply, d.pairing_zsmul_left, zsmul_eq_mul]; ring))

private theorem liftNeronTateBilin_tmul
    {W : WeierstrassCurve ℚ} [W.IsElliptic] {r : ℕ}
    (d : NeronTateHeightData W r) (q₁ q₂ : ℚ) (P Q : RationalPoints W) :
    liftNeronTateBilin d (q₁ ⊗ₜ[ℤ] P) (q₂ ⊗ₜ[ℤ] Q) = (q₁ * q₂ : ℝ) * d.pairing P Q := by
  simp [liftNeronTateBilin]

theorem ellipticRank_eq_of_neronTateHeightData
    (W : WeierstrassCurve ℚ) [W.IsElliptic] {r : ℕ}
    (d : NeronTateHeightData W r) :
    Millennium.BSD.ellipticRank W = r := by
  let M := TensorProduct ℤ ℚ (RationalPoints W)
  let Φ : (Fin r → ℚ) →ₗ[ℚ] M :=
    { toFun := fun v => ∑ i : Fin r, (v i) ⊗ₜ[ℤ] d.freeBasis i
      map_add' := fun u v => by
        simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp [Finset.smul_sum, TensorProduct.smul_tmul'] }
  have hInj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    let x : Fin r → ℝ := fun i => (v i : ℝ)
    have hx : x ≠ 0 := fun hx0 => hne (funext fun i => Rat.cast_injective (congrFun hx0 i))
    have hPos : 0 < star x ⬝ᵥ d.gramMatrix.mulVec x := d.gram_posDef.dotProduct_mulVec_pos hx
    have hEval : liftNeronTateBilin d (Φ v) (Φ v) = star x ⬝ᵥ d.gramMatrix.mulVec x := by
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, map_sum, LinearMap.sum_apply,
        liftNeronTateBilin_tmul, star_trivial, dotProduct, Matrix.mulVec,
        NeronTateHeightData.gramMatrix, Matrix.of_apply, x]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hv, map_zero, LinearMap.zero_apply] at hEval
    linarith
  have hSurj : Function.Surjective Φ := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero Φ⟩
    | add x y hx hy =>
      rcases hx with ⟨u, rfl⟩
      rcases hy with ⟨v, rfl⟩
      exact ⟨u + v, map_add Φ u v⟩
    | tmul q P =>
      obtain ⟨c, hc⟩ := d.basis_generates_quotient P
      obtain ⟨m, hm_pos, hm_zero⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hc
      have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have hTorsZero : (q / m) ⊗ₜ[ℤ] (m • (P - ∑ i : Fin r, c i • d.freeBasis i)) = 0 := by
        rw [hm_zero, TensorProduct.tmul_zero]
      have hSubZero : q ⊗ₜ[ℤ] (P - ∑ i : Fin r, c i • d.freeBasis i) = 0 := by
        have hq : ((m : ℤ) • (q / m) : ℚ) = q := by
          rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hm_ne]
        calc
          q ⊗ₜ[ℤ] (P - ∑ i : Fin r, c i • d.freeBasis i)
              = ((m : ℤ) • (q / m)) ⊗ₜ[ℤ] (P - ∑ i : Fin r, c i • d.freeBasis i) := by rw [hq]
          _ = (q / m) ⊗ₜ[ℤ] ((m : ℤ) • (P - ∑ i : Fin r, c i • d.freeBasis i)) :=
                TensorProduct.smul_tmul _ _ _
          _ = (q / m) ⊗ₜ[ℤ] (m • (P - ∑ i : Fin r, c i • d.freeBasis i)) := by
                rw [natCast_zsmul]
          _ = 0 := hTorsZero
      have hEq : q ⊗ₜ[ℤ] P = q ⊗ₜ[ℤ] (∑ i : Fin r, c i • d.freeBasis i) := by
        rw [← sub_eq_zero, ← TensorProduct.tmul_sub]
        exact hSubZero
      refine ⟨fun i => q * (c i : ℚ), ?_⟩
      rw [hEq, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (q * (c i : ℚ)) ⊗ₜ[ℤ] d.freeBasis i = q ⊗ₜ[ℤ] (c i • d.freeBasis i)
      rw [← smul_eq_mul, mul_comm, ← smul_eq_mul, ← zsmul_eq_mul, TensorProduct.smul_tmul]
  have e : (Fin r → ℚ) ≃ₗ[ℚ] M := LinearEquiv.ofBijective Φ ⟨hInj, hSurj⟩
  unfold Millennium.BSD.ellipticRank Millennium.BSD.MordellWeilGroup
  rw [← e.finrank_eq, Module.finrank_fin_fun]

theorem bsd_closure_arithmeticRank_eq_ellipticRank
    (W : WeierstrassCurve ℚ) [W.IsElliptic] (c : BSDResolutionClosure W) :
    c.arithmeticRank = Millennium.BSD.ellipticRank W :=
  (ellipticRank_eq_of_neronTateHeightData W c.witness.invariants.heightData).symm

#print axioms torsionSubgroup_fintype
#print axioms ellipticRank_eq_of_neronTateHeightData
#print axioms bsd_closure_arithmeticRank_eq_ellipticRank

end ScratchRankBridge
'''

AXIOM_CHECKS_MAIN = r'''import Imscribing.Millennium.BSD_Resolution
import Imscribing.Millennium.TrilatticeBSD11a1Global
import Imscribing.Millennium.TrilatticeBSDArithmeticGeometry

#print axioms Imscribing.Millennium.BSDResolution.bsd_master_closure
#print axioms Imscribing.Millennium.BSDResolution.bsd_rank_equals_ord_vanishing_of_witness
#print axioms Imscribing.Millennium.BSDResolution.bsd_leading_coefficient_identity
#print axioms Imscribing.Millennium.ClayWitnessedClosure.bsd_witnessed_closure
#print axioms Imscribing.Millennium.ClayWitnessedClosure.hodge_witnessed_closure
#print axioms Imscribing.Millennium.ClayWitnessedClosure.clay_status
#print axioms Imscribing.Millennium.TrilatticeBSD.W11a1_bsd_closure_from_kernel
#print axioms Imscribing.Millennium.TrilatticeBSD.W11a1_bsd_closure_on_globalMinimal
#print axioms Imscribing.Millennium.TrilatticeBSD.BSDGeometricReentrantData.toBSDReentrantData
#print axioms Imscribing.Millennium.TrilatticeBSD.BSDGeometricReentrantData.bsdRankCertificate
#print axioms Imscribing.Millennium.TrilatticeBSD.BSDGeometricReentrantData.tateShafarevich_finite
#print axioms Millennium.BSD.bsd_certificate
#print axioms Millennium.BSD.mordell_weil
#print axioms Millennium.BSD.mazur_torsion

#check @Imscribing.Millennium.BSDResolution.bsd_master_closure
#check @Imscribing.Millennium.TrilatticeBSD.W11a1_bsd_closure_from_kernel
#check @Imscribing.Millennium.TrilatticeBSD.W11a1_bsd_closure_on_globalMinimal
#check @Imscribing.Millennium.TrilatticeBSD.BSDReentrantConjecture
'''

AXIOM_CHECKS_CORE = r'''import Imscribing.Millennium.TrilatticeBSDCoreProofs

#print axioms Imscribing.Millennium.TrilatticeBSD.ellipticTorsionSubgroup_finite
#print axioms Imscribing.Millennium.TrilatticeBSD.mordellWeil_fg_of_weak
#print axioms Imscribing.Millennium.TrilatticeBSD.unconditionalBSDResolutionClosure_of_tower
#print axioms Imscribing.Millennium.TrilatticeBSD.W11a1_bsd_closure_reduced

#check @Imscribing.Millennium.TrilatticeBSD.ellipticTorsionSubgroup_finite
#check @Imscribing.Millennium.TrilatticeBSD.mordellWeil_fg_of_weak
#check @Imscribing.Millennium.TrilatticeBSD.unconditionalBSDResolutionClosure_of_tower
#check @Imscribing.Millennium.TrilatticeBSD.W11a1_bsd_closure_reduced
'''

CLAY_PROBE_CONJUNCTS = r'''import Imscribing.Millennium.Clay_WitnessedClosure

open Imscribing.Millennium.ClayWitnessedClosure
open Millennium.UniverseRulesets

set_option maxHeartbeats 1600000 in
example : ruleset_chirality_first.operadLayer bsd = .idempotent_terminal := by decide
set_option maxHeartbeats 1600000 in
example : ruleset_scope_universe.operadLayer bsd = .idempotent_terminal := by decide
set_option maxHeartbeats 1600000 in
example : ruleset_kinetics_trap.operadLayer bsd = .idempotent_terminal := by decide
set_option maxHeartbeats 1600000 in
example : ruleset_absorption_chirality_first.operadLayer bsd = .idempotent_terminal := by decide
set_option maxHeartbeats 1600000 in
example : ruleset_absorption_scope_empire.operadLayer bsd = .idempotent_terminal := by decide
set_option maxHeartbeats 1600000 in
example : tCeilingConsistent bsd = true := by decide
'''


def build_env() -> dict[str, str]:
    env = os.environ.copy()
    if STAGE1_BIN.is_dir():
        env["PATH"] = f"{STAGE1_BIN}:{env.get('PATH', '')}"
    return env


def run_lake(cmd: list[str], timeout_s: int, env: dict[str, str]) -> tuple[int, str]:
    print(f"+ ({timeout_s}s max) {' '.join(cmd)}", flush=True)
    try:
        res = subprocess.run(cmd, cwd=str(ROOT), env=env, capture_output=True, timeout=timeout_s)
        out = (res.stdout.decode("utf-8", errors="replace") + "\n" + res.stderr.decode("utf-8", errors="replace")).strip()
        return res.returncode, out
    except subprocess.TimeoutExpired as exc:
        out_b = exc.stdout if isinstance(exc.stdout, bytes) else (exc.stdout or "").encode("utf-8")
        err_b = exc.stderr if isinstance(exc.stderr, bytes) else (exc.stderr or "").encode("utf-8")
        out = (out_b.decode("utf-8", errors="replace") + "\n" + err_b.decode("utf-8", errors="replace")).strip()
        return 124, f"[TIMEOUT after {timeout_s}s]\n{out}"


def patch_arithmetic_geometry_bridges(env: dict[str, str]) -> tuple[bool, str]:
    orig = AG_FILE.read_text(encoding="utf-8")
    if "def toBSDReentrantData" in orig:
        rc, out = run_lake(["lake", "build", "Imscribing.Millennium.TrilatticeBSDArithmeticGeometry"], 120, env)
        return rc == 0, f"Already present; lake build exit={rc}\n{out}"

    bridge = """
namespace BSDGeometricReentrantData

/-- Convert a geometric re-entry datum into the repository's `BSDReentrantData` interface. -/
def toBSDReentrantData
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : BSDGeometricReentrantData W Place Global Local Coeff) :
    BSDReentrantData W where
  arithmetic := D.arithmetic.toBSDArithmeticFactors
  analytic := D.analytic
  rank_identity := D.rank_identity
  leading_coefficient_identity := D.leading_coefficient_identity

/-- Extract `Millennium.BSD.BSDRankCertificate W` directly from the geometric re-entry datum. -/
theorem bsdRankCertificate
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : BSDGeometricReentrantData W Place Global Local Coeff) :
    Millennium.BSD.BSDRankCertificate W :=
  D.rank_identity

/-- Extract `Finite (Millennium.BSD.TateShafarevich W)` from the geometric re-entry datum. -/
theorem tateShafarevich_finite
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    {Place : Type u} {Global : Type v} [AddCommGroup Global]
    {Local : Place → Type w} [∀ v, AddCommGroup (Local v)]
    {Coeff : Type z} [AddCommGroup Coeff]
    (D : BSDGeometricReentrantData W Place Global Local Coeff) :
    Finite (Millennium.BSD.TateShafarevich W) :=
  D.arithmetic.sha.tateShafarevich_finite

end BSDGeometricReentrantData

end Imscribing.Millennium.TrilatticeBSD
"""
    anchor = "end Imscribing.Millennium.TrilatticeBSD"
    assert anchor in orig, "Missing end namespace in TrilatticeBSDArithmeticGeometry.lean"
    idx = orig.rfind(anchor)
    AG_FILE.write_text(orig[:idx] + bridge, encoding="utf-8")
    rc, out = run_lake(["lake", "build", "Imscribing.Millennium.TrilatticeBSDArithmeticGeometry"], 120, env)
    if rc != 0:
        AG_FILE.write_text(orig, encoding="utf-8")
        return False, f"Rolled back (exit={rc}):\n{out}"
    return True, f"Added BSDGeometricReentrantData bridges and built cleanly (exit=0)."


def try_clear_clay_native_decide(env: dict[str, str]) -> tuple[bool, str]:
    orig = CLAY_FILE.read_text(encoding="utf-8")
    old_bsd = """theorem bsd_witnessed_closure :
    ruleset_chirality_first.operadLayer bsd = .idempotent_terminal ∧
    ruleset_scope_universe.operadLayer bsd = .idempotent_terminal ∧
    ruleset_kinetics_trap.operadLayer bsd = .idempotent_terminal ∧
    ruleset_absorption_chirality_first.operadLayer bsd = .idempotent_terminal ∧
    ruleset_absorption_scope_empire.operadLayer bsd = .idempotent_terminal ∧
    tCeilingConsistent bsd = true := by native_decide"""

    old_hodge = """theorem hodge_witnessed_closure :
    ruleset_scope_universe.operadLayer hodge = .idempotent_terminal ∧
    ruleset_kinetics_trap.operadLayer hodge = .idempotent_terminal ∧
    ruleset_stoichiometry_universe.operadLayer hodge = .idempotent_terminal ∧
    ruleset_absorption_scope_empire.operadLayer hodge = .idempotent_terminal ∧
    ruleset_absorption_topology_seal.operadLayer hodge = .idempotent_terminal ∧
    tCeilingConsistent hodge = true := by native_decide"""

    if old_bsd not in orig and old_hodge not in orig:
        rc, out = run_lake(["lake", "build", "Imscribing.Millennium.Clay_WitnessedClosure"], 90, env)
        return "native_decide" not in orig and rc == 0, f"Already modified; build={rc}\n{out}"

    new_bsd = old_bsd.replace("theorem bsd_witnessed_closure :", "set_option maxHeartbeats 1600000 in\ntheorem bsd_witnessed_closure :").replace(
        ":= by native_decide",
        ":= by\n  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩",
    )
    new_hodge = old_hodge.replace("theorem hodge_witnessed_closure :", "set_option maxHeartbeats 1600000 in\ntheorem hodge_witnessed_closure :").replace(
        ":= by native_decide",
        ":= by\n  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩",
    )
    candidate = orig.replace(old_bsd, new_bsd).replace(old_hodge, new_hodge)
    CLAY_FILE.write_text(candidate, encoding="utf-8")
    rc, out = run_lake(["lake", "build", "Imscribing.Millennium.Clay_WitnessedClosure"], 90, env)
    if rc == 0:
        return True, "Replaced native_decide in bsd_witnessed_closure and hodge_witnessed_closure with kernel decide (exit=0)."

    CLAY_FILE.write_text(orig, encoding="utf-8")
    return False, f"Rolled back Clay_WitnessedClosure.lean (exit={rc}):\n{out}"


def run_scratch_build(path: Path, content: str, target: str, timeout_s: int, env: dict[str, str]) -> tuple[int, str]:
    existed = path.exists()
    orig = path.read_text(encoding="utf-8") if existed else None
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")
        return run_lake(["lake", "build", target], timeout_s, env)
    finally:
        if existed and orig is not None:
            path.write_text(orig, encoding="utf-8")
        elif not existed:
            path.unlink(missing_ok=True)


def strip_comments(text: str) -> str:
    no_block = re.sub(r"/-.*?-/", lambda m: "\n" * m.group(0).count("\n"), text, flags=re.S)
    return "\n".join(line.split("--", 1)[0] for line in no_block.splitlines())


def collect_closure_audit() -> tuple[list[str], dict[str, list[str]]]:
    seeds = [
        "Imscribing.Millennium.BSD_Resolution",
        "Imscribing.Millennium.TrilatticeBSD11a1Global",
        "Imscribing.Millennium.TrilatticeBSDCoreProofs",
        "Imscribing.Millennium.TrilatticeBSDLeadingTerm",
        "Imscribing.Millennium.TrilatticeBSDArithmeticGeometry",
    ]
    visited, q = set(), deque(seeds)
    files: list[tuple[str, Path]] = []
    while q:
        mod = q.popleft()
        if mod in visited:
            continue
        visited.add(mod)
        p = ROOT / (mod.replace(".", "/") + ".lean")
        if not p.exists():
            continue
        files.append((mod, p))
        code = strip_comments(p.read_text(encoding="utf-8", errors="replace"))
        for m in re.finditer(r"^\s*import\s+(Imscribing\.\S+)", code, flags=re.M):
            q.append(m.group(1))

    pats = {
        "csimp/implemented_by": re.compile(r"@\[[^\]]*\b(csimp|implemented_by)\b[^\]]*\]"),
        "axiom/opaque": re.compile(r"^\s*(?:(?:private|protected|noncomputable|unsafe)\s+)*(axiom|opaque)\b"),
        "sorry/admit": re.compile(r"\b(sorry|admit)\b"),
        "native_decide": re.compile(r"\bnative_decide\b"),
    }
    hits: dict[str, list[str]] = {k: [] for k in pats}
    for _, p in sorted(files):
        rel = str(p.relative_to(ROOT))
        raw_lines = p.read_text(encoding="utf-8", errors="replace").splitlines()
        code_lines = strip_comments("\n".join(raw_lines)).splitlines()
        for i, cline in enumerate(code_lines, 1):
            for k, pat in pats.items():
                if pat.search(cline):
                    hits[k].append(f"{rel}:{i}: {raw_lines[i-1].strip()}")
    return [m for m, _ in sorted(files)], hits


def dump_matching_slices(rel: str, keywords: tuple[str, ...], before: int = 2, after: int = 28) -> str:
    p = ROOT / rel
    if not p.exists():
        return f"=== {rel} (MISSING) ==="
    lines = p.read_text(encoding="utf-8").splitlines()
    out = [f"=== {rel} ({len(lines)} lines) ==="]
    if len(lines) <= 260:
        out.extend(f"{i:4d}: {l}" for i, l in enumerate(lines, 1))
        return "\n".join(out)
    shown: set[int] = set()
    for i, line in enumerate(lines, 1):
        if any(k in line for k in keywords):
            lo, hi = max(1, i - before), min(len(lines), i + after)
            out.append(f"-- lines {lo}-{hi} --")
            for j in range(lo, hi + 1):
                if j not in shown:
                    out.append(f"{j:4d}: {lines[j-1]}")
                    shown.add(j)
    return "\n".join(out)


def main() -> int:
    env = build_env()

    ag_ok, ag_msg = patch_arithmetic_geometry_bridges(env)
    clay_ok, clay_msg = try_clear_clay_native_decide(env)

    clay_probe_msg = ""
    if not clay_ok:
        rc_p, out_p = run_scratch_build(SCRATCH_A, CLAY_PROBE_CONJUNCTS, "Imscribing.Scratch.ProverScratch", 60, env)
        clay_probe_msg = f"Clay individual conjunct decide probe (exit={rc_p}):\n{out_p}"

    rc_all, out_all = run_lake(["lake", "build", *ALL_BSD_TARGETS], 240, env)
    rc_ax_main, out_ax_main = run_scratch_build(SCRATCH_A, AXIOM_CHECKS_MAIN, "Imscribing.Scratch.ProverScratch", 120, env)
    rc_ax_core, out_ax_core = run_scratch_build(SCRATCH_A, AXIOM_CHECKS_CORE, "Imscribing.Scratch.ProverScratch", 120, env)
    rc_rb, out_rb = run_scratch_build(SCRATCH_B, RANK_BRIDGE_SCRATCH, "Imscribing.Scratch.ProverScratchB", 120, env)

    mods, hits = collect_closure_audit()

    slices = [
        dump_matching_slices("Imscribing/Millennium/UniverseRulesets.lean", ("structure Ruleset", "def gate", "def operadLayer", "def tCanonical", "def ruleset_kinetics_trap", "def ruleset_triple_criticality", "def ruleset_stoichiometry_universe"), 2, 24),
        dump_matching_slices("Imscribing/Millennium/ClayCanonicalTuples.lean", ("def birchSwinnertonDyer", "def hodgeConjecture"), 1, 20),
        dump_matching_slices("Imscribing/Millennium/TrilatticeBSDResolution.lean", ("structure", "def ", "theorem ")),
        dump_matching_slices("Imscribing/Millennium/TrilatticeBSDUnconditional.lean", ("structure", "def ", "theorem ")),
        dump_matching_slices("Imscribing/Millennium/TrilatticeBSD11a1Global.lean", ("structure", "def ", "theorem ")),
        dump_matching_slices("Imscribing/Millennium/BSD_MathBridge.lean", ("structure", "def ", "theorem ")),
        dump_matching_slices("Imscribing/Millennium/BSD_ABC_ThetaBridge.lean", ("structure", "def ", "theorem ")),
        dump_matching_slices("Imscribing/Millennium/BSD_Complete_Witness.lean", ("structure", "def ", "theorem ")),
        dump_matching_slices("Imscribing/Millennium/BSD_GateInhabitants.lean", ("structure", "def ", "theorem ")),
        dump_matching_slices("Imscribing/Millennium/TrilatticeBSDCoreProofs.lean", ("ellipticTorsionSubgroup_finite", "mordellWeil_fg_of_weak", "unconditionalBSDResolutionClosure_of_tower", "W11a1_bsd_closure_reduced"), 2, 42),
        dump_matching_slices("Imscribing/Millennium/TrilatticeBSD.lean", ("structure NeronTateHeightData", "def ellipticTorsionOrder", "def ellipticTorsionSubgroup", "def factor_torsion_eq"), 2, 32),
    ]

    md = [
        "# COMPLETE BSD STATUS & CLOSURE VERIFICATION",
        "",
        "## 1. Execution Summary",
        f"- **All 20 BSD targets `lake build`:** `exit={rc_all}`",
        f"- **`BSDGeometricReentrantData` bridges (`TrilatticeBSDArithmeticGeometry.lean`):** `ok={ag_ok}` — {ag_msg}",
        f"- **`Clay_WitnessedClosure.lean` `native_decide` elimination:** `ok={clay_ok}` — {clay_msg}",
        f"- **`BSD_RankBridge` scratch compile (`ProverScratchB`):** `exit={rc_rb}`",
        f"- **Kernel `#print axioms` (main + 11a1 + leading-term):** `exit={rc_ax_main}`",
        f"- **Kernel `#print axioms` (`TrilatticeBSDCoreProofs`):** `exit={rc_ax_core}`",
        "",
        "## 2. Closure Hazards Across 36-Module Transitive Closure",
        f"Modules ({len(mods)}): {', '.join(mods)}",
        "",
    ]
    for k, items in hits.items():
        md.append(f"### `{k}` ({len(items)})")
        md.extend(items if items else ["(none)"])
        md.append("")

    md += [
        "## 3. Kernel `#print axioms` & `#check` (Main + 11a1 + Geometric Bridges)",
        "```",
        out_ax_main,
        "```",
        "",
        "## 4. Kernel `#print axioms` & `#check` (`TrilatticeBSDCoreProofs`)",
        "```",
        out_ax_core,
        "```",
        "",
        "## 5. `BSD_RankBridge` (`ProverScratchB`) Result",
        "```",
        out_rb,
        "```",
    ]
    if clay_probe_msg:
        md += ["", "## 6. Clay Individual Conjunct Probe", "```", clay_probe_msg, "```"]
    if rc_all != 0:
        md += ["", "## All-20 Build Output", "```", out_all, "```"]

    md += ["", "## 7. Full Source Context Slices", "```lean", "\n\n".join(slices), "```"]

    REPORT_MD.write_text("\n".join(md) + "\n", encoding="utf-8")

    print("\n================ COMPLETE BSD STATUS ================")
    print(f"All 20 BSD targets build: exit={rc_all}")
    print(f"BSDGeometricReentrantData bridges: ok={ag_ok}")
    print(f"Clay_WitnessedClosure native_decide cleared: ok={clay_ok}")
    print(f"BSD_RankBridge (ProverScratchB): exit={rc_rb}")
    print(f"Axiom checks (main): exit={rc_ax_main} | (core): exit={rc_ax_core}")
    for k, items in hits.items():
        print(f"  {k}: {len(items)}")
    print("\n--- #print axioms (main) ---")
    for line in out_ax_main.splitlines():
        if line.startswith(("info:", "error:", "'", "Imscribing", "Millennium", "@")) or "axioms" in line or "sorry" in line or "ofReduceBool" in line or "trustCompiler" in line:
            print(line)
    print("\n--- #print axioms (core) ---")
    for line in out_ax_core.splitlines():
        if line.startswith(("info:", "error:", "'", "Imscribing", "Millennium", "@")) or "axioms" in line or "sorry" in line:
            print(line)
    print(f"\nFull report saved to: {REPORT_MD}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
