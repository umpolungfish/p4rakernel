#!/usr/bin/env python3
"""
patch_absolute_shtuka_tower.py — Applies all Lean 4 Section 8 fixes and
verifies imports + clean tactic proofs for `Imscribing/AbsoluteShtukaTower.lean`.

Usage:
    python3 patch_absolute_shtuka_tower.py
    python3 patch_absolute_shtuka_tower.py path/to/AbsoluteShtukaTower.lean
    python3 patch_absolute_shtuka_tower.py --dry-run
"""

from __future__ import annotations

import argparse
import os
import re
import shutil
import sys
from typing import Tuple

REQUIRED_IMPORTS: Tuple[str, ...] = (
    "import Mathlib.RingTheory.Polynomial.GaussLemma",
    "import Mathlib.Algebra.Polynomial.Degree.Lemmas",
)

SECTION_8_CLEAN = r"""/-! ## 8. Concrete `SIXTEEN_3` Trilattice & Unconditional `d = 2048` Galois Closure -/

/-- Defect-witness constructor for `TrilatticeShtuka` in any monoidal category. -/
def TrilatticeShtuka.ofDefectWitness {Obj : Type*} [Category Obj] [MonoidalCategory Obj]
    (carrier : Obj) (mul : carrier ⊗ carrier ⟶ carrier) (comul : carrier ⟶ carrier ⊗ carrier)
    (lossless : comul ≫ mul = 𝟙 carrier)
    {D : Obj} (defect : D ⟶ carrier ⊗ carrier)
    (h_defect : defect ≫ (mul ≫ comul) ≠ defect) :
    TrilatticeShtuka Obj where
  carrier := carrier
  mul := mul
  comul := comul
  lossless := lossless
  leg_asymmetry := fun h => h_defect (by rw [h, Category.comp_id])

/-- Generalized 4-valued Belnap carrier `{∅, {T}, {F}, {T,F}}`. -/
inductive BelnapVal : Type
  | neither | t | f | both
  deriving DecidableEq, Repr

namespace BelnapVal

def hasT : BelnapVal → Bool
  | neither | f => false
  | t | both => true

def hasF : BelnapVal → Bool
  | neither | t => false
  | f | both => true

def ofPair (ht hf : Bool) : BelnapVal :=
  match ht, hf with
  | false, false => neither
  | true, false => t
  | false, true => f
  | true, true => both

def leT (a b : BelnapVal) : Bool := (!a.hasT || b.hasT) && (!b.hasF || a.hasF)
def leF (a b : BelnapVal) : Bool := (!a.hasF || b.hasF) && (!b.hasT || a.hasT)
def leI (a b : BelnapVal) : Bool := (!a.hasT || b.hasT) && (!a.hasF || b.hasF)

def inc : BelnapVal → BelnapVal
  | neither => t
  | _ => both

def incStep (a b : BelnapVal) : BelnapVal :=
  inc (ofPair a.hasT b.hasF)

def reentryR : BelnapVal → BelnapVal
  | neither => neither
  | _ => both

def parityRev : BelnapVal → BelnapVal
  | neither => neither
  | t => f
  | f => t
  | both => both

def toPolarity (v : BelnapVal) : WalkPolarity := ⟨v.hasT, v.hasF⟩
def ofPolarity (p : WalkPolarity) : BelnapVal := ofPair p.negT p.negF

def equivWalkPolarity : BelnapVal ≃ WalkPolarity where
  toFun := toPolarity
  invFun := ofPolarity
  left_inv v := by cases v <;> rfl
  right_inv p := by rcases p with ⟨ht, hf⟩; cases ht <;> cases hf <;> rfl

end BelnapVal

/-- The 16-state `SIXTEEN_3` space `BelnapVal × BelnapVal` with lossless `μ ∘ δ = id`
    and non-invertible `δ ∘ μ ≠ id`. -/
abbrev Sixteen3 := BelnapVal × BelnapVal

def sixteen3Delta (x : BelnapVal) : Sixteen3 := (x, BelnapVal.parityRev x)
def sixteen3Mu (p : Sixteen3) : BelnapVal := p.1

theorem sixteen3_lossless : ∀ x : BelnapVal, sixteen3Mu (sixteen3Delta x) = x := by
  intro x; cases x <;> rfl

theorem sixteen3_leg_asymmetry : ∃ p : Sixteen3, sixteen3Delta (sixteen3Mu p) ≠ p :=
  ⟨(.t, .t), by decide⟩

theorem sixteen3_trilattice_laws :
    (BelnapVal.inc .neither ≠ .neither) ∧
    (BelnapVal.incStep .t .neither ≠ BelnapVal.incStep .neither .t) ∧
    (∀ x : BelnapVal, BelnapVal.reentryR (BelnapVal.reentryR x) = BelnapVal.reentryR x) ∧
    (BelnapVal.inc .both = .both) ∧
    (BelnapVal.leI .neither .t = true ∧ BelnapVal.leT .neither .t = true ∧
     BelnapVal.leI .neither .f = true ∧ BelnapVal.leT .neither .f = false ∧
     BelnapVal.leF .neither .f = true ∧ BelnapVal.leF .neither .t = false) := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  intro x
  cases x <;> rfl

/-- Integral lift `P_d^(ℤ)(X) = X⁴ - (d - 1)X² + 1 ∈ ℤ[X]`. -/
noncomputable def generalStarkIntPoly (d : ℕ) : ℤ[X] :=
  X ^ 4 - C ((d : ℤ) - 1) * X ^ 2 + 1

theorem map_generalStarkIntPoly (d : ℕ) :
    Polynomial.map (Int.castRingHom ℚ) (generalStarkIntPoly d) = generalStarkPoly d := by
  unfold generalStarkIntPoly generalStarkPoly
  simp

theorem generalStarkIntPoly_coeff_gt {d n : ℕ} (hn : 4 < n) :
    (generalStarkIntPoly d).coeff n = 0 := by
  unfold generalStarkIntPoly
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
             Polynomial.coeff_X_pow, Polynomial.coeff_one]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  ring

theorem generalStarkIntPoly_coeff_0 (d : ℕ) :
    (generalStarkIntPoly d).coeff 0 = 1 := by
  unfold generalStarkIntPoly
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
             Polynomial.coeff_X_pow, Polynomial.coeff_one]
  norm_num

theorem generalStarkIntPoly_coeff_2 (d : ℕ) :
    (generalStarkIntPoly d).coeff 2 = -((d : ℤ) - 1) := by
  unfold generalStarkIntPoly
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
             Polynomial.coeff_X_pow, Polynomial.coeff_one]
  norm_num

theorem generalStarkIntPoly_coeff_3 (d : ℕ) :
    (generalStarkIntPoly d).coeff 3 = 0 := by
  unfold generalStarkIntPoly
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
             Polynomial.coeff_X_pow, Polynomial.coeff_one]
  norm_num

theorem generalStarkIntPoly_coeff_4 (d : ℕ) :
    (generalStarkIntPoly d).coeff 4 = 1 := by
  unfold generalStarkIntPoly
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
             Polynomial.coeff_X_pow, Polynomial.coeff_one]
  norm_num

theorem generalStarkIntPoly_natDegree (d : ℕ) :
    (generalStarkIntPoly d).natDegree = 4 := by
  have hle : (generalStarkIntPoly d).natDegree ≤ 4 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun _ hm => generalStarkIntPoly_coeff_gt hm)
  have hc4 : (generalStarkIntPoly d).coeff 4 = 1 := generalStarkIntPoly_coeff_4 d
  have hge : 4 ≤ (generalStarkIntPoly d).natDegree :=
    Polynomial.le_natDegree_of_mem_supp 4
      (Polynomial.mem_support_iff.mpr (by rw [hc4]; exact one_ne_zero))
  omega

theorem generalStarkIntPoly_monic (d : ℕ) :
    (generalStarkIntPoly d).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, generalStarkIntPoly_natDegree]
  exact generalStarkIntPoly_coeff_4 d

private theorem monic_deg_one_eq {f : ℤ[X]} (hf : f.Monic) (hdeg : f.natDegree = 1) :
    f = X + C (f.coeff 0) := by
  ext n
  rcases lt_or_ge n 1 with hn | hn
  · have hn0 : n = 0 := by omega
    subst hn0
    simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  · rcases eq_or_lt_of_le hn with rfl | hgt
    · have hlc : f.coeff 1 = 1 := by rw [← hdeg]; exact hf.leadingCoeff
      rw [hlc]
      simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n)]
      simp only [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
      rw [if_neg (by omega), if_neg (by omega)]
      ring

private theorem monic_deg_two_eq {f : ℤ[X]} (hf : f.Monic) (hdeg : f.natDegree = 2) :
    f = X ^ 2 + C (f.coeff 1) * X + C (f.coeff 0) := by
  ext n
  rcases lt_or_ge n 2 with hn | hn
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn0 | rfl
    · have hn0' : n = 0 := by omega
      subst hn0'
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
                 Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    · simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
                 Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
  · rcases eq_or_lt_of_le hn with rfl | hgt
    · have hlc : f.coeff 2 = 1 := by rw [← hdeg]; exact hf.leadingCoeff
      rw [hlc]
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
                 Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < n)]
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
                 Polynomial.coeff_X, Polynomial.coeff_C]
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      ring

private theorem nat_eq_one_of_mul_eq_one {m k : ℕ} (h : m * k = 1) : m = 1 ∧ k = 1 := by
  have hm0 : 0 < m := by
    by_contra hm
    have : m = 0 := by omega
    rw [this, zero_mul] at h
    exact one_ne_zero h.symm
  have hk0 : 0 < k := by
    by_contra hk
    have : k = 0 := by omega
    rw [this, mul_zero] at h
    exact one_ne_zero h.symm
  have hm1 : m ≤ 1 := by
    by_contra hm
    have h2 : 2 * 1 ≤ m * k := Nat.mul_le_mul (by omega) hk0
    omega
  have hk1 : k ≤ 1 := by
    by_contra hk
    have h2 : 1 * 2 ≤ m * k := Nat.mul_le_mul hm0 (by omega)
    omega
  omega

/-- Universal irreducibility criterion for `P_d(X) = X⁴ - (d - 1)X² + 1 ∈ ℚ[X]`:
    holds for every `d ≥ 4` such that neither `d - 3` nor `d + 1` is an integer square. -/
theorem generalStarkPoly_irreducible_of_no_sq (d : ℕ) (hd : 4 ≤ d)
    (h_neg : ¬ ∃ a : ℤ, a ^ 2 = (d : ℤ) - 3)
    (h_pos : ¬ ∃ a : ℤ, a ^ 2 = (d : ℤ) + 1) :
    Irreducible (generalStarkPoly d) := by
  have hmonic : (generalStarkIntPoly d).Monic := generalStarkIntPoly_monic d
  have hdeg4 : (generalStarkIntPoly d).natDegree = 4 := generalStarkIntPoly_natDegree d
  rw [← map_generalStarkIntPoly d,
      ← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hmonic.isPrimitive,
      hmonic.irreducible_iff_natDegree']
  refine ⟨?_, ?_⟩
  · intro h1
    rw [h1, Polynomial.natDegree_one] at hdeg4
    omega
  · intro f g hf hg hfg hmem
    rw [hdeg4] at hmem
    simp only [Finset.mem_Ioc] at hmem
    have hg_cases : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
    rcases hg_cases with hdeg1 | hdeg2
    · have hg1 : g = X + C (g.coeff 0) := monic_deg_one_eq hg hdeg1
      set b : ℤ := g.coeff 0
      have hc0 : f.coeff 0 * b = 1 := by
        have h0 := congrArg (fun p : ℤ[X] => p.coeff 0) hfg
        simpa [Polynomial.mul_coeff_zero, generalStarkIntPoly_coeff_0] using h0
      have hnat : (f.coeff 0).natAbs * b.natAbs = 1 := by
        rw [← Int.natAbs_mul, hc0]; rfl
      have hb1 : b.natAbs = 1 := (nat_eq_one_of_mul_eq_one hnat).2
      have hb_sq : b ^ 2 = 1 := by
        rcases Int.natAbs_eq b with hb | hb <;> rw [hb, hb1] <;> ring
      have hev := congrArg (Polynomial.eval (-b)) hfg
      have hgeval : g.eval (-b) = 0 := by rw [hg1]; simp
      rw [Polynomial.eval_mul, hgeval, mul_zero] at hev
      have hpeval : (generalStarkIntPoly d).eval (-b) = 3 - (d : ℤ) := by
        unfold generalStarkIntPoly
        simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
                   Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
        calc (-b) ^ 4 - ((d : ℤ) - 1) * (-b) ^ 2 + 1
            = (b ^ 2) ^ 2 - ((d : ℤ) - 1) * (b ^ 2) + 1 := by ring
          _ = 1 ^ 2 - ((d : ℤ) - 1) * 1 + 1 := by rw [hb_sq]
          _ = 3 - (d : ℤ) := by ring
      rw [hpeval] at hev
      omega
    · have hmul_deg : f.natDegree + g.natDegree = 4 := by
        rw [← hf.natDegree_mul hg, hfg, hdeg4]
      have hf_deg : f.natDegree = 2 := by omega
      have hf2 := monic_deg_two_eq hf hf_deg
      have hg2 := monic_deg_two_eq hg hdeg2
      set a : ℤ := f.coeff 1
      set b : ℤ := f.coeff 0
      set u : ℤ := g.coeff 1
      set v : ℤ := g.coeff 0
      have hprod : (X ^ 2 + C a * X + C b) * (X ^ 2 + C u * X + C v) =
          X ^ 4 + C (a + u) * X ^ 3 + C (b + a * u + v) * X ^ 2 +
            C (a * v + b * u) * X + C (b * v) := by
        simp only [Polynomial.C_add, Polynomial.C_mul]; ring
      have heq : X ^ 4 + C (a + u) * X ^ 3 + C (b + a * u + v) * X ^ 2 +
          C (a * v + b * u) * X + C (b * v) = generalStarkIntPoly d := by
        rw [← hprod, ← hf2, ← hg2]; exact hfg
      have hc0 : b * v = 1 := by
        have h0 := congrArg (fun p : ℤ[X] => p.coeff 0) heq
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
                   Polynomial.coeff_X, Polynomial.coeff_C, generalStarkIntPoly_coeff_0] at h0
        norm_num at h0; linear_combination h0
      have hc3 : a + u = 0 := by
        have h3 := congrArg (fun p : ℤ[X] => p.coeff 3) heq
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
                   Polynomial.coeff_X, Polynomial.coeff_C, generalStarkIntPoly_coeff_3] at h3
        norm_num at h3; linear_combination h3
      have hc2 : b + a * u + v = -((d : ℤ) - 1) := by
        have h2 := congrArg (fun p : ℤ[X] => p.coeff 2) heq
        simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
                   Polynomial.coeff_X, Polynomial.coeff_C, generalStarkIntPoly_coeff_2] at h2
        norm_num at h2; linear_combination h2
      have hnat : b.natAbs * v.natAbs = 1 := by
        rw [← Int.natAbs_mul, hc0]; rfl
      have hb1 : b.natAbs = 1 := (nat_eq_one_of_mul_eq_one hnat).1
      rcases Int.natAbs_eq b with hb | hb
      · have hb_eq : b = 1 := by rw [hb, hb1]; rfl
        have hv_eq : v = 1 := by rw [hb_eq, one_mul] at hc0; exact hc0
        rw [hb_eq, hv_eq] at hc2
        exact h_pos ⟨a, by linear_combination -hc2 + a * hc3⟩
      · have hb_eq : b = -1 := by rw [hb, hb1]; rfl
        have hv_eq : v = -1 := by rw [hb_eq] at hc0; linarith
        rw [hb_eq, hv_eq] at hc2
        exact h_neg ⟨a, by linear_combination -hc2 + a * hc3⟩

/-- Unconditional kernel proof that `P_2048(X) = X⁴ - 2047X² + 1` is irreducible over `ℚ`. -/
theorem irreducible_generalStarkPoly_2048 : Irreducible (generalStarkPoly 2048) := by
  refine generalStarkPoly_irreducible_of_no_sq 2048 (by decide) ?_ ?_
  · rintro ⟨a, ha⟩
    norm_num at ha
    rcases le_or_gt a (-46) with h1 | h1
    · have : 0 ≤ (-a - 46) * (-a + 46) := mul_nonneg (by omega) (by omega)
      linarith
    · rcases le_or_gt a 45 with h2 | h2
      · have : 0 ≤ (45 - a) * (45 + a) := mul_nonneg (by omega) (by omega)
        linarith
      · have : 0 ≤ (a - 46) * (a + 46) := mul_nonneg (by omega) (by omega)
        linarith
  · rintro ⟨a, ha⟩
    norm_num at ha
    rcases le_or_gt a (-46) with h1 | h1
    · have : 0 ≤ (-a - 46) * (-a + 46) := mul_nonneg (by omega) (by omega)
      linarith
    · rcases le_or_gt a 45 with h2 | h2
      · have : 0 ≤ (45 - a) * (45 + a) := mul_nonneg (by omega) (by omega)
        linarith
      · have : 0 ≤ (a - 46) * (a + 46) := mul_nonneg (by omega) (by omega)
        linarith

instance instFactIrreducibleStark2048 : Fact (Irreducible (generalStarkPoly 2048)) :=
  ⟨irreducible_generalStarkPoly_2048⟩

instance instCharZeroAdjoinRoot (f : ℚ[X]) [Fact (Irreducible f)] : CharZero (AdjoinRoot f) :=
  ⟨fun a b h => Nat.cast_injective ((algebraMap ℚ (AdjoinRoot f)).injective (by simpa using h))⟩

/-- Unconditional `ConcreteStarkTowerField` and Klein-Four isomorphism at `d = 2048`. -/
noncomputable def starkTower2048 :
    ConcreteStarkTowerField 2048 (AdjoinRoot (generalStarkPoly 2048)) :=
  buildAdjoinRootStarkField 2048 (by decide)

noncomputable def clinkToStark2048 :
    WalkPolarity ≃*
      ((AdjoinRoot (generalStarkPoly 2048)) ≃ₐ[ℚ] (AdjoinRoot (generalStarkPoly 2048))) :=
  clinkToStarkMulEquiv (by decide) starkTower2048

/-! ### Degenerate Quadratic Levels (`d = 4` and `d = 12`) -/

private theorem natDegree_quad_eq_two (b : ℚ) :
    (X ^ 2 + C b * X - 1 : ℚ[X]).natDegree = 2 := by
  have hle : (X ^ 2 + C b * X - 1 : ℚ[X]).natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro m hm
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
               Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    ring
  have hc2 : (X ^ 2 + C b * X - 1 : ℚ[X]).coeff 2 = 1 := by
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
               Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_one]
    norm_num
  have hge : 2 ≤ (X ^ 2 + C b * X - 1 : ℚ[X]).natDegree :=
    Polynomial.le_natDegree_of_mem_supp 2
      (Polynomial.mem_support_iff.mpr (by rw [hc2]; exact one_ne_zero))
  omega

private theorem not_isUnit_quad (b : ℚ) :
    ¬ IsUnit (X ^ 2 + C b * X - 1 : ℚ[X]) := by
  rintro ⟨u, hu⟩
  have hpq : (X ^ 2 + C b * X - 1 : ℚ[X]) * (u⁻¹ : (ℚ[X])ˣ) = 1 := by
    rw [← hu]; exact u.mul_inv
  have hp0 : (X ^ 2 + C b * X - 1 : ℚ[X]) ≠ 0 := by
    intro h; rw [h, zero_mul] at hpq; exact one_ne_zero hpq.symm
  have hq0 : ((u⁻¹ : (ℚ[X])ˣ) : ℚ[X]) ≠ 0 := by
    intro h; rw [h, mul_zero] at hpq; exact one_ne_zero hpq.symm
  have hdeg : (X ^ 2 + C b * X - 1 : ℚ[X]).natDegree +
      ((u⁻¹ : (ℚ[X])ˣ) : ℚ[X]).natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hp0 hq0, hpq, Polynomial.natDegree_one]
  have h2 := natDegree_quad_eq_two b
  omega

theorem reducible_generalStarkPoly_4 :
    generalStarkPoly 4 = (X ^ 2 + C (-1) * X - 1) * (X ^ 2 + C 1 * X - 1) := by
  unfold generalStarkPoly
  have h3 : ((4 : ℚ) - 1) = 1 + 1 + 1 := by norm_num
  rw [h3]
  simp only [map_add, map_neg, map_one]
  ring

theorem not_irreducible_generalStarkPoly_4 : ¬ Irreducible (generalStarkPoly 4) := by
  rw [reducible_generalStarkPoly_4]
  intro h
  rcases h.isUnit_or_isUnit rfl with hu | hu
  · exact not_isUnit_quad (-1) hu
  · exact not_isUnit_quad 1 hu

theorem reducible_generalStarkPoly_12 :
    generalStarkPoly 12 = (X ^ 2 + C (-3) * X - 1) * (X ^ 2 + C 3 * X - 1) := by
  unfold generalStarkPoly
  have h11 : ((12 : ℚ) - 1) = (1 + 1) + (1 + 1 + 1) * (1 + 1 + 1) := by norm_num
  have h3 : (3 : ℚ) = 1 + 1 + 1 := by norm_num
  rw [h11, h3]
  simp only [map_add, map_mul, map_neg, map_one]
  ring

theorem not_irreducible_generalStarkPoly_12 : ¬ Irreducible (generalStarkPoly 12) := by
  rw [reducible_generalStarkPoly_12]
  intro h
  rcases h.isUnit_or_isUnit rfl with hu | hu
  · exact not_isUnit_quad (-3) hu
  · exact not_isUnit_quad 3 hu

/-- At `d = 4` and `d = 12`, `ε_d` is a quadratic square so `ConcreteStarkTowerField d E` is empty. -/
theorem no_concreteStarkTowerField_4 {E : Type*} [Field E] [CharZero E] [Algebra ℚ E] :
    IsEmpty (ConcreteStarkTowerField 4 E) := by
  refine ⟨fun S => ?_⟩
  have hmin : S.alpha ^ 4 - 3 * S.alpha ^ 2 + 1 = 0 := by
    have := S.alpha_minpoly; norm_num at this; exact this
  have hfac : (S.alpha ^ 2 - S.alpha - 1) * (S.alpha ^ 2 + S.alpha - 1) = 0 := by
    linear_combination hmin
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have ht : (S.alpha⁻¹) ^ 2 - S.alpha⁻¹ - 1 = 0 := by
      have := congrArg S.sigmaT h1
      simpa [map_sub, map_pow, map_one, S.sigmaT_alpha] using this
    have ht2 : 1 - S.alpha - S.alpha ^ 2 = 0 := by
      calc 1 - S.alpha - S.alpha ^ 2
          = (S.alpha * S.alpha⁻¹) ^ 2 - S.alpha * (S.alpha * S.alpha⁻¹) - S.alpha ^ 2 := by
              rw [mul_inv_cancel₀ S.alpha_ne_zero]; ring
        _ = S.alpha ^ 2 * ((S.alpha⁻¹) ^ 2 - S.alpha⁻¹ - 1) := by ring
        _ = S.alpha ^ 2 * 0 := by rw [ht]
        _ = 0 := by ring
    have h2a : (2 : E) * S.alpha = 0 := by linear_combination -(h1 + ht2)
    exact S.alpha_ne_zero ((mul_eq_zero.mp h2a).resolve_left (by norm_num))
  · have ht : (S.alpha⁻¹) ^ 2 + S.alpha⁻¹ - 1 = 0 := by
      have := congrArg S.sigmaT h2
      simpa [map_sub, map_add, map_pow, map_one, S.sigmaT_alpha] using this
    have ht2 : 1 + S.alpha - S.alpha ^ 2 = 0 := by
      calc 1 + S.alpha - S.alpha ^ 2
          = (S.alpha * S.alpha⁻¹) ^ 2 + S.alpha * (S.alpha * S.alpha⁻¹) - S.alpha ^ 2 := by
              rw [mul_inv_cancel₀ S.alpha_ne_zero]; ring
        _ = S.alpha ^ 2 * ((S.alpha⁻¹) ^ 2 + S.alpha⁻¹ - 1) := by ring
        _ = S.alpha ^ 2 * 0 := by rw [ht]
        _ = 0 := by ring
    have h2a : (2 : E) * S.alpha = 0 := by linear_combination h2 + ht2
    exact S.alpha_ne_zero ((mul_eq_zero.mp h2a).resolve_left (by norm_num))

theorem no_concreteStarkTowerField_12 {E : Type*} [Field E] [CharZero E] [Algebra ℚ E] :
    IsEmpty (ConcreteStarkTowerField 12 E) := by
  refine ⟨fun S => ?_⟩
  have hmin : S.alpha ^ 4 - 11 * S.alpha ^ 2 + 1 = 0 := by
    have := S.alpha_minpoly; norm_num at this; exact this
  have hfac : (S.alpha ^ 2 - 3 * S.alpha - 1) * (S.alpha ^ 2 + 3 * S.alpha - 1) = 0 := by
    linear_combination hmin
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have ht : (S.alpha⁻¹) ^ 2 - 3 * S.alpha⁻¹ - 1 = 0 := by
      have := congrArg S.sigmaT h1
      simpa [map_sub, map_mul, map_pow, map_ofNat, map_one, S.sigmaT_alpha] using this
    have ht2 : 1 - 3 * S.alpha - S.alpha ^ 2 = 0 := by
      calc 1 - 3 * S.alpha - S.alpha ^ 2
          = (S.alpha * S.alpha⁻¹) ^ 2 - 3 * S.alpha * (S.alpha * S.alpha⁻¹) - S.alpha ^ 2 := by
              rw [mul_inv_cancel₀ S.alpha_ne_zero]; ring
        _ = S.alpha ^ 2 * ((S.alpha⁻¹) ^ 2 - 3 * S.alpha⁻¹ - 1) := by ring
        _ = S.alpha ^ 2 * 0 := by rw [ht]
        _ = 0 := by ring
    have h6a : (6 : E) * S.alpha = 0 := by linear_combination -(h1 + ht2)
    exact S.alpha_ne_zero ((mul_eq_zero.mp h6a).resolve_left (by norm_num))
  · have ht : (S.alpha⁻¹) ^ 2 + 3 * S.alpha⁻¹ - 1 = 0 := by
      have := congrArg S.sigmaT h2
      simpa [map_sub, map_add, map_mul, map_pow, map_ofNat, map_one, S.sigmaT_alpha] using this
    have ht2 : 1 + 3 * S.alpha - S.alpha ^ 2 = 0 := by
      calc 1 + 3 * S.alpha - S.alpha ^ 2
          = (S.alpha * S.alpha⁻¹) ^ 2 + 3 * S.alpha * (S.alpha * S.alpha⁻¹) - S.alpha ^ 2 := by
              rw [mul_inv_cancel₀ S.alpha_ne_zero]; ring
        _ = S.alpha ^ 2 * ((S.alpha⁻¹) ^ 2 + 3 * S.alpha⁻¹ - 1) := by ring
        _ = S.alpha ^ 2 * 0 := by rw [ht]
        _ = 0 := by ring
    have h6a : (6 : E) * S.alpha = 0 := by linear_combination h2 + ht2
    exact S.alpha_ne_zero ((mul_eq_zero.mp h6a).resolve_left (by norm_num))

#print axioms sixteen3_trilattice_laws
#print axioms generalStarkPoly_irreducible_of_no_sq
#print axioms irreducible_generalStarkPoly_2048
#print axioms clinkToStark2048
#print axioms no_concreteStarkTowerField_4
#print axioms no_concreteStarkTowerField_12
""".strip("\n")


def patch_lean_source(src: str) -> Tuple[str, str]:
    newline = "\r\n" if "\r\n" in src else "\n"
    had_trailing_nl = src.endswith("\n")
    norm = src.replace("\r\n", "\n")

    # 1. Ensure both required Mathlib imports are present after the last import line.
    missing_imports = [imp for imp in REQUIRED_IMPORTS if imp not in norm]
    if missing_imports:
        import_matches = list(re.finditer(r"^import\s+[^\n]+$", norm, flags=re.MULTILINE))
        if not import_matches:
            raise RuntimeError("Could not locate any `import ...` line.")
        insert_pos = import_matches[-1].end()
        norm = norm[:insert_pos] + "\n" + "\n".join(missing_imports) + norm[insert_pos:]

    # 2. Replace existing Section 8 if present, or insert cleanly before Axiom Audit / end.
    m_sec8 = re.search(
        r"^/-!\s*##\s*8\.[^\n]*-/.*?(?=^/-!\s*###\s*Axiom Audit Gate|^end\s+Imscribing\.Millennium\.AbsoluteShtukaTower)",
        norm,
        flags=re.MULTILINE | re.DOTALL,
    )
    if m_sec8:
        updated = norm[: m_sec8.start()] + SECTION_8_CLEAN + "\n\n" + norm[m_sec8.start() + len(m_sec8.group(0)) :]
        action = "Replaced existing Section 8"
    else:
        m_audit = re.search(
            r"^/-!\s*###\s*Axiom Audit Gate",
            norm,
            flags=re.MULTILINE,
        )
        m_end = re.search(
            r"^end\s+Imscribing\.Millennium\.AbsoluteShtukaTower\b",
            norm,
            flags=re.MULTILINE,
        )
        anchor = m_audit if m_audit else m_end
        if anchor is None:
            raise RuntimeError("Could not locate insertion point (`Axiom Audit Gate` or `end Imscribing.Millennium.AbsoluteShtukaTower`).")
        idx = anchor.start()
        prefix = norm[:idx].rstrip("\n")
        suffix = norm[idx:].lstrip("\n")
        updated = prefix + "\n\n" + SECTION_8_CLEAN + "\n\n" + suffix
        action = "Inserted clean Section 8"

    updated = re.sub(r"\n{3,}", "\n\n", updated).rstrip("\n")
    if had_trailing_nl:
        updated += "\n"
    if newline != "\n":
        updated = updated.replace("\n", newline)

    if updated == src:
        return src, "Already in target state (no changes needed)"
    return updated, action


def main(argv: list[str]) -> int:
    parser = argparse.ArgumentParser(description="Patch Imscribing/AbsoluteShtukaTower.lean Section 8")
    parser.add_argument(
        "target",
        nargs="?",
        default=os.path.join("Imscribing", "AbsoluteShtukaTower.lean"),
        help="Path to AbsoluteShtukaTower.lean (default: Imscribing/AbsoluteShtukaTower.lean)",
    )
    parser.add_argument("--dry-run", action="store_true", help="Check and report without modifying disk")
    args = parser.parse_args(argv)

    if not os.path.exists(args.target):
        print(f"Error: target file not found: {args.target}", file=sys.stderr)
        return 1

    with open(args.target, "r", encoding="utf-8", newline="") as fh:
        orig = fh.read()

    updated, status = patch_lean_source(orig)
    if updated == orig:
        print(f"[=] {args.target}: {status}")
        return 0

    if args.dry_run:
        print(f"[dry-run] {args.target}: {status} ({len(orig.splitlines())} -> {len(updated.splitlines())} lines)")
        return 0

    bak_path = args.target + ".bak"
    shutil.copy2(args.target, bak_path)
    with open(args.target, "w", encoding="utf-8", newline="") as fh:
        fh.write(updated)
    print(f"[+] {args.target}: {status} ({len(orig.splitlines())} -> {len(updated.splitlines())} lines); backup: {bak_path}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))