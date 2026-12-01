#!/usr/bin/env python3
from __future__ import annotations

import os
import subprocess
from pathlib import Path

ROOT = Path.cwd()
env = os.environ.copy()
STAGE1_BIN = ROOT.parent / "build" / "stage1" / "bin"
if STAGE1_BIN.is_dir():
    env["PATH"] = f"{STAGE1_BIN}:{env.get('PATH', '')}"

IMPORT_TARGET = "import Imscribing.Millennium.BSD_W11a1_Descent\n"
IMPORT_ADDED = "import Imscribing.Millennium.BSD_W11a1_Descent\nimport Imscribing.Millennium.BSD_Global_Bridge\n"

STAGE3_PATCH = r'''
/-! ## Section 3: Exact Discriminant `-44`, Unit Cosets, & Unconditional Rank `0` of `11a3` -/

private lemma isIntegral_intCast11 (n : ℤ) : IsIntegral ℤ (n : K11a3) :=
  ⟨Polynomial.X - Polynomial.C n, Polynomial.monic_X_sub_C n, by simp⟩

private lemma K11a3_integral_norm (y : 𝓞 K11a3) :
    ∃ n : ℤ, (n : ℚ) = Algebra.norm ℚ (y : K11a3) := by
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ y.2)
  exact ⟨n, by simpa [algebraMap_int_eq] using hn⟩

private noncomputable def normNat11 (y : 𝓞 K11a3) : ℕ :=
  (K11a3_integral_norm y).choose.natAbs

private lemma normNat11_coe (y : 𝓞 K11a3) :
    (normNat11 y : ℚ) = |Algebra.norm ℚ (y : K11a3)| := by
  dsimp only [normNat11]
  rw [Nat.cast_natAbs, Int.cast_abs, (K11a3_integral_norm y).choose_spec]

private lemma normNat11_mul (x y : 𝓞 K11a3) :
    normNat11 (x * y) = normNat11 x * normNat11 y := by
  apply Nat.cast_injective (R := ℚ)
  push_cast
  rw [normNat11_coe, normNat11_coe, normNat11_coe]
  change |Algebra.norm ℚ ((x : K11a3) * (y : K11a3))| = _
  rw [map_mul, abs_mul]

private lemma normNat11_pos {y : 𝓞 K11a3} (hy : y ≠ 0) : 0 < normNat11 y := by
  by_contra h0
  have hz : normNat11 y = 0 := by omega
  have hQ : |Algebra.norm ℚ (y : K11a3)| = 0 := by
    rw [← normNat11_coe, hz, Nat.cast_zero]
  have hN : Algebra.norm ℚ (y : K11a3) = 0 := abs_eq_zero.mp hQ
  have hyK : (y : K11a3) ≠ 0 := fun h => hy (Subtype.ext h)
  have h1 : Algebra.norm ℚ (y : K11a3) * Algebra.norm ℚ (y : K11a3)⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hyK, map_one]
  rw [hN, zero_mul] at h1
  norm_num at h1

private lemma K11a3_isUnit_iff_normNat11_eq_one (y : 𝓞 K11a3) :
    IsUnit y ↔ normNat11 y = 1 := by
  have hcoe : (_root_.RingOfIntegers.norm ℚ y : ℚ) = Algebra.norm ℚ (y : K11a3) :=
    _root_.RingOfIntegers.coe_norm ℚ y
  rw [NumberField.isUnit_iff_norm, hcoe, ← normNat11_coe]
  exact_mod_cast Iff.rfl

private theorem K11a3_discr_and_basis_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b₀ : Module.Basis ι ℤ (𝓞 K11a3))
    (ib : Module.Basis ι ℚ K11a3)
    (hib : ∀ i, ib i = ((b₀ i : 𝓞 K11a3) : K11a3))
    (hdiscr : Algebra.discr ℚ (⇑ib) = (NumberField.discr K11a3 : ℚ))
    (e : ι ≃ Fin 3) :
    NumberField.discr K11a3 = -44 ∧
    ∀ y : 𝓞 K11a3, ∃ a b c : ℤ,
      (y : K11a3) = algebraMap ℚ K11a3 a + algebraMap ℚ K11a3 b * θ11 +
        algebraMap ℚ K11a3 c * θ11 ^ 2 := by
  let ib3 : Module.Basis (Fin 3) ℚ K11a3 := ib.reindex e
  let b₀3 : Module.Basis (Fin 3) ℤ (𝓞 K11a3) := b₀.reindex e
  have hib3 : ∀ i : Fin 3, ib3 i = ((b₀3 i : 𝓞 K11a3) : K11a3) := fun i => by
    dsimp only [ib3, b₀3]
    rw [Module.Basis.coe_reindex, Module.Basis.coe_reindex, Function.comp_apply,
      Function.comp_apply]
    exact hib (e.symm i)
  have hIntB11 : ∀ i : Fin 3, IsIntegral ℤ (b11 i) := fun i => by
    rw [b11_apply]
    exact θ11_isIntegral.pow i
  let xO : Fin 3 → 𝓞 K11a3 := fun i => ⟨b11 i, hIntB11 i⟩
  let Q : Matrix (Fin 3) (Fin 3) ℤ := fun j i => b₀3.repr (xO i) j
  let Qq : Matrix (Fin 3) (Fin 3) ℚ := Q.map (algebraMap ℤ ℚ)
  have hVecMul : Matrix.vecMul (⇑ib3) (Qq.map (algebraMap ℚ K11a3)) = ⇑b11 := by
    ext i
    simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Qq, algebraMap_int_eq]
    have hx := (b₀3.sum_repr (xO i)).symm
    have hxK := congrArg (algebraMap (𝓞 K11a3) K11a3) hx
    rw [map_sum] at hxK
    change b11 i = ∑ j : Fin 3, algebraMap (𝓞 K11a3) K11a3 (b₀3.repr (xO i) j • b₀3 j) at hxK
    rw [hxK]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hib3 j, map_zsmul, zsmul_eq_mul, mul_comm]
    dsimp only [Q]
    rw [Int.coe_castRingHom, map_intCast]
  have hDiscr : Algebra.discr ℚ (⇑b11) = (Q.det : ℚ) ^ 2 * (NumberField.discr K11a3 : ℚ) := by
    rw [← hVecMul, Algebra.discr_of_matrix_vecMul (⇑ib3) Qq]
    congr 1
    · dsimp only [Qq]
      have hdet : (Q.map ⇑(algebraMap ℤ ℚ)).det = (Q.det : ℚ) := by
        have hM : Q.map ⇑(algebraMap ℤ ℚ) = (algebraMap ℤ ℚ).mapMatrix Q := by
          ext i j; simp
        rw [hM, ← RingHom.map_det (algebraMap ℤ ℚ) Q, algebraMap_int_eq, Int.coe_castRingHom]
      rw [hdet]
    · have h1 : Algebra.discr ℚ (⇑ib3) = Algebra.discr ℚ (⇑ib) := by
        dsimp [ib3]
        rw [Module.Basis.coe_reindex, Algebra.discr_reindex]
      rw [h1, hdiscr]
  rw [K11a3_b11_discr] at hDiscr
  have hZ : Q.det ^ 2 * NumberField.discr K11a3 = -44 := by exact_mod_cast hDiscr.symm
  have hd_ne : Q.det ≠ 0 := fun h0 => by rw [h0] at hZ; norm_num at hZ
  have hd2_pos : 0 < Q.det ^ 2 := sq_pos_of_ne_zero hd_ne
  have hD_neg : NumberField.discr K11a3 < 0 := by nlinarith
  have hd2_le : Q.det ^ 2 ≤ 44 := by nlinarith
  have hd_bounds : -6 ≤ Q.det ∧ Q.det ≤ 6 := ⟨by nlinarith, by nlinarith⟩
  have hnot_two_dvd : ¬ (2 : ℤ) ∣ Q.det := by
    intro h2d
    have hd2_eq4 : Q.det ^ 2 = 4 := by
      have hneg6 : -6 ≤ Q.det := hd_bounds.1
      have hpos6 : Q.det ≤ 6 := hd_bounds.2
      have hdvd : Q.det ^ 2 ∣ (44 : ℤ) := ⟨-NumberField.discr K11a3, by linarith⟩
      interval_cases h : Q.det
      all_goals first
        | rfl
        | (exfalso; revert h2d; decide)
        | (exfalso; exact hd_ne h)
        | (exfalso; revert hdvd; decide)
    have hnot_all_even : ¬ ∀ i j : Fin 3, (2 : ℤ) ∣ Q.adjugate i j := by
      intro hall
      let R : Matrix (Fin 3) (Fin 3) ℤ := fun i j => Q.adjugate i j / 2
      have hAdj : Q.adjugate = (2 : ℤ) • R := by
        ext i j
        dsimp [R]
        exact (Int.mul_ediv_cancel' (hall i j)).symm
      have hDetMul : (Q * Q.adjugate).det = Q.det ^ 3 := by
        rw [Matrix.mul_adjugate, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
      have hDetAdj : Q.adjugate.det = 8 * R.det := by
        rw [hAdj, Matrix.det_smul, Fintype.card_fin]
        norm_num
      rw [Matrix.det_mul, hDetAdj] at hDetMul
      have h8 : 8 * R.det = Q.det ^ 2 := by
        have hmul0 : Q.det * (8 * R.det - Q.det ^ 2) = 0 := by linear_combination hDetMul
        have := (mul_eq_zero.mp hmul0).resolve_left hd_ne
        linarith
      rw [hd2_eq4] at h8
      omega
    push_neg at hnot_all_even
    obtain ⟨i₀, j₀, hodd⟩ := hnot_all_even
    let eVec : Fin 3 → ℤ := fun i => Q.adjugate i j₀ % 2
    have he01 : ∀ i : Fin 3, eVec i = 0 ∨ eVec i = 1 := fun i => by dsimp [eVec]; omega
    have he_i0 : eVec i₀ = 1 := by dsimp [eVec]; omega
    have he_ne : eVec 0 ≠ 0 ∨ eVec 1 ≠ 0 ∨ eVec 2 ≠ 0 := by
      fin_cases i₀
      · exact Or.inl (by simpa using (by rw [he_i0]; decide : eVec ⟨0, by decide⟩ ≠ 0))
      · exact Or.inr (Or.inl (by simpa using (by rw [he_i0]; decide : eVec ⟨1, by decide⟩ ≠ 0)))
      · exact Or.inr (Or.inr (by simpa using (by rw [he_i0]; decide : eVec ⟨2, by decide⟩ ≠ 0)))
    let z : 𝓞 K11a3 := eVec 0 • xO 0 + eVec 1 • xO 1 + eVec 2 • xO 2
    have hrepr_z : ∀ k : Fin 3, (2 : ℤ) ∣ b₀3.repr z k := by
      intro k
      have hsum_repr :
          b₀3.repr z k = ∑ i : Fin 3, Q k i * eVec i := by
        dsimp only [z, Q]
        rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul]
        simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Fin.sum_univ_three]
        ring
      have hsum_adj :
          ∑ i : Fin 3, Q k i * Q.adjugate i j₀ =
            (Q.det • (1 : Matrix (Fin 3) (Fin 3) ℤ)) k j₀ := by
        change (Q * Q.adjugate) k j₀ = _
        rw [Matrix.mul_adjugate]
      have hdvd_adj : (2 : ℤ) ∣ ∑ i : Fin 3, Q k i * Q.adjugate i j₀ := by
        rw [hsum_adj]
        dsimp [Matrix.smul_apply, smul_eq_mul]
        exact dvd_mul_of_dvd_left h2d _
      have hdiff_eq :
          (∑ i : Fin 3, Q k i * Q.adjugate i j₀) - (∑ i : Fin 3, Q k i * eVec i) =
            2 * ∑ i : Fin 3, Q k i * (Q.adjugate i j₀ / 2) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmod : Q.adjugate i j₀ = 2 * (Q.adjugate i j₀ / 2) + eVec i := by
          dsimp [eVec]; omega
        linear_combination Q k i * hmod
      rw [hsum_repr]
      rcases hdvd_adj with ⟨t, ht⟩
      refine ⟨t - ∑ i : Fin 3, Q k i * (Q.adjugate i j₀ / 2), ?_⟩
      linarith
    let y : 𝓞 K11a3 := ∑ k : Fin 3, (b₀3.repr z k / 2) • b₀3 k
    have h2y : (2 : ℤ) • y = z := by
      dsimp only [y]
      rw [Finset.smul_sum]
      calc
        ∑ k : Fin 3, (2 : ℤ) • ((b₀3.repr z k / 2) • b₀3 k)
            = ∑ k : Fin 3, (2 * (b₀3.repr z k / 2)) • b₀3 k := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [smul_smul]
        _ = ∑ k : Fin 3, (b₀3.repr z k) • b₀3 k := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Int.mul_ediv_cancel' (hrepr_z k)]
        _ = z := b₀3.sum_repr z
    have h2yK : (2 : K11a3) * (y : K11a3) =
        algebraMap ℚ K11a3 (eVec 0 : ℚ) + algebraMap ℚ K11a3 (eVec 1 : ℚ) * θ11 +
          algebraMap ℚ K11a3 (eVec 2 : ℚ) * θ11 ^ 2 := by
      have hK := congrArg (algebraMap (𝓞 K11a3) K11a3) h2y
      rw [map_zsmul, zsmul_eq_mul] at hK
      change (2 : K11a3) * (y : K11a3) = algebraMap (𝓞 K11a3) K11a3 (eVec 0 • xO 0 + eVec 1 • xO 1 + eVec 2 • xO 2) at hK
      rw [map_add, map_add, map_zsmul, map_zsmul, map_zsmul,
        zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul] at hK
      rw [hK]
      have hx0 : algebraMap (𝓞 K11a3) K11a3 (xO 0) = 1 := by
        change b11 0 = 1; simp [b11_apply]
      have hx1 : algebraMap (𝓞 K11a3) K11a3 (xO 1) = θ11 := by
        change b11 1 = θ11; simp [b11_apply]
      have hx2 : algebraMap (𝓞 K11a3) K11a3 (xO 2) = θ11 ^ 2 := by
        change b11 2 = θ11 ^ 2; simp [b11_apply]
      rw [hx0, hx1, hx2]
      simp only [map_intCast]
      ring
    obtain ⟨n, hn⟩ := K11a3_integral_norm y
    have hN : Algebra.norm ℚ ((2 : K11a3) * (y : K11a3)) = ((8 * n : ℤ) : ℚ) := by
      have h2eq : (2 : K11a3) = algebraMap ℚ K11a3 2 + algebraMap ℚ K11a3 0 * θ11 +
          algebraMap ℚ K11a3 0 * θ11 ^ 2 := by simp
      rw [map_mul, h2eq, K11a3_norm 2 0 0, ← hn]
      push_cast
      ring
    rw [h2yK, K11a3_norm] at hN
    have h8dvd : (8 : ℤ) ∣
        (eVec 0 ^ 3 + 2 * eVec 0 ^ 2 * eVec 1 + 4 * eVec 0 ^ 2 * eVec 2 +
          6 * eVec 0 * eVec 1 * eVec 2 + 8 * eVec 0 * eVec 2 ^ 2 -
          2 * eVec 1 ^ 3 - 4 * eVec 1 ^ 2 * eVec 2 + 4 * eVec 2 ^ 3) := by
      refine ⟨n, ?_⟩
      exact_mod_cast hN
    exact K11a3_no_half_integral (eVec 0) (eVec 1) (eVec 2)
      (he01 0) (he01 1) (he01 2) he_ne h8dvd
  have hd_pm1 : Q.det = 1 ∨ Q.det = -1 := by
    have hneg6 : -6 ≤ Q.det := hd_bounds.1
    have hpos6 : Q.det ≤ 6 := hd_bounds.2
    interval_cases h : Q.det
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr rfl
      | exact absurd (by decide : (2 : ℤ) ∣ _) hnot_two_dvd
      | (norm_num at hZ; omega)
  have hd2_one : Q.det ^ 2 = 1 := by rcases hd_pm1 with h | h <;> rw [h] <;> norm_num
  refine ⟨by nlinarith, fun y => ?_⟩
  let P : Matrix (Fin 3) (Fin 3) ℤ := Q.det • Q.adjugate
  have hQP : Q * P = 1 := by
    dsimp [P]
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, ← sq, hd2_one, one_smul]
  let w : Fin 3 → ℤ := fun i => ∑ j : Fin 3, P i j * b₀3.repr y j
  have hy_eq : ∑ i : Fin 3, w i • xO i = y := by
    calc
      ∑ i : Fin 3, w i • xO i
          = ∑ i : Fin 3, w i • ∑ k : Fin 3, b₀3.repr (xO i) k • b₀3 k := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [b₀3.sum_repr (xO i)]
      _ = ∑ i : Fin 3, ∑ k : Fin 3, (Q k i * w i) • b₀3 k := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [smul_smul, mul_comm]
      _ = ∑ k : Fin 3, (∑ i : Fin 3, Q k i * w i) • b₀3 k := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_smul]
      _ = ∑ k : Fin 3, b₀3.repr y k • b₀3 k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              congr 1
              calc
                ∑ i : Fin 3, Q k i * (∑ j : Fin 3, P i j * b₀3.repr y j)
                    = ∑ j : Fin 3, (∑ i : Fin 3, Q k i * P i j) * b₀3.repr y j := by
                        simp_rw [Finset.mul_sum]
                        rw [Finset.sum_comm]
                        refine Finset.sum_congr rfl fun j _ => ?_
                        rw [Finset.sum_mul]
                        refine Finset.sum_congr rfl fun i _ => by ring
                _ = ∑ j : Fin 3, (1 : Matrix (Fin 3) (Fin 3) ℤ) k j * b₀3.repr y j := by
                        refine Finset.sum_congr rfl fun j _ => ?_
                        change ((Q * P) k j) * _ = _
                        rw [hQP]
                _ = b₀3.repr y k := by
                        simp [Matrix.one_apply]
      _ = y := b₀3.sum_repr y
  refine ⟨w 0, w 1, w 2, ?_⟩
  have hK := congrArg (algebraMap (𝓞 K11a3) K11a3) hy_eq.symm
  rw [map_sum, Fin.sum_univ_three] at hK
  simp only [map_zsmul, zsmul_eq_mul] at hK
  change (y : K11a3) = (w 0 : K11a3) * (xO 0 : K11a3) +
      (w 1 : K11a3) * (xO 1 : K11a3) + (w 2 : K11a3) * (xO 2 : K11a3) at hK
  rw [hK]
  have hx0 : (xO 0 : K11a3) = 1 := by change b11 0 = 1; simp [b11_apply]
  have hx1 : (xO 1 : K11a3) = θ11 := by change b11 1 = θ11; simp [b11_apply]
  have hx2 : (xO 2 : K11a3) = θ11 ^ 2 := by change b11 2 = θ11 ^ 2; simp [b11_apply]
  rw [hx0, hx1, hx2]
  simp only [map_intCast]
  ring

theorem K11a3_discr_eq_neg_44 : NumberField.discr K11a3 = -44 := by
  have he : Nonempty (Module.Free.ChooseBasisIndex ℤ (𝓞 K11a3) ≃ Fin 3) :=
    ⟨Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_basis (NumberField.integralBasis K11a3), K11a3_finrank,
        Fintype.card_fin])⟩
  obtain ⟨e⟩ := he
  exact (K11a3_discr_and_basis_aux
    (NumberField.RingOfIntegers.basis K11a3)
    (NumberField.integralBasis K11a3)
    (fun i => NumberField.integralBasis_apply K11a3 i)
    (NumberField.coe_discr K11a3).symm e).1

theorem K11a3_ringOfIntegers_basis_power (y : 𝓞 K11a3) :
    ∃ a b c : ℤ,
      (y : K11a3) = algebraMap ℚ K11a3 a + algebraMap ℚ K11a3 b * θ11 +
        algebraMap ℚ K11a3 c * θ11 ^ 2 := by
  have he : Nonempty (Module.Free.ChooseBasisIndex ℤ (𝓞 K11a3) ≃ Fin 3) :=
    ⟨Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_basis (NumberField.integralBasis K11a3), K11a3_finrank,
        Fintype.card_fin])⟩
  obtain ⟨e⟩ := he
  exact (K11a3_discr_and_basis_aux
    (NumberField.RingOfIntegers.basis K11a3)
    (NumberField.integralBasis K11a3)
    (fun i => NumberField.integralBasis_apply K11a3 i)
    (NumberField.coe_discr K11a3).symm e).2 y

private lemma exists_real_root11 :
    ∃ r : ℝ, r ^ 3 - 2 * r ^ 2 + 2 = 0 := by
  let g : ℝ → ℝ := fun t => t ^ 3 - 2 * t ^ 2 + 2
  have hg : ContinuousOn g (Set.Icc (-1 : ℝ) 0) := by
    fun_prop
  have hmem : (0 : ℝ) ∈ Set.Icc (g (-1)) (g 0) := by
    dsimp [g]
    norm_num
  obtain ⟨r, _, hr⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hg hmem
  exact ⟨r, hr⟩

private noncomputable def σ11_root : ℝ :=
  Classical.choose exists_real_root11

private lemma σ11_root_eq : σ11_root ^ 3 - 2 * σ11_root ^ 2 + 2 = 0 :=
  Classical.choose_spec exists_real_root11

/-- The unique real embedding `σ11 : K11a3 →+* ℝ`. -/
noncomputable def σ11 : K11a3 →+* ℝ :=
  AdjoinRoot.lift (algebraMap ℚ ℝ) σ11_root (by
    change (X ^ 3 - 2 * X ^ 2 + 2 : Polynomial ℚ).eval₂ (algebraMap ℚ ℝ) σ11_root = 0
    simpa only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_ofNat] using σ11_root_eq)

private lemma σ11_θ11 : σ11 θ11 = σ11_root := by
  dsimp [σ11, θ11]
  exact AdjoinRoot.lift_root _

private lemma σ11_θ11_lt : σ11 θ11 < -2 / 3 := by
  have hid : (3 * σ11 θ11 + 2) * (3 * σ11 θ11 - 4) ^ 2 + 22 =
      27 * ((σ11 θ11) ^ 3 - 2 * (σ11 θ11) ^ 2 + 2) := by ring
  have h0 : (σ11 θ11) ^ 3 - 2 * (σ11 θ11) ^ 2 + 2 = 0 := by
    rw [σ11_θ11]
    exact σ11_root_eq
  rw [h0, mul_zero] at hid
  have hsq : 0 ≤ (3 * σ11 θ11 - 4) ^ 2 := sq_nonneg _
  nlinarith

private lemma σ11_u11_pos : 0 < σ11 u11 := by
  have h : σ11 u11 = 1 - σ11 θ11 := by
    dsimp [u11]
    rw [map_sub, map_one]
  linarith [σ11_θ11_lt]

private lemma σ11_τ11_lt : σ11 τ11 < -1 / 3 := by
  have h : σ11 τ11 = σ11 θ11 / 2 := by
    dsimp [τ11]
    rw [map_div₀, map_ofNat]
  linarith [σ11_θ11_lt]

private lemma σ11_W11a1_x_sub_τ11_pos {xP yP : ℚ}
    (hns : W11a1.toAffine.Nonsingular xP yP) :
    0 < σ11 (algebraMap ℚ K11a3 xP - τ11) := by
  have heqn : yP ^ 2 + yP = xP ^ 3 - xP ^ 2 := by
    have h := (W11a1.toAffine.equation_iff xP yP).mp ((W11a1.toAffine.nonsingular_iff xP yP).mp hns).1
    simp only [W11a1] at h
    linear_combination h
  have h2y_ne : 2 * yP + 1 ≠ 0 := W11a1_no_two_torsion_coord hns
  have hpsi_pos : (0 : ℝ) < ((2 * yP + 1 : ℚ) : ℝ) ^ 2 := by
    exact_mod_cast sq_pos_of_ne_zero h2y_ne
  have hpsi_eq : ((2 * yP + 1 : ℚ) : ℝ) ^ 2 = 4 * (xP : ℝ) ^ 3 - 4 * (xP : ℝ) ^ 2 + 1 := by
    exact_mod_cast (by linear_combination 4 * heqn : (2 * yP + 1) ^ 2 = 4 * xP ^ 3 - 4 * xP ^ 2 + 1)
  have hτ_cubic : 4 * (σ11 τ11) ^ 3 - 4 * (σ11 τ11) ^ 2 + 1 = 0 := by
    have h0 := congrArg σ11 τ11_cubic_eq
    rw [map_add, map_sub, map_pow, map_pow, map_zero, map_div₀, map_one, map_ofNat] at h0
    linarith
  have hfact :
      4 * (xP : ℝ) ^ 3 - 4 * (xP : ℝ) ^ 2 + 1 =
        ((xP : ℝ) - σ11 τ11) *
          ((2 * (xP : ℝ) + σ11 τ11 - 1) ^ 2 + (3 * σ11 τ11 + 1) * (σ11 τ11 - 1)) := by
    linear_combination hτ_cubic
  have hquad_pos : 0 < (2 * (xP : ℝ) + σ11 τ11 - 1) ^ 2 + (3 * σ11 τ11 + 1) * (σ11 τ11 - 1) := by
    have h1 : 0 ≤ (2 * (xP : ℝ) + σ11 τ11 - 1) ^ 2 := sq_nonneg _
    have h2 : 0 < (3 * σ11 τ11 + 1) * (σ11 τ11 - 1) := by nlinarith [σ11_τ11_lt]
    linarith
  have hdiff_pos : 0 < (xP : ℝ) - σ11 τ11 := by
    rw [hpsi_eq, hfact] at hpsi_pos
    exact (mul_pos_iff_of_pos_right hquad_pos).mp hpsi_pos
  have hmap : σ11 (algebraMap ℚ K11a3 xP - τ11) = (xP : ℝ) - σ11 τ11 := by
    rw [map_sub]
    congr 1
    dsimp [σ11]
    rw [AdjoinRoot.lift_of]
    rfl
  rw [hmap]
  exact hdiff_pos

/-- The ramified prime above `11` in `𝓞 K11a3`: `ϖ11 = 3 - 4θ11 + 2θ11²` with norm `11`. -/
def ϖ11 : K11a3 := 3 - 4 * θ11 + 2 * θ11 ^ 2

lemma ϖ11_isIntegral : IsIntegral ℤ ϖ11 := by
  dsimp [ϖ11]
  refine IsIntegral.add (IsIntegral.sub (isIntegral_intCast11 3) ?_) ?_
  · exact IsIntegral.mul (isIntegral_intCast11 4) θ11_isIntegral
  · exact IsIntegral.mul (isIntegral_intCast11 2) (θ11_isIntegral.pow 2)

def ϖ11_O : 𝓞 K11a3 := ⟨ϖ11, ϖ11_isIntegral⟩

theorem ϖ11_norm : Algebra.norm ℚ ϖ11 = 11 := by
  have heq : ϖ11 = algebraMap ℚ K11a3 3 + algebraMap ℚ K11a3 (-4) * θ11 +
      algebraMap ℚ K11a3 2 * θ11 ^ 2 := by
    dsimp [ϖ11]
    simp only [map_ofNat, map_neg]
    ring
  rw [heq, K11a3_norm 3 (-4) 2]
  norm_num

private lemma ϖ11_irreducible : Irreducible ϖ11_O := by
  rw [irreducible_iff]
  refine ⟨fun hu => ?_, fun x y hxy => ?_⟩
  · have h1 := (K11a3_isUnit_iff_normNat11_eq_one ϖ11_O).mp hu
    have h11 : normNat11 ϖ11_O = 11 := by
      apply Nat.cast_injective (R := ℚ)
      rw [normNat11_coe]
      change |Algebra.norm ℚ ϖ11| = 11
      rw [ϖ11_norm]
      norm_num
    omega
  · have hmul : normNat11 x * normNat11 y = 11 := by
      rw [← normNat11_mul, ← hxy]
      apply Nat.cast_injective (R := ℚ)
      rw [normNat11_coe]
      change |Algebra.norm ℚ ϖ11| = 11
      rw [ϖ11_norm]
      norm_num
    have h11p : Nat.Prime 11 := by norm_num
    have hdvd11 : 11 ∣ normNat11 x * normNat11 y := ⟨1, by rw [hmul, mul_one]⟩
    rcases h11p.dvd_mul.mp hdvd11 with hx | hy
    · have hle : 11 ≤ normNat11 x := Nat.le_of_dvd (by
        by_contra h0
        have : normNat11 x = 0 := by omega
        rw [this, zero_mul] at hmul; omega) hx
      have hy1 : normNat11 y = 1 := by nlinarith
      exact Or.inr ((K11a3_isUnit_iff_normNat11_eq_one y).mpr hy1)
    · have hle : 11 ≤ normNat11 y := Nat.le_of_dvd (by
        by_contra h0
        have : normNat11 y = 0 := by omega
        rw [this, mul_zero] at hmul; omega) hy
      have hx1 : normNat11 x = 1 := by nlinarith
      exact Or.inl ((K11a3_isUnit_iff_normNat11_eq_one x).mpr hx1)

private lemma ϖ11_dvd_θ11_sub_5 : ϖ11 * (-3 - θ11 + 2 * θ11 ^ 2) = θ11 - 5 := by
  dsimp [ϖ11]
  have hcalc : (3 - 4 * θ11 + 2 * θ11 ^ 2) * (-3 - θ11 + 2 * θ11 ^ 2) =
      4 * θ11 ^ 4 - 10 * θ11 ^ 3 + 4 * θ11 ^ 2 + 9 * θ11 - 9 := by ring
  rw [hcalc, θ11_pow_three, θ11_pow_four]
  ring

private lemma ϖ11_dvd_int_of_dvd {k : ℤ} (h : ϖ11_O ∣ (k : 𝓞 K11a3)) : (11 : ℤ) ∣ k := by
  rcases h with ⟨y, hy⟩
  have hK := congrArg (algebraMap (𝓞 K11a3) K11a3) hy
  change (k : K11a3) = ϖ11 * (y : K11a3) at hK
  obtain ⟨n, hn⟩ := K11a3_integral_norm y
  have hNorm : Algebra.norm ℚ (k : K11a3) = ((11 * n : ℤ) : ℚ) := by
    rw [hK, map_mul, ϖ11_norm, ← hn]
    push_cast
    ring
  have hk3 : Algebra.norm ℚ (k : K11a3) = ((k ^ 3 : ℤ) : ℚ) := by
    have heq : (k : K11a3) = algebraMap ℚ K11a3 (k : ℚ) + algebraMap ℚ K11a3 0 * θ11 +
        algebraMap ℚ K11a3 0 * θ11 ^ 2 := by
      simp [algebraMap_int_eq]
    rw [heq, K11a3_norm (k : ℚ) 0 0]
    push_cast
    ring
  rw [hk3] at hNorm
  have hZ : k ^ 3 = 11 * n := Int.cast_injective hNorm
  have h11p : Prime (11 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  exact h11p.dvd_of_dvd_pow ⟨n, hZ⟩

theorem u11_not_square : ¬ ∃ z : 𝓞 K11a3, u11_unit.val = z ^ 2 := by
  rintro ⟨z, hz⟩
  obtain ⟨a, b, e, hz_eq⟩ := K11a3_ringOfIntegers_basis_power z
  let θ11_O : 𝓞 K11a3 := ⟨θ11, θ11_isIntegral⟩
  let cofO : 𝓞 K11a3 := ⟨-3 - θ11 + 2 * θ11 ^ 2, by
    refine IsIntegral.add (IsIntegral.sub (IsIntegral.neg (isIntegral_intCast11 3)) θ11_isIntegral)
      (IsIntegral.mul (isIntegral_intCast11 2) (θ11_isIntegral.pow 2))⟩
  have hϖ_sub5 : ϖ11_O * cofO = θ11_O - 5 := by
    ext
    exact ϖ11_dvd_θ11_sub_5
  have hdvd_sub5 : ϖ11_O ∣ θ11_O - 5 := ⟨cofO, hϖ_sub5.symm⟩
  let k : ℤ := a + 5 * b + 25 * e
  have hz_sub_k : z - (k : 𝓞 K11a3) = (θ11_O - 5) *
      ((b : 𝓞 K11a3) + (e : 𝓞 K11a3) * (θ11_O + 5)) := by
    ext
    push_cast
    change (z : K11a3) - (k : K11a3) = (θ11 - 5) * ((b : K11a3) + (e : K11a3) * (θ11 + 5))
    rw [hz_eq]
    dsimp [k]
    simp only [algebraMap_int_eq, map_intCast]
    push_cast
    ring
  have hdvd_zk : ϖ11_O ∣ z - (k : 𝓞 K11a3) := by
    rw [hz_sub_k]
    exact dvd_mul_of_dvd_left hdvd_sub5 _
  have hdvd_z2_k2 : ϖ11_O ∣ z ^ 2 - (k : 𝓞 K11a3) ^ 2 := by
    rw [show z ^ 2 - (k : 𝓞 K11a3) ^ 2 = (z - (k : 𝓞 K11a3)) * (z + (k : 𝓞 K11a3)) by ring]
    exact dvd_mul_of_dvd_left hdvd_zk _
  have hu_add4 : u11_unit.val + (4 : 𝓞 K11a3) = -(θ11_O - 5) := by
    ext
    change u11 + 4 = -(θ11 - 5)
    dsimp [u11]
    ring
  have hdvd_u4 : ϖ11_O ∣ u11_unit.val + (4 : 𝓞 K11a3) := by
    rw [hu_add4]
    exact dvd_neg.mpr hdvd_sub5
  have hdvd_k4 : ϖ11_O ∣ ((k ^ 2 + 4 : ℤ) : 𝓞 K11a3) := by
    have heq : ((k ^ 2 + 4 : ℤ) : 𝓞 K11a3) = (u11_unit.val + 4) - (z ^ 2 - (k : 𝓞 K11a3) ^ 2) := by
      rw [← hz]
      push_cast
      ring
    rw [heq]
    exact dvd_sub hdvd_u4 hdvd_z2_k2
  have h11_dvd : (11 : ℤ) ∣ k ^ 2 + 4 := ϖ11_dvd_int_of_dvd hdvd_k4
  have h11_nat : ((11 : ℕ) : ℤ) ∣ k ^ 2 + 4 := by simpa using h11_dvd
  have hmod : ((k : ZMod 11) ^ 2 + 4) = 0 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h11_nat
    simpa using h11_nat
  have hno : ∀ x : ZMod 11, x ^ 2 + 4 ≠ 0 := by decide
  exact hno (k : ZMod 11) hmod

theorem K11a3_unit_coset_decomp (u : (𝓞 K11a3)ˣ) :
    ∃ v : (𝓞 K11a3)ˣ,
      u = v ^ 2 ∨ u = -v ^ 2 ∨ u = u11_unit * v ^ 2 ∨ u = -(u11_unit * v ^ 2) := by
  have hOdd : Odd (Module.finrank ℚ K11a3) := by rw [K11a3_finrank]; exact ⟨1, rfl⟩
  let i₀ : Fin (NumberField.Units.rank K11a3) := ⟨0, by rw [K11a3_unit_rank_eq_one]; norm_num⟩
  let ε : (𝓞 K11a3)ˣ := NumberField.Units.fundSystem K11a3 i₀
  have hprod_eq : ∀ η : Fin (NumberField.Units.rank K11a3) → ℤ,
      (∏ i, NumberField.Units.fundSystem K11a3 i ^ η i) = ε ^ η i₀ := by
    intro η
    refine Finset.prod_eq_single i₀ (fun i _ hi => ?_) (fun h => absurd (Finset.mem_univ i₀) h)
    exfalso
    apply hi
    ext
    have hr := K11a3_unit_rank_eq_one
    omega
  obtain ⟨⟨ζ₀, η₀⟩, hU11, -⟩ := NumberField.Units.exist_unique_eq_mul_prod K11a3 u11_unit
  rw [hprod_eq] at hU11
  have hζ₀ : (ζ₀ : (𝓞 K11a3)ˣ) = 1 ∨ (ζ₀ : (𝓞 K11a3)ˣ) = -1 :=
    NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank hOdd ζ₀
  let m : ℤ := η₀ i₀
  have hm_odd : Odd m := by
    by_contra hEven
    rw [Int.not_odd_iff_even] at hEven
    obtain ⟨t, ht⟩ := hEven
    have hεm : ε ^ m = (ε ^ t) ^ 2 := by
      change ε ^ m = (ε ^ t) ^ 2
      rw [ht, zpow_add, sq]
    rw [hεm] at hU11
    rcases hζ₀ with h1 | h1
    · rw [h1, one_mul] at hU11
      exact u11_not_square ⟨((ε ^ t : (𝓞 K11a3)ˣ) : 𝓞 K11a3), by
        simpa using congrArg Units.val hU11⟩
    · rw [h1, neg_one_mul] at hU11
      have hK : u11 = -((ε ^ t : (𝓞 K11a3)ˣ) : K11a3) ^ 2 := by
        have hv := congrArg (fun x : (𝓞 K11a3)ˣ => ((x : 𝓞 K11a3) : K11a3)) hU11
        simpa [Units.val_neg] using hv
      have hR := congrArg σ11 hK
      rw [map_neg, map_pow] at hR
      have hsq : 0 ≤ (σ11 ((ε ^ t : (𝓞 K11a3)ˣ) : K11a3)) ^ 2 := sq_nonneg _
      linarith [σ11_u11_pos]
  obtain ⟨t, ht⟩ := hm_odd
  obtain ⟨⟨ζ, η⟩, hu, -⟩ := NumberField.Units.exist_unique_eq_mul_prod K11a3 u
  rw [hprod_eq] at hu
  have hζ : (ζ : (𝓞 K11a3)ˣ) = 1 ∨ (ζ : (𝓞 K11a3)ˣ) = -1 :=
    NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank hOdd ζ
  let k : ℤ := η i₀
  rcases Int.even_or_odd k with ⟨s, hs⟩ | ⟨s, hs⟩
  · refine ⟨ε ^ s, ?_⟩
    have hεk : ε ^ k = (ε ^ s) ^ 2 := by change ε ^ k = _; rw [hs, zpow_add, sq]
    rw [hεk] at hu
    rcases hζ with h1 | h1
    · left; simpa [h1] using hu
    · right; left; simpa [h1] using hu
  · refine ⟨ε ^ (s - t), ?_⟩
    have hεk : ε ^ k = ε ^ m * (ε ^ (s - t)) ^ 2 := by
      have hk_eq : k = m + ((s - t) + (s - t)) := by
        change k = m + _ at *; omega
      change ε ^ k = _
      rw [hk_eq, zpow_add, zpow_add, sq]
    have hεm : ε ^ m = (ζ₀ : (𝓞 K11a3)ˣ)⁻¹ * u11_unit := by
      rw [hU11, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [hεk, hεm] at hu
    rcases hζ with h1 | h1 <;> rcases hζ₀ with h2 | h2
    · right; right; left
      simp only [h1, h2, inv_one, one_mul] at hu; exact hu
    · right; right; right
      simp only [h1, h2, inv_neg, inv_one, one_mul, neg_mul] at hu; exact hu
    · right; right; right
      simp only [h1, h2, inv_one, one_mul, neg_one_mul, neg_mul] at hu; exact hu
    · right; right; left
      simp only [h1, h2, inv_neg, inv_one, neg_mul, neg_one_mul, neg_neg, one_mul] at hu; exact hu

private lemma int_coprime_bezout {a b : ℤ} (h : a.natAbs.Coprime b.natAbs) :
    ∃ r s : ℤ, r * a + s * b = 1 := by
  have hgcd : (a.gcd b : ℤ) = a * a.gcdA b + b * a.gcdB b := Int.gcd_eq_gcd_ab a b
  have h1 : a.gcd b = 1 := h
  rw [h1, Nat.cast_one] at hgcd
  refine ⟨a.gcdA b, a.gcdB b, ?_⟩
  linarith

private lemma K11a3_exists_irreducible_dvd (n : ℕ) :
    ∀ x : 𝓞 K11a3, normNat11 x = n → x ≠ 0 → ¬ IsUnit x → ∃ p : 𝓞 K11a3, Irreducible p ∧ p ∣ x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x hnx hx0 hxU
    by_cases hirr : Irreducible x
    · exact ⟨x, hirr, dvd_rfl⟩
    · rw [irreducible_iff] at hirr
      have hfac : ∃ a b : 𝓞 K11a3, x = a * b ∧ ¬ IsUnit a ∧ ¬ IsUnit b := by
        by_contra hnone
        apply hirr
        refine ⟨hxU, fun a b hab => ?_⟩
        by_contra hor
        exact hnone ⟨a, b, hab, fun ha => hor (Or.inl ha), fun hb => hor (Or.inr hb)⟩
      rcases hfac with ⟨a, b, hxab, haU, hbU⟩
      have ha0 : a ≠ 0 := fun h => by subst h; rw [zero_mul] at hxab; exact hx0 hxab
      have hb0 : b ≠ 0 := fun h => by subst h; rw [mul_zero] at hxab; exact hx0 hxab
      have hnb_gt : 1 < normNat11 b := by
        have hb_pos := normNat11_pos hb0
        have hb_ne1 : normNat11 b ≠ 1 := fun h => hbU ((K11a3_isUnit_iff_normNat11_eq_one b).mpr h)
        omega
      have hna_pos := normNat11_pos ha0
      have hna_lt : normNat11 a < n := by
        rw [← hnx, hxab, normNat11_mul]
        nlinarith
      obtain ⟨p, hp_irr, hp_dvd⟩ := ih (normNat11 a) hna_lt a rfl ha0 haU
      exact ⟨p, hp_irr, dvd_trans hp_dvd ⟨b, hxab⟩⟩

private lemma K11a3_ufd_coprime_mul_eq_sq_gen (n : ℕ) :
    ∀ a b wO : 𝓞 K11a3,
      normNat11 a = n →
      wO ≠ 0 →
      a * b = wO ^ 2 →
      (∀ q : 𝓞 K11a3, Prime q → q ∣ a → q ∣ b → False) →
      ∃ (u : (𝓞 K11a3)ˣ) (s : 𝓞 K11a3), a = (u : 𝓞 K11a3) * s ^ 2 := by
  letI : IsPrincipalIdealRing (𝓞 K11a3) := K11a3_isPID
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b wO hna hwO hmul hcop
    by_cases haU : IsUnit a
    · exact ⟨haU.unit, 1, by simp⟩
    · have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hmul; exact pow_ne_zero 2 hwO hmul.symm
      obtain ⟨p, hp_irr, hp_dvd⟩ := K11a3_exists_irreducible_dvd n a hna ha0 haU
      have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
      rcases hp_dvd with ⟨a', rfl⟩
      have hpw : p ∣ wO := hp.dvd_of_dvd_pow ⟨a' * b, by rw [← hmul, mul_assoc]⟩
      rcases hpw with ⟨w'O, hw'O⟩
      have hp_ne : p ≠ 0 := hp.ne_zero
      have hab_eq : a' * b = p * w'O ^ 2 := by
        apply mul_left_cancel₀ hp_ne
        calc
          p * (a' * b) = (p * a') * b := by ring
          _ = wO ^ 2 := hmul
          _ = (p * w'O) ^ 2 := by rw [hw'O]
          _ = p * (p * w'O ^ 2) := by ring
      have hpa' : p ∣ a' := by
        rcases hp.dvd_or_dvd ⟨w'O ^ 2, hab_eq⟩ with h | h
        · exact h
        · exact False.elim (hcop p hp ⟨a', rfl⟩ h)
      rcases hpa' with ⟨a'', rfl⟩
      have hab'' : a'' * b = w'O ^ 2 := by
        apply mul_left_cancel₀ hp_ne
        linear_combination hab_eq
      have hw'O_ne : w'O ≠ 0 := fun h => by
        rw [h, mul_zero] at hw'O
        exact hwO hw'O
      have hnorm_p_ge : 2 ≤ normNat11 p := by
        have hp_pos := normNat11_pos hp_ne
        have hp_ne1 : normNat11 p ≠ 1 := fun h =>
          hp_irr.not_isUnit ((K11a3_isUnit_iff_normNat11_eq_one p).mpr h)
        omega
      have ha''_ne : a'' ≠ 0 := fun h => by
        rw [h, zero_mul] at hab''
        exact pow_ne_zero 2 hw'O_ne hab''.symm
      have ha''_pos := normNat11_pos ha''_ne
      have h1 : 2 * normNat11 a'' ≤ normNat11 p * normNat11 a'' := Nat.mul_le_mul_right _ hnorm_p_ge
      have h2 : 2 * (2 * normNat11 a'') ≤ normNat11 p * (normNat11 p * normNat11 a'') :=
        le_trans (Nat.mul_le_mul_left 2 h1) (Nat.mul_le_mul_right _ hnorm_p_ge)
      have hna''_lt : normNat11 a'' < n := by
        rw [← hna, normNat11_mul, normNat11_mul]
        omega
      have hcop'' : ∀ q : 𝓞 K11a3, Prime q → q ∣ a'' → q ∣ b → False := fun q hq hqa hqb =>
        hcop q hq (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hqa p) p) hqb
      obtain ⟨u, s, hs⟩ := ih (normNat11 a'') hna''_lt a'' b w'O rfl hw'O_ne hab'' hcop''
      refine ⟨u, p * s, ?_⟩
      rw [hs]
      ring

private lemma w11_mod_121_obstruction {m c : ℤ}
    (hm_mod : (11 : ℤ) ∣ m - 8 * c ^ 2)
    (h121 : (121 : ℤ) ∣ 4 * m ^ 3 - 4 * m ^ 2 * c ^ 2 + c ^ 6) :
    (11 : ℤ) ∣ c := by
  rcases hm_mod with ⟨t, ht⟩
  have hm : m = 8 * c ^ 2 + 11 * t := by linarith
  have hid :
      4 * m ^ 3 - 4 * m ^ 2 * c ^ 2 + c ^ 6 =
        121 * (14 * c ^ 6 + 64 * t * c ^ 4 + 92 * t ^ 2 * c ^ 2 + 44 * t ^ 3) + 99 * c ^ 6 := by
    rw [hm]
    ring
  rw [hid] at h121
  have h121_99 : (121 : ℤ) ∣ 99 * c ^ 6 := by
    rcases h121 with ⟨k, hk⟩
    exact ⟨k - (14 * c ^ 6 + 64 * t * c ^ 4 + 92 * t ^ 2 * c ^ 2 + 44 * t ^ 3), by linarith⟩
  have h11_9 : (11 : ℤ) ∣ 9 * c ^ 6 := by
    rcases h121_99 with ⟨k, hk⟩
    exact ⟨k, by linarith⟩
  have h11p : Prime (11 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by norm_num)
  have h11c6 : (11 : ℤ) ∣ c ^ 6 := (h11p.dvd_mul.mp h11_9).resolve_left (by decide)
  exact h11p.dvd_of_dvd_pow h11c6

private lemma K11a3_alpha_unit_square_elim
    {α_O : 𝓞 K11a3} {c₀ c₁' c₂ : ℤ}
    (hα_eq : (α_O : K11a3) =
      algebraMap ℚ K11a3 (c₀ : ℚ) + algebraMap ℚ K11a3 (2 * (c₁' : ℚ)) * θ11 +
        algebraMap ℚ K11a3 (c₂ : ℚ) * θ11 ^ 2)
    (hc₀_odd : c₀ % 2 = 1)
    (hσ_pos : 0 < σ11 (α_O : K11a3))
    (hfactor : ∃ (u : (𝓞 K11a3)ˣ) (s : 𝓞 K11a3), α_O = (u : 𝓞 K11a3) * s ^ 2) :
    ∃ s' : 𝓞 K11a3, (α_O : K11a3) = (s' : K11a3) ^ 2 := by
  obtain ⟨u, s, hu⟩ := hfactor
  obtain ⟨v, hv⟩ := K11a3_unit_coset_decomp u
  rcases hv with rfl | rfl | rfl | rfl
  · refine ⟨v * s, ?_⟩
    have hK := congrArg (algebraMap (𝓞 K11a3) K11a3) hu
    simpa [mul_pow, mul_assoc] using hK
  · exfalso
    have hK : (α_O : K11a3) = -(((v : 𝓞 K11a3) * s : 𝓞 K11a3) : K11a3) ^ 2 := by
      have h0 := congrArg (algebraMap (𝓞 K11a3) K11a3) hu
      simpa [Units.val_neg, mul_pow, mul_assoc] using h0
    have hR := congrArg σ11 hK
    rw [map_neg, map_pow] at hR
    have hsq : 0 ≤ (σ11 (((v : 𝓞 K11a3) * s : 𝓞 K11a3) : K11a3)) ^ 2 := sq_nonneg _
    linarith
  · exfalso
    let s' : 𝓞 K11a3 := (v : 𝓞 K11a3) * s
    have hK : (α_O : K11a3) = u11 * (s' : K11a3) ^ 2 := by
      have h0 := congrArg (algebraMap (𝓞 K11a3) K11a3) hu
      simpa [s', mul_pow, mul_assoc] using h0
    obtain ⟨a, b, e, hs_eq⟩ := K11a3_ringOfIntegers_basis_power s'
    have hpow5 : θ11 ^ 5 = 6 * θ11 ^ 2 - 4 * θ11 - 8 := by
      calc
        θ11 ^ 5 = θ11 * θ11 ^ 4 := by ring
        _ = θ11 * (4 * θ11 ^ 2 - 2 * θ11 - 4) := by rw [θ11_pow_four]
        _ = 4 * θ11 ^ 3 - 2 * θ11 ^ 2 - 4 * θ11 := by ring
        _ = 4 * (2 * θ11 ^ 2 - 2) - 2 * θ11 ^ 2 - 4 * θ11 := by rw [θ11_pow_three]
        _ = 6 * θ11 ^ 2 - 4 * θ11 - 8 := by ring
    have hc0_map :
        algebraMap ℚ K11a3 ((a : ℚ) ^ 2 + 2 * (b : ℚ) ^ 2 + 4 * (a : ℚ) * (e : ℚ) +
            4 * (b : ℚ) * (e : ℚ) + 4 * (e : ℚ) ^ 2) =
          algebraMap ℚ K11a3 (a : ℚ) ^ 2 + 2 * algebraMap ℚ K11a3 (b : ℚ) ^ 2 +
            4 * algebraMap ℚ K11a3 (a : ℚ) * algebraMap ℚ K11a3 (e : ℚ) +
            4 * algebraMap ℚ K11a3 (b : ℚ) * algebraMap ℚ K11a3 (e : ℚ) +
            4 * algebraMap ℚ K11a3 (e : ℚ) ^ 2 := by
      simp only [map_add, map_mul, map_pow, map_ofNat]
    have hc1_map :
        algebraMap ℚ K11a3 (-(a : ℚ) ^ 2 + 2 * ((a : ℚ) * (b : ℚ) + 2 * (b : ℚ) * (e : ℚ) + (e : ℚ) ^ 2)) =
          -algebraMap ℚ K11a3 (a : ℚ) ^ 2 +
            2 * (algebraMap ℚ K11a3 (a : ℚ) * algebraMap ℚ K11a3 (b : ℚ) +
              2 * algebraMap ℚ K11a3 (b : ℚ) * algebraMap ℚ K11a3 (e : ℚ) +
              algebraMap ℚ K11a3 (e : ℚ) ^ 2) := by
      simp only [map_add, map_neg, map_mul, map_pow, map_ofNat]
    have hc2_map :
        algebraMap ℚ K11a3 (-((b : ℚ) ^ 2 + 2 * (a : ℚ) * (b : ℚ) + 2 * (a : ℚ) * (e : ℚ) +
            4 * (b : ℚ) * (e : ℚ) + 2 * (e : ℚ) ^ 2)) =
          -(algebraMap ℚ K11a3 (b : ℚ) ^ 2 +
              2 * algebraMap ℚ K11a3 (a : ℚ) * algebraMap ℚ K11a3 (b : ℚ) +
              2 * algebraMap ℚ K11a3 (a : ℚ) * algebraMap ℚ K11a3 (e : ℚ) +
              4 * algebraMap ℚ K11a3 (b : ℚ) * algebraMap ℚ K11a3 (e : ℚ) +
              2 * algebraMap ℚ K11a3 (e : ℚ) ^ 2) := by
      simp only [map_add, map_neg, map_mul, map_pow, map_ofNat]
    have hus2 : u11 * (s' : K11a3) ^ 2 =
        algebraMap ℚ K11a3 ((a : ℚ) ^ 2 + 2 * (b : ℚ) ^ 2 + 4 * (a : ℚ) * (e : ℚ) +
          4 * (b : ℚ) * (e : ℚ) + 4 * (e : ℚ) ^ 2) +
        algebraMap ℚ K11a3 (-(a : ℚ) ^ 2 + 2 * ((a : ℚ) * (b : ℚ) + 2 * (b : ℚ) * (e : ℚ) + (e : ℚ) ^ 2)) *
          θ11 +
        algebraMap ℚ K11a3 (-((b : ℚ) ^ 2 + 2 * (a : ℚ) * (b : ℚ) + 2 * (a : ℚ) * (e : ℚ) +
          4 * (b : ℚ) * (e : ℚ) + 2 * (e : ℚ) ^ 2)) * θ11 ^ 2 := by
      rw [hs_eq, hc0_map, hc1_map, hc2_map]
      dsimp [u11]
      let x₀ := algebraMap ℚ K11a3 (a : ℚ)
      let x₁ := algebraMap ℚ K11a3 (b : ℚ)
      let x₂ := algebraMap ℚ K11a3 (e : ℚ)
      change (1 - θ11) * (x₀ + x₁ * θ11 + x₂ * θ11 ^ 2) ^ 2 =
        x₀ ^ 2 + 2 * x₁ ^ 2 + 4 * x₀ * x₂ + 4 * x₁ * x₂ + 4 * x₂ ^ 2 +
        (-x₀ ^ 2 + 2 * (x₀ * x₁ + 2 * x₁ * x₂ + x₂ ^ 2)) * θ11 +
        (-(x₁ ^ 2 + 2 * x₀ * x₁ + 2 * x₀ * x₂ + 4 * x₁ * x₂ + 2 * x₂ ^ 2)) * θ11 ^ 2
      calc
        (1 - θ11) * (x₀ + x₁ * θ11 + x₂ * θ11 ^ 2) ^ 2
            = (x₀ ^ 2 + 2 * x₀ * x₁ * θ11 + (x₁ ^ 2 + 2 * x₀ * x₂) * θ11 ^ 2 +
                2 * x₁ * x₂ * θ11 ^ 3 + x₂ ^ 2 * θ11 ^ 4) -
              (x₀ ^ 2 * θ11 + 2 * x₀ * x₁ * θ11 ^ 2 + (x₁ ^ 2 + 2 * x₀ * x₂) * θ11 ^ 3 +
                2 * x₁ * x₂ * θ11 ^ 4 + x₂ ^ 2 * θ11 ^ 5) := by ring
        _ = _ := by rw [θ11_pow_three, θ11_pow_four, hpow5]; ring
    rw [hα_eq, hus2] at hK
    have hd0_map :
        algebraMap ℚ K11a3 ((c₀ : ℚ) - ((a : ℚ) ^ 2 + 2 * (b : ℚ) ^ 2 + 4 * (a : ℚ) * (e : ℚ) +
            4 * (b : ℚ) * (e : ℚ) + 4 * (e : ℚ) ^ 2)) =
          algebraMap ℚ K11a3 (c₀ : ℚ) - algebraMap ℚ K11a3 ((a : ℚ) ^ 2 + 2 * (b : ℚ) ^ 2 +
            4 * (a : ℚ) * (e : ℚ) + 4 * (b : ℚ) * (e : ℚ) + 4 * (e : ℚ) ^ 2) := by
      rw [map_sub]
    have hd1_map :
        algebraMap ℚ K11a3 (2 * (c₁' : ℚ) - (-(a : ℚ) ^ 2 + 2 * ((a : ℚ) * (b : ℚ) +
            2 * (b : ℚ) * (e : ℚ) + (e : ℚ) ^ 2))) =
          algebraMap ℚ K11a3 (2 * (c₁' : ℚ)) - algebraMap ℚ K11a3 (-(a : ℚ) ^ 2 +
            2 * ((a : ℚ) * (b : ℚ) + 2 * (b : ℚ) * (e : ℚ) + (e : ℚ) ^ 2)) := by
      rw [map_sub]
    have hd2_map :
        algebraMap ℚ K11a3 ((c₂ : ℚ) + ((b : ℚ) ^ 2 + 2 * (a : ℚ) * (b : ℚ) + 2 * (a : ℚ) * (e : ℚ) +
            4 * (b : ℚ) * (e : ℚ) + 2 * (e : ℚ) ^ 2)) =
          algebraMap ℚ K11a3 (c₂ : ℚ) - algebraMap ℚ K11a3 (-((b : ℚ) ^ 2 + 2 * (a : ℚ) * (b : ℚ) +
            2 * (a : ℚ) * (e : ℚ) + 4 * (b : ℚ) * (e : ℚ) + 2 * (e : ℚ) ^ 2)) := by
      have hsub_eq : (c₂ : ℚ) + ((b : ℚ) ^ 2 + 2 * (a : ℚ) * (b : ℚ) + 2 * (a : ℚ) * (e : ℚ) +
            4 * (b : ℚ) * (e : ℚ) + 2 * (e : ℚ) ^ 2) =
          (c₂ : ℚ) - (-((b : ℚ) ^ 2 + 2 * (a : ℚ) * (b : ℚ) + 2 * (a : ℚ) * (e : ℚ) +
            4 * (b : ℚ) * (e : ℚ) + 2 * (e : ℚ) ^ 2)) := by ring
      rw [hsub_eq, map_sub]
    have hdiff :
        algebraMap ℚ K11a3 ((c₀ : ℚ) - ((a : ℚ) ^ 2 + 2 * (b : ℚ) ^ 2 + 4 * (a : ℚ) * (e : ℚ) +
            4 * (b : ℚ) * (e : ℚ) + 4 * (e : ℚ) ^ 2)) +
        algebraMap ℚ K11a3 (2 * (c₁' : ℚ) - (-(a : ℚ) ^ 2 + 2 * ((a : ℚ) * (b : ℚ) +
            2 * (b : ℚ) * (e : ℚ) + (e : ℚ) ^ 2))) * θ11 +
        algebraMap ℚ K11a3 ((c₂ : ℚ) + ((b : ℚ) ^ 2 + 2 * (a : ℚ) * (b : ℚ) + 2 * (a : ℚ) * (e : ℚ) +
            4 * (b : ℚ) * (e : ℚ) + 2 * (e : ℚ) ^ 2)) * θ11 ^ 2 = 0 := by
      rw [hd0_map, hd1_map, hd2_map]
      linear_combination hK
    obtain ⟨hc0, hc1, _⟩ := b11_lin_indep hdiff
    have hc0Q : (c₀ : ℚ) = ((a ^ 2 + 2 * b ^ 2 + 4 * a * e + 4 * b * e + 4 * e ^ 2 : ℤ) : ℚ) := by
      push_cast
      linarith
    have hc1Q : ((2 * c₁' : ℤ) : ℚ) = ((-a ^ 2 + 2 * (a * b + 2 * b * e + e ^ 2) : ℤ) : ℚ) := by
      push_cast
      linarith
    have hc0Z : c₀ = a ^ 2 + 2 * b ^ 2 + 4 * a * e + 4 * b * e + 4 * e ^ 2 :=
      Int.cast_injective hc0Q
    have hc1Z : 2 * c₁' = -a ^ 2 + 2 * (a * b + 2 * b * e + e ^ 2) :=
      Int.cast_injective hc1Q
    have ha2_even : (2 : ℤ) ∣ a ^ 2 := ⟨a * b + 2 * b * e + e ^ 2 - c₁', by linarith⟩
    have hc0_even : (2 : ℤ) ∣ c₀ := by
      rcases ha2_even with ⟨k, hk⟩
      exact ⟨k + b ^ 2 + 2 * a * e + 2 * b * e + 2 * e ^ 2, by linarith⟩
    rcases hc0_even with ⟨k, hk⟩
    omega
  · exfalso
    have hK : (α_O : K11a3) = -(u11 * (((v : 𝓞 K11a3) * s : 𝓞 K11a3) : K11a3) ^ 2) := by
      have h0 := congrArg (algebraMap (𝓞 K11a3) K11a3) hu
      simpa [Units.val_neg, mul_pow, mul_assoc] using h0
    have hR := congrArg σ11 hK
    rw [map_neg, map_mul, map_pow] at hR
    have hsq : 0 ≤ (σ11 (((v : 𝓞 K11a3) * s : 𝓞 K11a3) : K11a3)) ^ 2 := sq_nonneg _
    have hu_pos := σ11_u11_pos
    nlinarith

private lemma W11a3_case1_isSquare
    {xP yP : ℚ} (hns : W11a1.toAffine.Nonsingular xP yP)
    {m w : ℤ} {c : ℕ}
    (hc_pos : 0 < c)
    (hm_cop_c : m.natAbs.Coprime c)
    (hw_sq : w ^ 2 = 4 * m ^ 3 - 4 * m ^ 2 * (c : ℤ) ^ 2 + (c : ℤ) ^ 6)
    (hw_ne : w ≠ 0)
    (hx_eq : xP = (m : ℚ) / (c : ℚ) ^ 2)
    (hc_odd : (c : ℤ) % 2 = 1)
    (hw_odd : ¬ (2 : ℤ) ∣ w) :
    ∃ α : K11a3, α ^ 2 = algebraMap ℚ K11a3 xP - τ11 := by
  let cZ : ℤ := c
  have hcZ_pos : 0 < cZ := Int.natCast_pos.mpr hc_pos
  have hc_K_ne : (cZ : K11a3) ≠ 0 := Int.cast_ne_zero.mpr hcZ_pos.ne'
  have hθ_ne : θ11 ≠ 0 := by
    intro h0
    have h := θ11_cubic_eq
    rw [h0] at h
    norm_num at h
  let θ11_O : 𝓞 K11a3 := ⟨θ11, θ11_isIntegral⟩
  let cofO : 𝓞 K11a3 := ⟨-3 - θ11 + 2 * θ11 ^ 2, by
    refine IsIntegral.add (IsIntegral.sub (IsIntegral.neg (isIntegral_intCast11 3)) θ11_isIntegral)
      (IsIntegral.mul (isIntegral_intCast11 2) (θ11_isIntegral.pow 2))⟩
  have hϖ_sub5 : ϖ11_O * cofO = θ11_O - 5 := by ext; exact ϖ11_dvd_θ11_sub_5
  have hdvd_sub5 : ϖ11_O ∣ θ11_O - 5 := ⟨cofO, hϖ_sub5.symm⟩
  let unit1O : 𝓞 K11a3 := ⟨θ11 ^ 2 - 1, IsIntegral.sub (θ11_isIntegral.pow 2) isIntegral_one⟩
  let unit2O : 𝓞 K11a3 := ⟨-θ11 ^ 2 + 2 * θ11 - 1,
    IsIntegral.sub (IsIntegral.add (IsIntegral.neg (θ11_isIntegral.pow 2))
      (IsIntegral.mul (isIntegral_intCast11 2) θ11_isIntegral)) isIntegral_one⟩
  have hunit12 : unit1O * unit2O = 1 := by
    ext
    change (θ11 ^ 2 - 1) * (-θ11 ^ 2 + 2 * θ11 - 1) = 1
    have hcalc : (θ11 ^ 2 - 1) * (-θ11 ^ 2 + 2 * θ11 - 1) =
        -(θ11 ^ 4) + 2 * θ11 ^ 3 - 2 * θ11 + 1 := by ring
    rw [hcalc, θ11_pow_three, θ11_pow_four]
    ring
  let AO : 𝓞 K11a3 := (m : 𝓞 K11a3) * (2 * θ11_O - θ11_O ^ 2) - (cZ : 𝓞 K11a3) ^ 2
  let BO : 𝓞 K11a3 := 2 * θ11_O * (m : 𝓞 K11a3) ^ 2 +
    (θ11_O ^ 2 - 2 * θ11_O) * (m : 𝓞 K11a3) * (cZ : 𝓞 K11a3) ^ 2 - (cZ : 𝓞 K11a3) ^ 4
  let α_O : 𝓞 K11a3 := unit1O * AO
  let β_O : 𝓞 K11a3 := unit2O * BO
  have hAB_K : (AO : K11a3) * (BO : K11a3) = (w : K11a3) ^ 2 := by
    have hK_w : (w : K11a3) ^ 2 =
        4 * (m : K11a3) ^ 3 - 4 * (m : K11a3) ^ 2 * (cZ : K11a3) ^ 2 + (cZ : K11a3) ^ 6 := by
      exact_mod_cast hw_sq
    have h1 :
        ((m : K11a3) * (2 * θ11 - θ11 ^ 2) - (cZ : K11a3) ^ 2) *
          (2 * θ11 * (m : K11a3) ^ 2 + (θ11 ^ 2 - 2 * θ11) * (m : K11a3) * (cZ : K11a3) ^ 2 -
            (cZ : K11a3) ^ 4) =
        (4 * θ11 ^ 2 - 2 * θ11 ^ 3) * (m : K11a3) ^ 3 -
          (θ11 ^ 4 - 4 * θ11 ^ 3 + 4 * θ11 ^ 2 + 2 * θ11) * (m : K11a3) ^ 2 * (cZ : K11a3) ^ 2 +
          (cZ : K11a3) ^ 6 := by ring
    have hcalc :
        ((m : K11a3) * (2 * θ11 - θ11 ^ 2) - (cZ : K11a3) ^ 2) *
          (2 * θ11 * (m : K11a3) ^ 2 + (θ11 ^ 2 - 2 * θ11) * (m : K11a3) * (cZ : K11a3) ^ 2 -
            (cZ : K11a3) ^ 4) =
        4 * (m : K11a3) ^ 3 - 4 * (m : K11a3) ^ 2 * (cZ : K11a3) ^ 2 + (cZ : K11a3) ^ 6 := by
      linear_combination h1 - 2 * (m : K11a3) ^ 3 * θ11_pow_three - (m : K11a3) ^ 2 * (cZ : K11a3) ^ 2 * θ11_pow_four +
        4 * (m : K11a3) ^ 2 * (cZ : K11a3) ^ 2 * θ11_pow_three
    change ((m : K11a3) * (2 * θ11 - θ11 ^ 2) - (cZ : K11a3) ^ 2) *
        (2 * θ11 * (m : K11a3) ^ 2 + (θ11 ^ 2 - 2 * θ11) * (m : K11a3) * (cZ : K11a3) ^ 2 -
          (cZ : K11a3) ^ 4) = (w : K11a3) ^ 2
    rw [hcalc, hK_w]
  have hαβ : α_O * β_O = (w : 𝓞 K11a3) ^ 2 := by
    ext
    calc
      ((α_O * β_O : 𝓞 K11a3) : K11a3) =
          ((unit1O * unit2O : 𝓞 K11a3) : K11a3) * ((AO : K11a3) * (BO : K11a3)) := by
        dsimp [α_O, β_O]; push_cast; ring
      _ = (1 : K11a3) * (w : K11a3) ^ 2 := by rw [hunit12, hAB_K]; simp
      _ = ((w : 𝓞 K11a3) ^ 2 : K11a3) := by simp
  have hα_K : (α_O : K11a3) = (cZ : K11a3) ^ 2 + 0 * θ11 + ((m : K11a3) - (cZ : K11a3) ^ 2) * θ11 ^ 2 := by
    dsimp [α_O, unit1O, AO, θ11_O]
    have h1 : (θ11 ^ 2 - 1) * ((m : K11a3) * (2 * θ11 - θ11 ^ 2) - (cZ : K11a3) ^ 2) =
        (m : K11a3) * (2 * θ11 ^ 3 - θ11 ^ 4 - 2 * θ11 + θ11 ^ 2) - (θ11 ^ 2 - 1) * (cZ : K11a3) ^ 2 := by ring
    change (θ11 ^ 2 - 1) * ((m : K11a3) * (2 * θ11 - θ11 ^ 2) - (cZ : K11a3) ^ 2) = _
    linear_combination h1 + 2 * (m : K11a3) * θ11_pow_three - (m : K11a3) * θ11_pow_four
  have hsub_eq : algebraMap ℚ K11a3 xP - τ11 = (α_O : K11a3) / (θ11 * (cZ : K11a3)) ^ 2 := by
    have hx_map : algebraMap ℚ K11a3 xP = (m : K11a3) / (cZ : K11a3) ^ 2 := by
      rw [hx_eq, map_div₀, map_pow]
      push_cast
      rfl
    rw [hx_map, hα_K]
    dsimp [τ11]
    have hmul_ne : θ11 * (cZ : K11a3) ≠ 0 := mul_ne_zero hθ_ne hc_K_ne
    rw [eq_div_iff (pow_ne_zero 2 hmul_ne)]
    have hdistrib : ((m : K11a3) / (cZ : K11a3) ^ 2 - θ11 / 2) * (θ11 * (cZ : K11a3)) ^ 2 =
        (m : K11a3) * θ11 ^ 2 - (θ11 / 2) * θ11 ^ 2 * (cZ : K11a3) ^ 2 := by
      calc
        ((m : K11a3) / (cZ : K11a3) ^ 2 - θ11 / 2) * (θ11 * (cZ : K11a3)) ^ 2
            = ((m : K11a3) / (cZ : K11a3) ^ 2) * (cZ : K11a3) ^ 2 * θ11 ^ 2 -
              (θ11 / 2) * θ11 ^ 2 * (cZ : K11a3) ^ 2 := by ring
        _ = (m : K11a3) * θ11 ^ 2 - (θ11 / 2) * θ11 ^ 2 * (cZ : K11a3) ^ 2 := by
              rw [div_mul_cancel₀ _ (pow_ne_zero 2 hc_K_ne)]
    rw [hdistrib]
    apply mul_left_cancel₀ (two_ne_zero : (2 : K11a3) ≠ 0)
    have hθ3 : (2 : K11a3) * ((θ11 / 2) * θ11 ^ 2 * (cZ : K11a3) ^ 2) = θ11 ^ 3 * (cZ : K11a3) ^ 2 := by
      calc
        (2 : K11a3) * ((θ11 / 2) * θ11 ^ 2 * (cZ : K11a3) ^ 2)
            = (2 * (θ11 / 2)) * θ11 ^ 2 * (cZ : K11a3) ^ 2 := by ring
        _ = θ11 * θ11 ^ 2 * (cZ : K11a3) ^ 2 := by rw [mul_div_cancel₀ _ two_ne_zero]
        _ = θ11 ^ 3 * (cZ : K11a3) ^ 2 := by ring
    calc
      (2 : K11a3) * ((m : K11a3) * θ11 ^ 2 - (θ11 / 2) * θ11 ^ 2 * (cZ : K11a3) ^ 2)
          = 2 * (m : K11a3) * θ11 ^ 2 - θ11 ^ 3 * (cZ : K11a3) ^ 2 := by rw [mul_sub, hθ3]; ring
      _ = 2 * (m : K11a3) * θ11 ^ 2 - (2 * θ11 ^ 2 - 2) * (cZ : K11a3) ^ 2 := by rw [θ11_pow_three]
      _ = 2 * ((cZ : K11a3) ^ 2 + 0 * θ11 + ((m : K11a3) - (cZ : K11a3) ^ 2) * θ11 ^ 2) := by ring
  have hcop_αβ : ∀ q : 𝓞 K11a3, Prime q → q ∣ α_O → q ∣ β_O → False := by
    intro q hq hqα hqβ
    have hqA : q ∣ AO := by
      have h1 : AO = unit2O * α_O := by dsimp [α_O]; rw [← mul_assoc, mul_comm unit2O unit1O, hunit12, one_mul]
      rw [h1]; exact dvd_mul_of_dvd_right hqα _
    have hqB : q ∣ BO := by
      have h1 : BO = unit1O * β_O := by dsimp [β_O]; rw [← mul_assoc, hunit12, one_mul]
      rw [h1]; exact dvd_mul_of_dvd_right hqβ _
    have hqw : q ∣ (w : 𝓞 K11a3) :=
      hq.dvd_of_dvd_pow (dvd_trans hqα ⟨β_O, hαβ.symm⟩)
    have hq2 : ¬ q ∣ (2 : 𝓞 K11a3) := by
      intro h2
      have hcop_2w : (2 : ℤ).natAbs.Coprime w.natAbs := by
        have : Nat.Coprime 2 w.natAbs := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (fun h =>
          hw_odd (Int.ofNat_dvd_left.mpr h))
        simpa using this
      obtain ⟨r, s, hrs⟩ := int_coprime_bezout hcop_2w
      have hq1 : q ∣ (1 : 𝓞 K11a3) := by
        have heq : (1 : 𝓞 K11a3) = (r : 𝓞 K11a3) * 2 + (s : 𝓞 K11a3) * (w : 𝓞 K11a3) := by
          exact_mod_cast hrs.symm
        rw [heq]
        exact dvd_add (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right hqw _)
      exact hq.not_unit (isUnit_of_dvd_one hq1)
    have hqθ : ¬ q ∣ θ11_O := by
      intro hθ
      apply hq2
      have h2eq : (2 : 𝓞 K11a3) = θ11_O * (2 * θ11_O - θ11_O ^ 2) := by
        ext; exact θ11_dvd_two.symm
      rw [h2eq]
      exact dvd_mul_of_dvd_left hθ _
    have hqm : ¬ q ∣ (m : 𝓞 K11a3) := by
      intro hm_dvd
      have hqc2 : q ∣ (cZ : 𝓞 K11a3) ^ 2 := by
        have heq : (cZ : 𝓞 K11a3) ^ 2 = (m : 𝓞 K11a3) * (2 * θ11_O - θ11_O ^ 2) - AO := by
          dsimp [AO]; ring
        rw [heq]
        exact dvd_sub (dvd_mul_of_dvd_left hm_dvd _) hqA
      have hqc : q ∣ (cZ : 𝓞 K11a3) := hq.dvd_of_dvd_pow hqc2
      obtain ⟨r, s, hrs⟩ := int_coprime_bezout (a := m) (b := cZ) (by simpa [cZ] using hm_cop_c)
      have hq1 : q ∣ (1 : 𝓞 K11a3) := by
        have heq : (1 : 𝓞 K11a3) = (r : 𝓞 K11a3) * m + (s : 𝓞 K11a3) * cZ := by
          exact_mod_cast hrs.symm
        rw [heq]
        exact dvd_add (dvd_mul_of_dvd_right hm_dvd _) (dvd_mul_of_dvd_right hqc _)
      exact hq.not_unit (isUnit_of_dvd_one hq1)
    have hBA_rel : BO - (m : 𝓞 K11a3) ^ 2 * (2 * θ11_O * ϖ11_O) =
        AO * (2 * (m : 𝓞 K11a3) * (2 * θ11_O - θ11_O ^ 2) + (cZ : 𝓞 K11a3) ^ 2) := by
      ext
      have hϖ34 : 3 * θ11 - 4 = θ11 * ϖ11 := by
        dsimp [ϖ11]
        have hc : θ11 * (3 - 4 * θ11 + 2 * θ11 ^ 2) = 3 * θ11 - 4 * θ11 ^ 2 + 2 * θ11 ^ 3 := by ring
        rw [hc, θ11_pow_three]; ring
      have h2sq : (2 * θ11 - θ11 ^ 2) ^ 2 = 4 - 2 * θ11 := by
        have hc : (2 * θ11 - θ11 ^ 2) ^ 2 = θ11 ^ 4 - 4 * θ11 ^ 3 + 4 * θ11 ^ 2 := by ring
        rw [hc, θ11_pow_three, θ11_pow_four]; ring
      change 2 * θ11 * (m : K11a3) ^ 2 + (θ11 ^ 2 - 2 * θ11) * (m : K11a3) * (cZ : K11a3) ^ 2 -
          (cZ : K11a3) ^ 4 - (m : K11a3) ^ 2 * (2 * θ11 * ϖ11) =
        ((m : K11a3) * (2 * θ11 - θ11 ^ 2) - (cZ : K11a3) ^ 2) *
          (2 * (m : K11a3) * (2 * θ11 - θ11 ^ 2) + (cZ : K11a3) ^ 2)
      linear_combination -2 * (m : K11a3) ^ 2 * h2sq + 2 * (m : K11a3) ^ 2 * hϖ34
    have hq_prod : q ∣ (m : 𝓞 K11a3) ^ 2 * (2 * θ11_O * ϖ11_O) := by
      have heq : (m : 𝓞 K11a3) ^ 2 * (2 * θ11_O * ϖ11_O) =
          BO - AO * (2 * (m : 𝓞 K11a3) * (2 * θ11_O - θ11_O ^ 2) + (cZ : 𝓞 K11a3) ^ 2) := by
        linear_combination -hBA_rel
      rw [heq]
      exact dvd_sub hqB (dvd_mul_of_dvd_left hqA _)
    have hqϖ : q ∣ ϖ11_O := by
      rcases hq.dvd_mul.mp hq_prod with hqm2 | hq2θϖ
      · exact absurd (hq.dvd_of_dvd_pow hqm2) hqm
      · rcases hq.dvd_mul.mp hq2θϖ with hq2θ | hqϖ
        · rcases hq.dvd_mul.mp hq2θ with hq2' | hqθ'
          · exact absurd hq2' hq2
          · exact absurd hqθ' hqθ
        · exact hqϖ
    have hϖq : ϖ11_O ∣ q := by
      rcases hqϖ with ⟨t, ht⟩
      rcases ϖ11_irreducible.isUnit_or_isUnit ht with hqU | htU
      · exact absurd hqU hq.not_unit
      · obtain ⟨u_t, hu_t⟩ := htU
        refine ⟨u_t⁻¹, ?_⟩
        have ht_val : t = (u_t : 𝓞 K11a3) := hu_t.symm
        calc
          q = q * 1 := (mul_one q).symm
          _ = q * ((u_t : 𝓞 K11a3) * (u_t⁻¹ : (𝓞 K11a3)ˣ)) := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          _ = (q * (u_t : 𝓞 K11a3)) * (u_t⁻¹ : (𝓞 K11a3)ˣ) := by ring
          _ = (q * t) * (u_t⁻¹ : (𝓞 K11a3)ˣ) := by rw [ht_val]
          _ = ϖ11_O * (u_t⁻¹ : (𝓞 K11a3)ˣ) := by rw [ht]
    have hϖA : ϖ11_O ∣ AO := dvd_trans hϖq hqA
    have hϖw : ϖ11_O ∣ (w : 𝓞 K11a3) := dvd_trans hϖq hqw
    have h11w : (11 : ℤ) ∣ w := ϖ11_dvd_int_of_dvd hϖw
    have h121 : (121 : ℤ) ∣ 4 * m ^ 3 - 4 * m ^ 2 * cZ ^ 2 + cZ ^ 6 := by
      rw [show 4 * m ^ 3 - 4 * m ^ 2 * cZ ^ 2 + cZ ^ 6 = w ^ 2 from hw_sq.symm]
      rcases h11w with ⟨k, hk⟩
      exact ⟨k ^ 2, by rw [hk]; ring⟩
    have hϖ_Aθ : ϖ11_O ∣ (2 * (m : 𝓞 K11a3) - (cZ : 𝓞 K11a3) ^ 2 * θ11_O) := by
      have heq : 2 * (m : 𝓞 K11a3) - (cZ : 𝓞 K11a3) ^ 2 * θ11_O = AO * θ11_O := by
        ext
        change 2 * (m : K11a3) - (cZ : K11a3) ^ 2 * θ11 =
            ((m : K11a3) * (2 * θ11 - θ11 ^ 2) - (cZ : K11a3) ^ 2) * θ11
        have hcalc : ((m : K11a3) * (2 * θ11 - θ11 ^ 2) - (cZ : K11a3) ^ 2) * θ11 =
            (m : K11a3) * (2 * θ11 ^ 2 - θ11 ^ 3) - (cZ : K11a3) ^ 2 * θ11 := by ring
        rw [hcalc, θ11_pow_three]
        ring
      rw [heq]
      exact dvd_mul_of_dvd_left hϖA _
    have hϖ_2m5 : ϖ11_O ∣ ((2 * m - 5 * cZ ^ 2 : ℤ) : 𝓞 K11a3) := by
      have heq : ((2 * m - 5 * cZ ^ 2 : ℤ) : 𝓞 K11a3) =
          (2 * (m : 𝓞 K11a3) - (cZ : 𝓞 K11a3) ^ 2 * θ11_O) + (cZ : 𝓞 K11a3) ^ 2 * (θ11_O - 5) := by
        push_cast; ring
      rw [heq]
      exact dvd_add hϖ_Aθ (dvd_mul_of_dvd_right hdvd_sub5 _)
    have h11_2m5 : (11 : ℤ) ∣ 2 * m - 5 * cZ ^ 2 := ϖ11_dvd_int_of_dvd hϖ_2m5
    have h11_m8 : (11 : ℤ) ∣ m - 8 * cZ ^ 2 := by
      rcases h11_2m5 with ⟨k, hk⟩
      refine ⟨6 * k - m + 2 * cZ ^ 2, ?_⟩
      linarith
    have h11c : (11 : ℤ) ∣ cZ := w11_mod_121_obstruction h11_m8 h121
    have h11m : (11 : ℤ) ∣ m := by
      rcases h11c with ⟨k, hk⟩
      rcases h11_m8 with ⟨t, ht⟩
      exact ⟨8 * k * cZ + t, by linarith [show cZ ^ 2 = cZ * (11 * k) by rw [hk]; ring]⟩
    have h11_nat_c : 11 ∣ c := Int.ofNat_dvd_left.mp (by simpa [cZ] using h11c)
    have h11_nat_m : 11 ∣ m.natAbs := Int.ofNat_dvd_left.mp h11m
    exact absurd (Nat.eq_one_of_dvd_one (hm_cop_c ▸ Nat.dvd_gcd h11_nat_m h11_nat_c)) (by norm_num)
  have hfactor := K11a3_ufd_coprime_mul_eq_sq_gen (normNat11 α_O) α_O β_O (w : 𝓞 K11a3) rfl
    (by
      intro h0
      have hK : (w : K11a3) = 0 := by simpa using congrArg (algebraMap (𝓞 K11a3) K11a3) h0
      exact hw_ne (Int.cast_injective (α := K11a3) (by simpa using hK)))
    hαβ hcop_αβ
  have hσ_α : 0 < σ11 (α_O : K11a3) := by
    have hpos := σ11_W11a1_x_sub_τ11_pos hns
    rw [hsub_eq, map_div₀, map_pow] at hpos
    have hden_ne : σ11 (θ11 * (cZ : K11a3)) ≠ 0 := by
      rw [map_mul, map_intCast]
      refine mul_ne_zero ?_ (Int.cast_ne_zero.mpr hcZ_pos.ne')
      intro h0
      have hcub := congrArg σ11 θ11_cubic_eq
      rw [map_add, map_sub, map_pow, map_mul, map_pow, map_ofNat, h0] at hcub
      norm_num at hcub
    have hden_pos : 0 < (σ11 (θ11 * (cZ : K11a3))) ^ 2 := sq_pos_of_ne_zero hden_ne
    exact (div_pos_iff.mp hpos).elim (fun h => h.1) (fun h => absurd h.2 (not_lt.mpr hden_pos.le))
  have hα_form : (α_O : K11a3) =
      algebraMap ℚ K11a3 ((cZ ^ 2 : ℤ) : ℚ) +
      algebraMap ℚ K11a3 (2 * ((0 : ℤ) : ℚ)) * θ11 +
      algebraMap ℚ K11a3 ((m - cZ ^ 2 : ℤ) : ℚ) * θ11 ^ 2 := by
    rw [hα_K]
    have h1 : algebraMap ℚ K11a3 ((cZ ^ 2 : ℤ) : ℚ) = (cZ : K11a3) ^ 2 := by simp
    have h2 : algebraMap ℚ K11a3 (2 * ((0 : ℤ) : ℚ)) = 0 := by simp
    have h3 : algebraMap ℚ K11a3 ((m - cZ ^ 2 : ℤ) : ℚ) = (m : K11a3) - (cZ : K11a3) ^ 2 := by simp
    rw [h1, h2, h3, zero_mul, add_zero]
  have hc2_odd : (cZ ^ 2) % 2 = 1 := by
    rw [sq, Int.mul_emod, hc_odd]
    decide
  obtain ⟨s', hs'⟩ := K11a3_alpha_unit_square_elim hα_form hc2_odd hσ_α hfactor
  refine ⟨(s' : K11a3) / (θ11 * (cZ : K11a3)), ?_⟩
  rw [hsub_eq, div_pow, hs']

private lemma W11a3_case2_isSquare
    {xP yP : ℚ} (hns : W11a1.toAffine.Nonsingular xP yP)
    {m u w : ℤ} {c : ℕ}
    (hc_pos : 0 < c)
    (hm_cop_c : m.natAbs.Coprime c)
    (hu_cop_c : u.natAbs.Coprime c)
    (hw_sq : w ^ 2 = 4 * m ^ 3 - 4 * m ^ 2 * (c : ℤ) ^ 2 + (c : ℤ) ^ 6)
    (hw_ne : w ≠ 0)
    (hw_def : w = 2 * u + (c : ℤ) ^ 3)
    (hx_eq : xP = (m : ℚ) / (c : ℚ) ^ 2)
    (hc_even : (c : ℤ) % 2 = 0) :
    ∃ α : K11a3, α ^ 2 = algebraMap ℚ K11a3 xP - τ11 := by
  let cZ : ℤ := c
  have hcZ_pos : 0 < cZ := Int.natCast_pos.mpr hc_pos
  have hc_K_ne : (cZ : K11a3) ≠ 0 := Int.cast_ne_zero.mpr hcZ_pos.ne'
  let θ11_O : 𝓞 K11a3 := ⟨θ11, θ11_isIntegral⟩
  let cofO : 𝓞 K11a3 := ⟨-3 - θ11 + 2 * θ11 ^ 2, by
    refine IsIntegral.add (IsIntegral.sub (IsIntegral.neg (isIntegral_intCast11 3)) θ11_isIntegral)
      (IsIntegral.mul (isIntegral_intCast11 2) (θ11_isIntegral.pow 2))⟩
  have hϖ_sub5 : ϖ11_O * cofO = θ11_O - 5 := by ext; exact ϖ11_dvd_θ11_sub_5
  have hdvd_sub5 : ϖ11_O ∣ θ11_O - 5 := ⟨cofO, hϖ_sub5.symm⟩
  let c₁ : ℤ := cZ / 2
  have hc_eq : cZ = 2 * c₁ := by dsimp [c₁]; omega
  have hm_odd : m % 2 = 1 := by
    by_contra hme
    have hm2 : (2 : ℤ) ∣ m := ⟨m / 2, by omega⟩
    have hm_nat : 2 ∣ m.natAbs := Int.ofNat_dvd_left.mp hm2
    have hc_nat : 2 ∣ c := Int.ofNat_dvd_left.mp ⟨c₁, by simpa [cZ] using hc_eq⟩
    exact absurd (Nat.eq_one_of_dvd_one (hm_cop_c ▸ Nat.dvd_gcd hm_nat hc_nat)) (by norm_num)
  have hu_odd : u % 2 = 1 := by
    by_contra hue
    have hu2 : (2 : ℤ) ∣ u := ⟨u / 2, by omega⟩
    have hu_nat : 2 ∣ u.natAbs := Int.ofNat_dvd_left.mp hu2
    have hc_nat : 2 ∣ c := Int.ofNat_dvd_left.mp ⟨c₁, by simpa [cZ] using hc_eq⟩
    exact absurd (Nat.eq_one_of_dvd_one (hu_cop_c ▸ Nat.dvd_gcd hu_nat hc_nat)) (by norm_num)
  let w₀ : ℤ := u + 4 * c₁ ^ 3
  have hw_eq : w = 2 * w₀ := by
    dsimp [w₀]
    rw [hw_def]
    change 2 * u + cZ ^ 3 = 2 * (u + 4 * c₁ ^ 3)
    rw [hc_eq]
    ring
  have hw₀_ne : w₀ ≠ 0 := fun h0 => hw_ne (by rw [hw_eq, h0, mul_zero])
  have hw₀_odd : ¬ (2 : ℤ) ∣ w₀ := by
    rintro ⟨k, hk⟩
    have hmod0 : (u + 4 * c₁ ^ 3) % 2 = 0 := by change w₀ % 2 = 0; rw [hk]; omega
    omega
  have hw₀_sq : w₀ ^ 2 = m ^ 3 - 4 * m ^ 2 * c₁ ^ 2 + 16 * c₁ ^ 6 := by
    have h4 : 4 * w₀ ^ 2 = 4 * (m ^ 3 - 4 * m ^ 2 * c₁ ^ 2 + 16 * c₁ ^ 6) := by
      calc
        4 * w₀ ^ 2 = w ^ 2 := by rw [hw_eq]; ring
        _ = 4 * m ^ 3 - 4 * m ^ 2 * cZ ^ 2 + cZ ^ 6 := hw_sq
        _ = 4 * m ^ 3 - 4 * m ^ 2 * (2 * c₁) ^ 2 + (2 * c₁) ^ 6 := by rw [hc_eq]
        _ = 4 * (m ^ 3 - 4 * m ^ 2 * c₁ ^ 2 + 16 * c₁ ^ 6) := by ring
    linarith
  let α_O : 𝓞 K11a3 := (m : 𝓞 K11a3) - 2 * (c₁ : 𝓞 K11a3) ^ 2 * θ11_O
  let β_O : 𝓞 K11a3 := (m : 𝓞 K11a3) ^ 2 +
    (2 * θ11_O - 4) * (c₁ : 𝓞 K11a3) ^ 2 * (m : 𝓞 K11a3) +
    (4 * θ11_O ^ 2 - 8 * θ11_O) * (c₁ : 𝓞 K11a3) ^ 4
  have hαβ : α_O * β_O = (w₀ : 𝓞 K11a3) ^ 2 := by
    ext
    have hK_w₀ : (w₀ : K11a3) ^ 2 =
        (m : K11a3) ^ 3 - 4 * (m : K11a3) ^ 2 * (c₁ : K11a3) ^ 2 + 16 * (c₁ : K11a3) ^ 6 := by
      exact_mod_cast hw₀_sq
    have h1 :
        ((m : K11a3) - 2 * (c₁ : K11a3) ^ 2 * θ11) *
          ((m : K11a3) ^ 2 + (2 * θ11 - 4) * (c₁ : K11a3) ^ 2 * (m : K11a3) +
            (4 * θ11 ^ 2 - 8 * θ11) * (c₁ : K11a3) ^ 4) =
        (m : K11a3) ^ 3 - 4 * (m : K11a3) ^ 2 * (c₁ : K11a3) ^ 2 -
          8 * (θ11 ^ 3 - 2 * θ11 ^ 2) * (c₁ : K11a3) ^ 6 := by ring
    have hcalc :
        ((m : K11a3) - 2 * (c₁ : K11a3) ^ 2 * θ11) *
          ((m : K11a3) ^ 2 + (2 * θ11 - 4) * (c₁ : K11a3) ^ 2 * (m : K11a3) +
            (4 * θ11 ^ 2 - 8 * θ11) * (c₁ : K11a3) ^ 4) =
        (m : K11a3) ^ 3 - 4 * (m : K11a3) ^ 2 * (c₁ : K11a3) ^ 2 + 16 * (c₁ : K11a3) ^ 6 := by
      linear_combination h1 - 8 * (c₁ : K11a3) ^ 6 * θ11_pow_three
    have h_coe_α : (α_O : K11a3) = (m : K11a3) - 2 * (c₁ : K11a3) ^ 2 * θ11 := by
      dsimp [α_O, θ11_O]; simp only [Subring.coe_sub, Subring.coe_mul, Subring.coe_pow]
      rw [show ((m : 𝓞 K11a3) : K11a3) = (m : K11a3) by change (algebraMap (𝓞 K11a3) K11a3) (m : 𝓞 K11a3) = _; rw [map_intCast],
          show ((c₁ : 𝓞 K11a3) : K11a3) = (c₁ : K11a3) by change (algebraMap (𝓞 K11a3) K11a3) (c₁ : 𝓞 K11a3) = _; rw [map_intCast],
          show ((2 : 𝓞 K11a3) : K11a3) = (2 : K11a3) by change (algebraMap (𝓞 K11a3) K11a3) (2 : 𝓞 K11a3) = _; rw [map_ofNat]]
      rfl
    have h_coe_β : (β_O : K11a3) = (m : K11a3) ^ 2 + (2 * θ11 - 4) * (c₁ : K11a3) ^ 2 * (m : K11a3) +
        (4 * θ11 ^ 2 - 8 * θ11) * (c₁ : K11a3) ^ 4 := by
      dsimp [β_O, θ11_O]; simp only [Subring.coe_add, Subring.coe_sub, Subring.coe_mul, Subring.coe_pow]
      rw [show ((m : 𝓞 K11a3) : K11a3) = (m : K11a3) by change (algebraMap (𝓞 K11a3) K11a3) (m : 𝓞 K11a3) = _; rw [map_intCast],
          show ((c₁ : 𝓞 K11a3) : K11a3) = (c₁ : K11a3) by change (algebraMap (𝓞 K11a3) K11a3) (c₁ : 𝓞 K11a3) = _; rw [map_intCast],
          show ((2 : 𝓞 K11a3) : K11a3) = (2 : K11a3) by change (algebraMap (𝓞 K11a3) K11a3) (2 : 𝓞 K11a3) = _; rw [map_ofNat],
          show ((4 : 𝓞 K11a3) : K11a3) = (4 : K11a3) by change (algebraMap (𝓞 K11a3) K11a3) (4 : 𝓞 K11a3) = _; rw [map_ofNat],
          show ((8 : 𝓞 K11a3) : K11a3) = (8 : K11a3) by change (algebraMap (𝓞 K11a3) K11a3) (8 : 𝓞 K11a3) = _; rw [map_ofNat]]
      rfl
    have h_coe_w : ((w₀ : 𝓞 K11a3) ^ 2 : K11a3) = (w₀ : K11a3) ^ 2 := by
      simp only [Subring.coe_pow]
      change ((algebraMap (𝓞 K11a3) K11a3) (w₀ : 𝓞 K11a3)) ^ 2 = _
      rw [map_intCast]
    change (α_O : K11a3) * (β_O : K11a3) = ((w₀ : 𝓞 K11a3) ^ 2 : K11a3)
    rw [h_coe_α, h_coe_β, h_coe_w, hcalc, hK_w₀]
  have hsub_eq : algebraMap ℚ K11a3 xP - τ11 = (α_O : K11a3) / (cZ : K11a3) ^ 2 := by
    have hx_map : algebraMap ℚ K11a3 xP = (m : K11a3) / (cZ : K11a3) ^ 2 := by
      rw [hx_eq, map_div₀, map_pow]
      push_cast
      rfl
    rw [hx_map]
    dsimp [τ11]
    have hcc : (cZ : K11a3) = 2 * (c₁ : K11a3) := by exact_mod_cast hc_eq
    rw [eq_div_iff (pow_ne_zero 2 hc_K_ne)]
    have h_coe_α : (α_O : K11a3) = (m : K11a3) - 2 * (c₁ : K11a3) ^ 2 * θ11 := by
      dsimp [α_O, θ11_O]; simp only [Subring.coe_sub, Subring.coe_mul, Subring.coe_pow]
      rw [show ((m : 𝓞 K11a3) : K11a3) = (m : K11a3) by change (algebraMap (𝓞 K11a3) K11a3) (m : 𝓞 K11a3) = _; rw [map_intCast],
          show ((c₁ : 𝓞 K11a3) : K11a3) = (c₁ : K11a3) by change (algebraMap (𝓞 K11a3) K11a3) (c₁ : 𝓞 K11a3) = _; rw [map_intCast],
          show ((2 : 𝓞 K11a3) : K11a3) = (2 : K11a3) by change (algebraMap (𝓞 K11a3) K11a3) (2 : 𝓞 K11a3) = _; rw [map_ofNat]]
      rfl
    rw [h_coe_α]
    calc
      ((m : K11a3) / (cZ : K11a3) ^ 2 - θ11 / 2) * (cZ : K11a3) ^ 2
          = ((m : K11a3) / (cZ : K11a3) ^ 2) * (cZ : K11a3) ^ 2 - (θ11 / 2) * (cZ : K11a3) ^ 2 := by ring
      _ = (m : K11a3) - (θ11 / 2) * (cZ : K11a3) ^ 2 := by rw [div_mul_cancel₀ _ (pow_ne_zero 2 hc_K_ne)]
      _ = (m : K11a3) - (θ11 / 2) * (2 * (c₁ : K11a3)) ^ 2 := by rw [hcc]
      _ = (m : K11a3) - (θ11 / 2 * 2) * (2 * (c₁ : K11a3) ^ 2) := by ring
      _ = (m : K11a3) - θ11 * (2 * (c₁ : K11a3) ^ 2) := by rw [div_mul_cancel₀ _ (two_ne_zero : (2 : K11a3) ≠ 0)]
      _ = (m : K11a3) - 2 * (c₁ : K11a3) ^ 2 * θ11 := by ring
  have hcop_αβ : ∀ q : 𝓞 K11a3, Prime q → q ∣ α_O → q ∣ β_O → False := by
    intro q hq hqα hqβ
    have hqw₀ : q ∣ (w₀ : 𝓞 K11a3) :=
      hq.dvd_of_dvd_pow (dvd_trans hqα ⟨β_O, hαβ.symm⟩)
    have hq2 : ¬ q ∣ (2 : 𝓞 K11a3) := by
      intro h2
      have hcop_2w₀ : (2 : ℤ).natAbs.Coprime w₀.natAbs := by
        have : Nat.Coprime 2 w₀.natAbs := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr (fun h =>
          hw₀_odd (Int.ofNat_dvd_left.mpr h))
        simpa using this
      obtain ⟨r, s, hrs⟩ := int_coprime_bezout hcop_2w₀
      have hq1 : q ∣ (1 : 𝓞 K11a3) := by
        have heq : (1 : 𝓞 K11a3) = (r : 𝓞 K11a3) * 2 + (s : 𝓞 K11a3) * (w₀ : 𝓞 K11a3) := by
          exact_mod_cast hrs.symm
        rw [heq]
        exact dvd_add (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right hqw₀ _)
      exact hq.not_unit (isUnit_of_dvd_one hq1)
    have hqθ : ¬ q ∣ θ11_O := by
      intro hθ
      apply hq2
      have h2eq : (2 : 𝓞 K11a3) = θ11_O * (2 * θ11_O - θ11_O ^ 2) := by
        ext; exact θ11_dvd_two.symm
      rw [h2eq]
      exact dvd_mul_of_dvd_left hθ _
    have hqc₁ : ¬ q ∣ (c₁ : 𝓞 K11a3) := by
      intro hc1_dvd
      have hqm : q ∣ (m : 𝓞 K11a3) := by
        have heq : (m : 𝓞 K11a3) = α_O + 2 * (c₁ : 𝓞 K11a3) ^ 2 * θ11_O := by
          dsimp [α_O]; ring
        rw [heq]
        exact dvd_add hqα (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow hc1_dvd (by norm_num)) _) _)
      have hc1_pos : 0 < c₁ := by
        have h2c1 : (0 : ℤ) < 2 * c₁ := by rw [← hc_eq]; exact hcZ_pos
        omega
      have hc1_eq : (c₁.natAbs : ℤ) = c₁ := Int.natAbs_of_nonneg hc1_pos.le
      have hc1_dvd_c : c₁.natAbs ∣ c := by
        refine ⟨2, ?_⟩
        have h1 : (c : ℤ) = (c₁.natAbs : ℤ) * 2 := by
          calc
            (c : ℤ) = cZ := rfl
            _ = 2 * c₁ := hc_eq
            _ = c₁ * 2 := mul_comm _ _
            _ = (c₁.natAbs : ℤ) * 2 := by rw [hc1_eq]
        exact_mod_cast h1
      have hm_cop_c₁ : m.natAbs.Coprime c₁.natAbs :=
        hm_cop_c.coprime_dvd_right hc1_dvd_c
      obtain ⟨r, s, hrs⟩ := int_coprime_bezout hm_cop_c₁
      have hq1 : q ∣ (1 : 𝓞 K11a3) := by
        have heq : (1 : 𝓞 K11a3) = (r : 𝓞 K11a3) * m + (s : 𝓞 K11a3) * c₁ := by
          exact_mod_cast hrs.symm
        rw [heq]
        exact dvd_add (dvd_mul_of_dvd_right hqm _) (dvd_mul_of_dvd_right hc1_dvd _)
      exact hq.not_unit (isUnit_of_dvd_one hq1)
    have hβα_rel : β_O - 4 * (c₁ : 𝓞 K11a3) ^ 4 * θ11_O ^ 2 * ϖ11_O =
        α_O * ((m : 𝓞 K11a3) + (4 * θ11_O - 4) * (c₁ : 𝓞 K11a3) ^ 2) := by
      ext
      have hϖ34 : 3 * θ11 - 4 = θ11 * ϖ11 := by
        dsimp [ϖ11]
        have hc : θ11 * (3 - 4 * θ11 + 2 * θ11 ^ 2) = 3 * θ11 - 4 * θ11 ^ 2 + 2 * θ11 ^ 3 := by ring
        rw [hc, θ11_pow_three]; ring
      change (m : K11a3) ^ 2 + (2 * θ11 - 4) * (c₁ : K11a3) ^ 2 * (m : K11a3) +
          (4 * θ11 ^ 2 - 8 * θ11) * (c₁ : K11a3) ^ 4 - 4 * (c₁ : K11a3) ^ 4 * θ11 ^ 2 * ϖ11 =
        ((m : K11a3) - 2 * (c₁ : K11a3) ^ 2 * θ11) *
          ((m : K11a3) + (4 * θ11 - 4) * (c₁ : K11a3) ^ 2)
      linear_combination 4 * (c₁ : K11a3) ^ 4 * θ11 * hϖ34
    have hq_prod : q ∣ 4 * (c₁ : 𝓞 K11a3) ^ 4 * θ11_O ^ 2 * ϖ11_O := by
      have heq : 4 * (c₁ : 𝓞 K11a3) ^ 4 * θ11_O ^ 2 * ϖ11_O =
          β_O - α_O * ((m : 𝓞 K11a3) + (4 * θ11_O - 4) * (c₁ : 𝓞 K11a3) ^ 2) := by
        linear_combination -hβα_rel
      rw [heq]
      exact dvd_sub hqβ (dvd_mul_of_dvd_left hqα _)
    have hqϖ : q ∣ ϖ11_O := by
      rcases hq.dvd_mul.mp hq_prod with hq4cθ | hqϖ
      · rcases hq.dvd_mul.mp hq4cθ with hq4c | hqθ2
        · rcases hq.dvd_mul.mp hq4c with hq4 | hqc4
          · exact absurd (hq.dvd_of_dvd_pow (by simpa [show (4 : 𝓞 K11a3) = 2 ^ 2 by norm_num] using hq4)) hq2
          · exact absurd (hq.dvd_of_dvd_pow hqc4) hqc₁
        · exact absurd (hq.dvd_of_dvd_pow hqθ2) hqθ
      · exact hqϖ
    have hϖq : ϖ11_O ∣ q := by
      rcases hqϖ with ⟨t, ht⟩
      rcases ϖ11_irreducible.isUnit_or_isUnit ht with hqU | htU
      · exact absurd hqU hq.not_unit
      · obtain ⟨u_t, hu_t⟩ := htU
        refine ⟨u_t⁻¹, ?_⟩
        have ht_val : t = (u_t : 𝓞 K11a3) := hu_t.symm
        calc
          q = q * 1 := (mul_one q).symm
          _ = q * ((u_t : 𝓞 K11a3) * (u_t⁻¹ : (𝓞 K11a3)ˣ)) := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          _ = (q * (u_t : 𝓞 K11a3)) * (u_t⁻¹ : (𝓞 K11a3)ˣ) := by ring
          _ = (q * t) * (u_t⁻¹ : (𝓞 K11a3)ˣ) := by rw [ht_val]
          _ = ϖ11_O * (u_t⁻¹ : (𝓞 K11a3)ˣ) := by rw [ht]
    have hϖα : ϖ11_O ∣ α_O := dvd_trans hϖq hqα
    have hϖw₀ : ϖ11_O ∣ (w₀ : 𝓞 K11a3) := dvd_trans hϖq hqw₀
    have h11w₀ : (11 : ℤ) ∣ w₀ := ϖ11_dvd_int_of_dvd hϖw₀
    have h11w : (11 : ℤ) ∣ w := by rw [hw_eq]; exact dvd_mul_of_dvd_right h11w₀ 2
    have h121 : (121 : ℤ) ∣ 4 * m ^ 3 - 4 * m ^ 2 * cZ ^ 2 + cZ ^ 6 := by
      rw [show 4 * m ^ 3 - 4 * m ^ 2 * cZ ^ 2 + cZ ^ 6 = w ^ 2 from hw_sq.symm]
      rcases h11w with ⟨k, hk⟩
      exact ⟨k ^ 2, by rw [hk]; ring⟩
    have hϖ_m10 : ϖ11_O ∣ ((m - 10 * c₁ ^ 2 : ℤ) : 𝓞 K11a3) := by
      have heq : ((m - 10 * c₁ ^ 2 : ℤ) : 𝓞 K11a3) =
          α_O + 2 * (c₁ : 𝓞 K11a3) ^ 2 * (θ11_O - 5) := by
        dsimp [α_O]; push_cast; ring
      rw [heq]
      exact dvd_add hϖα (dvd_mul_of_dvd_right hdvd_sub5 _)
    have h11_m10 : (11 : ℤ) ∣ m - 10 * c₁ ^ 2 := ϖ11_dvd_int_of_dvd hϖ_m10
    have h11_m8 : (11 : ℤ) ∣ m - 8 * cZ ^ 2 := by
      rcases h11_m10 with ⟨k, hk⟩
      refine ⟨k - 2 * c₁ ^ 2, ?_⟩
      rw [hc_eq]
      linarith
    have h11c : (11 : ℤ) ∣ cZ := w11_mod_121_obstruction h11_m8 h121
    have h11m : (11 : ℤ) ∣ m := by
      rcases h11c with ⟨k, hk⟩
      rcases h11_m8 with ⟨t, ht⟩
      exact ⟨8 * k * cZ + t, by linarith [show cZ ^ 2 = cZ * (11 * k) by rw [hk]; ring]⟩
    have h11_nat_c : 11 ∣ c := Int.ofNat_dvd_left.mp (by simpa [cZ] using h11c)
    have h11_nat_m : 11 ∣ m.natAbs := Int.ofNat_dvd_left.mp h11m
    exact absurd (Nat.eq_one_of_dvd_one (hm_cop_c ▸ Nat.dvd_gcd h11_nat_m h11_nat_c)) (by norm_num)
  have hfactor := K11a3_ufd_coprime_mul_eq_sq_gen (normNat11 α_O) α_O β_O (w₀ : 𝓞 K11a3) rfl
    (by
      intro h0
      have hK : (w₀ : K11a3) = 0 := by simpa using congrArg (algebraMap (𝓞 K11a3) K11a3) h0
      exact hw₀_ne (Int.cast_injective (α := K11a3) (by simpa using hK)))
    hαβ hcop_αβ
  have hσ_α : 0 < σ11 (α_O : K11a3) := by
    have hpos := σ11_W11a1_x_sub_τ11_pos hns
    rw [hsub_eq, map_div₀, map_pow] at hpos
    have hden_ne : σ11 (cZ : K11a3) ≠ 0 := by
      rw [map_intCast]
      exact Int.cast_ne_zero.mpr hcZ_pos.ne'
    have hden_pos : 0 < (σ11 (cZ : K11a3)) ^ 2 := sq_pos_of_ne_zero hden_ne
    exact (div_pos_iff.mp hpos).elim (fun h => h.1) (fun h => absurd h.2 (not_lt.mpr hden_pos.le))
  have hα_form : (α_O : K11a3) =
      algebraMap ℚ K11a3 (m : ℚ) +
      algebraMap ℚ K11a3 (2 * ((-c₁ ^ 2 : ℤ) : ℚ)) * θ11 +
      algebraMap ℚ K11a3 ((0 : ℤ) : ℚ) * θ11 ^ 2 := by
    have h_coe_α : (α_O : K11a3) = (m : K11a3) - 2 * (c₁ : K11a3) ^ 2 * θ11 := by
      dsimp [α_O, θ11_O]; simp only [Subring.coe_sub, Subring.coe_mul, Subring.coe_pow]
      rw [show ((m : 𝓞 K11a3) : K11a3) = (m : K11a3) by change (algebraMap (𝓞 K11a3) K11a3) (m : 𝓞 K11a3) = _; rw [map_intCast],
          show ((c₁ : 𝓞 K11a3) : K11a3) = (c₁ : K11a3) by change (algebraMap (𝓞 K11a3) K11a3) (c₁ : 𝓞 K11a3) = _; rw [map_intCast],
          show ((2 : 𝓞 K11a3) : K11a3) = (2 : K11a3) by change (algebraMap (𝓞 K11a3) K11a3) (2 : 𝓞 K11a3) = _; rw [map_ofNat]]
      rfl
    rw [h_coe_α]
    have h1 : algebraMap ℚ K11a3 (m : ℚ) = (m : K11a3) := by
      change (algebraMap ℚ K11a3) ((m : ℤ) : ℚ) = (m : K11a3)
      rw [← IsScalarTower.algebraMap_apply ℤ ℚ K11a3]
      rfl
    have h2 : algebraMap ℚ K11a3 (2 * ((-c₁ ^ 2 : ℤ) : ℚ)) = -2 * (c₁ : K11a3) ^ 2 := by
      change (algebraMap ℚ K11a3) (((2 * -c₁ ^ 2 : ℤ)) : ℚ) = -2 * (c₁ : K11a3) ^ 2
      rw [← IsScalarTower.algebraMap_apply ℤ ℚ K11a3]
      push_cast
      ring
    have h3 : algebraMap ℚ K11a3 ((0 : ℤ) : ℚ) = 0 := by
      change (algebraMap ℚ K11a3) (0 : ℚ) = 0
      rw [map_zero]
    rw [h1, h2, h3, zero_mul, add_zero]
    ring
  obtain ⟨s', hs'⟩ := K11a3_alpha_unit_square_elim hα_form hm_odd hσ_α hfactor
  refine ⟨(s' : K11a3) / (cZ : K11a3), ?_⟩
  rw [hsub_eq, div_pow, hs']

/-- **Unconditional Squareness Theorem on `E_{11a3}(ℚ)`**:
For every rational point `(xP, yP)` on `W11a1` (`11a3`), `xP - τ11` is a square in `K11a3`. -/
theorem W11a3_all_isSquare :
    ∀ (xP yP : ℚ) (hns : W11a1.toAffine.Nonsingular xP yP),
      ∃ α : K11a3, α ^ 2 = algebraMap ℚ K11a3 xP - τ11 := by
  intro xP yP hns
  let m : ℤ := xP.num
  let d : ℕ := xP.den
  let u : ℤ := yP.num
  let v : ℕ := yP.den
  have hd_pos : 0 < d := xP.den_pos
  have hv_pos : 0 < v := yP.den_pos
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hv_ne : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv_pos.ne'
  have heqn : yP ^ 2 + yP = xP ^ 3 - xP ^ 2 := by
    have h := (W11a1.toAffine.equation_iff xP yP).mp ((W11a1.toAffine.nonsingular_iff xP yP).mp hns).1
    simp only [W11a1] at h
    linear_combination h
  have hQeq : ((u * (u + (v : ℤ))) : ℚ) / (v : ℚ) ^ 2 =
      ((m ^ 2 * (m - (d : ℤ))) : ℚ) / (d : ℚ) ^ 3 := by
    have hx : xP = (m : ℚ) / (d : ℚ) := (Rat.num_div_den xP).symm
    have hy : yP = (u : ℚ) / (v : ℚ) := (Rat.num_div_den yP).symm
    rw [hx, hy] at heqn
    calc
      ((u * (u + (v : ℤ))) : ℚ) / (v : ℚ) ^ 2 = ((u : ℚ) / v) ^ 2 + (u : ℚ) / v := by
        field_simp [hv_ne]; push_cast; ring
      _ = ((m : ℚ) / d) ^ 3 - ((m : ℚ) / d) ^ 2 := heqn
      _ = ((m ^ 2 * (m - (d : ℤ))) : ℚ) / (d : ℚ) ^ 3 := by
        field_simp [hd_ne]; push_cast; ring
  have hZeq : (u * (u + (v : ℤ))) * (d : ℤ) ^ 3 = (m ^ 2 * (m - (d : ℤ))) * (v : ℤ) ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    have hcross := (div_eq_div_iff (pow_ne_zero 2 hv_ne) (pow_ne_zero 3 hd_ne)).mp hQeq
    push_cast at hcross ⊢
    linarith
  have hcop_uv : Nat.Coprime (u * (u + (v : ℤ))).natAbs (v ^ 2) := by
    have h1 : Nat.Coprime (u + (v : ℤ)).natAbs v := by
      refine Nat.coprime_of_dvd fun p hp hpa hpv => ?_
      have hpu : (p : ℤ) ∣ u := by
        have h1' : (p : ℤ) ∣ u + (v : ℤ) := Int.ofNat_dvd_left.mpr hpa
        have h2' : (p : ℤ) ∣ (v : ℤ) := Int.natCast_dvd_natCast.mpr hpv
        have := dvd_sub h1' h2'
        simpa using this
      have hpu_nat : p ∣ u.natAbs := Int.ofNat_dvd_left.mp hpu
      exact hp.ne_one (Nat.eq_one_of_dvd_one (yP.reduced ▸ Nat.dvd_gcd hpu_nat hpv))
    simpa [Int.natAbs_mul] using (yP.reduced.mul_left h1).pow_right 2
  have hcop_md : Nat.Coprime (m ^ 2 * (m - (d : ℤ))).natAbs (d ^ 3) := by
    have h1 : Nat.Coprime (m - (d : ℤ)).natAbs d := by
      refine Nat.coprime_of_dvd fun p hp hpa hpd => ?_
      have hpm : (p : ℤ) ∣ m := by
        have h1' : (p : ℤ) ∣ m - (d : ℤ) := Int.ofNat_dvd_left.mpr hpa
        have h2' : (p : ℤ) ∣ (d : ℤ) := Int.natCast_dvd_natCast.mpr hpd
        have := dvd_add h1' h2'
        simpa using this
      have hpm_nat : p ∣ m.natAbs := Int.ofNat_dvd_left.mp hpm
      exact hp.ne_one (Nat.eq_one_of_dvd_one (xP.reduced ▸ Nat.dvd_gcd hpm_nat hpd))
    simpa [Int.natAbs_mul, Int.natAbs_pow] using ((xP.reduced.pow_left 2).mul_left h1).pow_right 3
  have hv2_dvd : v ^ 2 ∣ d ^ 3 := by
    have hN : (u * (u + (v : ℤ))).natAbs * d ^ 3 = (m ^ 2 * (m - (d : ℤ))).natAbs * v ^ 2 := by
      have habs := congrArg Int.natAbs hZeq
      simpa [Int.natAbs_mul, Int.natAbs_pow] using habs
    exact hcop_uv.symm.dvd_of_dvd_mul_left ⟨(m ^ 2 * (m - (d : ℤ))).natAbs, by rw [hN, mul_comm]⟩
  have hd3_dvd : d ^ 3 ∣ v ^ 2 := by
    have hN : (m ^ 2 * (m - (d : ℤ))).natAbs * v ^ 2 = (u * (u + (v : ℤ))).natAbs * d ^ 3 := by
      have habs := congrArg Int.natAbs hZeq.symm
      simpa [Int.natAbs_mul, Int.natAbs_pow] using habs
    exact hcop_md.symm.dvd_of_dvd_mul_left ⟨(u * (u + (v : ℤ))).natAbs, by rw [hN, mul_comm]⟩
  have hvd : v ^ 2 = d ^ 3 := Nat.dvd_antisymm hv2_dvd hd3_dvd
  have hc_ex : ∃ c : ℕ, 0 < c ∧ d = c ^ 2 ∧ v = c ^ 3 := by
    let q : ℚ := (v : ℚ) / (d : ℚ)
    have hq_pos : 0 < q := div_pos (Nat.cast_pos.mpr hv_pos) (Nat.cast_pos.mpr hd_pos)
    have hq2 : q ^ 2 = (d : ℚ) := by
      dsimp [q]
      rw [div_pow, show (v : ℚ) ^ 2 = (d : ℚ) ^ 3 by exact_mod_cast hvd]
      field_simp [hd_ne]
    have hq_den_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hq_Z : q.num ^ 2 = (d : ℤ) * (q.den : ℤ) ^ 2 := by
      have hq_rat : (q.num : ℚ) ^ 2 = (d : ℚ) * (q.den : ℚ) ^ 2 := by
        calc
          (q.num : ℚ) ^ 2 = ((q.num : ℚ) / (q.den : ℚ)) ^ 2 * (q.den : ℚ) ^ 2 := by
            field_simp [hq_den_ne]
          _ = q ^ 2 * (q.den : ℚ) ^ 2 := by rw [Rat.num_div_den q]
          _ = (d : ℚ) * (q.den : ℚ) ^ 2 := by rw [hq2]
      exact_mod_cast hq_rat
    have hq_den1 : q.den = 1 := by
      have hdvdZ : ((q.den ^ 2 : ℕ) : ℤ) ∣ (q.num ^ 2 : ℤ) :=
        ⟨(d : ℤ), by push_cast; rw [hq_Z, mul_comm]⟩
      have hdvd : q.den ^ 2 ∣ q.num.natAbs ^ 2 := by
        simpa [Int.natAbs_pow] using Int.ofNat_dvd_left.mp hdvdZ
      have hcopq : q.den ^ 2 ∣ 1 := (q.reduced.symm.pow 2 2).dvd_of_dvd_mul_left (by simpa using hdvd)
      have := Nat.eq_one_of_dvd_one hcopq
      nlinarith
    let c : ℕ := q.num.natAbs
    have hq_num_nonneg : 0 ≤ q.num := Rat.num_nonneg.mpr hq_pos.le
    have hc_eq_q : (c : ℚ) = q := by
      have h1 : (c : ℤ) = q.num := Int.natAbs_of_nonneg hq_num_nonneg
      rw [← Rat.num_div_den q, hq_den1, Nat.cast_one, div_one]
      exact_mod_cast h1
    have hdc : d = c ^ 2 := by
      apply Nat.cast_injective (R := ℚ)
      push_cast
      rw [hc_eq_q, hq2]
    have hvc : v = c ^ 3 := by
      have hv2c : v ^ 2 = (c ^ 3) ^ 2 := by rw [hvd, hdc]; ring
      exact Nat.pow_left_injective (by norm_num) hv2c
    exact ⟨c, by nlinarith, hdc, hvc⟩
  obtain ⟨c, hc_pos, hd_eq, hv_eq⟩ := hc_ex
  have hm_cop_c : m.natAbs.Coprime c := by
    have h := xP.reduced
    change m.natAbs.Coprime d at h
    rw [hd_eq, sq] at h
    exact h.coprime_dvd_right (dvd_mul_right c c)
  have hu_cop_c : u.natAbs.Coprime c := by
    have h := yP.reduced
    change u.natAbs.Coprime v at h
    rw [hv_eq] at h
    exact h.coprime_dvd_right ⟨c ^ 2, by ring⟩
  have hZ_main : u * (u + (c : ℤ) ^ 3) = m ^ 2 * (m - (c : ℤ) ^ 2) := by
    rw [hd_eq, hv_eq] at hZeq
    push_cast at hZeq
    have hc_ne : (c : ℤ) ^ 6 ≠ 0 := by positivity
    apply mul_right_cancel₀ hc_ne
    calc
      u * (u + (c : ℤ) ^ 3) * (c : ℤ) ^ 6
          = u * (u + (c : ℤ) ^ 3) * ((c : ℤ) ^ 2) ^ 3 := by ring
      _ = m ^ 2 * (m - (c : ℤ) ^ 2) * ((c : ℤ) ^ 3) ^ 2 := hZeq
      _ = m ^ 2 * (m - (c : ℤ) ^ 2) * (c : ℤ) ^ 6 := by ring
  let w : ℤ := 2 * u + (c : ℤ) ^ 3
  have hw_sq : w ^ 2 = 4 * m ^ 3 - 4 * m ^ 2 * (c : ℤ) ^ 2 + (c : ℤ) ^ 6 := by
    dsimp [w]
    linear_combination 4 * hZ_main
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply W11a1_no_two_torsion_coord hns
    have hy : yP = (u : ℚ) / (c : ℚ) ^ 3 := by
      have h0 := (Rat.num_div_den yP).symm
      change yP = (u : ℚ) / (v : ℚ) at h0
      rw [hv_eq] at h0
      exact_mod_cast h0
    rw [hy]
    have hc3_ne : (c : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.mpr hc_pos.ne')
    have hwQ : 2 * (u : ℚ) + (c : ℚ) ^ 3 = 0 := by exact_mod_cast hw0
    field_simp [hc3_ne]
    linarith
  have hx_eq : xP = (m : ℚ) / (c : ℚ) ^ 2 := by
    have h0 := (Rat.num_div_den xP).symm
    change xP = (m : ℚ) / (d : ℚ) at h0
    rw [hd_eq] at h0
    exact_mod_cast h0
  by_cases hc_odd : (c : ℤ) % 2 = 1
  · have hw_odd : ¬ (2 : ℤ) ∣ w := by
      rintro ⟨k, hk⟩
      have hw0 : (2 * u + (c : ℤ) ^ 3) % 2 = 0 := by
        change w % 2 = 0
        rw [hk]
        omega
      have hc2 : ((c : ℤ) ^ 2) % 2 = 1 := by
        rw [sq, Int.mul_emod, hc_odd]
        decide
      have hc3 : ((c : ℤ) ^ 3) % 2 = 1 := by
        rw [pow_succ, Int.mul_emod, hc2, hc_odd]
        decide
      omega
    exact W11a3_case1_isSquare hns hc_pos hm_cop_c hw_sq hw_ne hx_eq hc_odd hw_odd
  · have hc_even : (c : ℤ) % 2 = 0 := by omega
    exact W11a3_case2_isSquare hns hc_pos hm_cop_c hu_cop_c hw_sq hw_ne hw_def hx_eq hc_even

/-- **Unconditional All-Torsion Theorem for `W11a1` (`11a3`)**:
Every rational point on `W11a1` (`y² + y = x³ - x²`) belongs to `ellipticTorsionSubgroup W11a1`. -/
theorem W11a3_all_torsion :
    ∀ P : RationalPoints W11a1, P ∈ ellipticTorsionSubgroup W11a1 :=
  W11a3_all_torsion_of_all_isSquare W11a3_all_isSquare

/-- **Unconditional `2`-Divisibility Theorem for `W11a1` (`11a3`)**:
`E_{11a3}(ℚ)` is `2`-divisible (`E(ℚ)/2E(ℚ) = 0`). -/
theorem W11a3_two_divisible :
    ∀ P : RationalPoints W11a1, ∃ Q : RationalPoints W11a1, (2 : ℕ) • Q = P := by
  intro P
  cases P with
  | zero => exact ⟨0, rfl⟩
  | some hns => exact W11a3_halving_of_isSquare (.some hns) (W11a3_all_isSquare _ _ hns)

/-- **Unconditional Mordell–Weil Rank `0` Theorem for `W11a1` (`11a3`)**:
`Millennium.BSD.ellipticRank W11a1 = 0` with zero unproved axioms. -/
theorem W11a3_ellipticRank_zero :
    _root_.Millennium.BSD.ellipticRank W11a1 = 0 :=
  Imscribing.Millennium.BSDGlobalBridge.bsd_all_torsion_implies_ellipticRank_zero
    W11a1 W11a3_all_torsion

/-- **Unconditional Finite Generation (`Mordell–Weil`) for `W11a1` (`11a3`)**:
discharged directly from `W11a3_two_divisible` without `mordell_weil_axiom`. -/
theorem W11a3_mordellWeil_fg :
    AddGroup.FG (_root_.Millennium.BSD.MordellWeilGroup W11a1) := by
  refine Imscribing.Millennium.BSDGlobalBridge.bsd_mordellWeil_of_weak W11a1 ?_
  have hSub : Subsingleton (E_mod_pn W11a1 2 1) := by
    have h0 : ∀ x : E_mod_pn W11a1 2 1, x = 0 := by
      intro x
      refine QuotientAddGroup.induction_on x fun P => ?_
      rw [QuotientAddGroup.eq_zero_iff]
      obtain ⟨Q, hQ⟩ := W11a3_two_divisible P
      exact ⟨Q, by simpa [mulByNatHom] using hQ⟩
    exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩
  exact Finite.of_subsingleton
'''


def main() -> int:
    p = ROOT / "Imscribing/Millennium/BSD_11a3_Selmer2.lean"
    s = p.read_text(encoding="utf-8")

    if IMPORT_ADDED not in s:
        assert IMPORT_TARGET in s
        s = s.replace(IMPORT_TARGET, IMPORT_ADDED, 1)

    sec3_tok = "/-! ## Section 3:"
    if sec3_tok in s:
        idx3 = s.find(sec3_tok)
        s = s[:idx3] + "end Imscribing.Millennium.TrilatticeBSD\n"

    anchor = "end Imscribing.Millennium.TrilatticeBSD"
    idx = s.rfind(anchor)
    assert idx != -1
    p.write_text(s[:idx] + STAGE3_PATCH + "\n" + anchor + "\n", encoding="utf-8")

    res = subprocess.run(
        ["lake", "build", "Imscribing.Millennium.BSD_11a3_Selmer2"],
        cwd=str(ROOT),
        env=env,
        capture_output=True,
        text=True,
        timeout=240,
    )
    print(f"=== BSD_11a3_Selmer2 Build: exit={res.returncode} ===")
    if res.returncode != 0:
        print(res.stdout)
        print(res.stderr)
        return res.returncode

    sa = ROOT / "Imscribing/Scratch/ProverScratch.lean"
    existed = sa.exists()
    orig_sa = sa.read_text(encoding="utf-8") if existed else None
    try:
        sa.write_text(
            "import Imscribing.Millennium.BSD_11a3_Selmer2\n\n"
            "#print axioms Imscribing.Millennium.TrilatticeBSD.K11a3_discr_eq_neg_44\n"
            "#print axioms Imscribing.Millennium.TrilatticeBSD.K11a3_ringOfIntegers_basis_power\n"
            "#print axioms Imscribing.Millennium.TrilatticeBSD.ϖ11_norm\n"
            "#print axioms Imscribing.Millennium.TrilatticeBSD.u11_not_square\n"
            "#print axioms Imscribing.Millennium.TrilatticeBSD.K11a3_unit_coset_decomp\n"
            "#print axioms Imscribing.Millennium.TrilatticeBSD.W11a3_all_isSquare\n"
            "#print axioms Imscribing.Millennium.TrilatticeBSD.W11a3_all_torsion\n"
            "#print axioms Imscribing.Millennium.TrilatticeBSD.W11a3_two_divisible\n"
            "#print axioms Imscribing.Millennium.TrilatticeBSD.W11a3_ellipticRank_zero\n"
            "#print axioms Imscribing.Millennium.TrilatticeBSD.W11a3_mordellWeil_fg\n",
            encoding="utf-8",
        )
        res_ax = subprocess.run(
            ["lake", "build", "Imscribing.Scratch.ProverScratch"],
            cwd=str(ROOT),
            env=env,
            capture_output=True,
            text=True,
            timeout=120,
        )
        print(f"=== Kernel #print axioms: exit={res_ax.returncode} ===")
        for line in (res_ax.stdout + "\n" + res_ax.stderr).splitlines():
            if "Imscription.lean:" not in line and any(
                k in line for k in ("info:", "error:", "Classical", "Quot", "Lean", "sorry", "axiom")
            ):
                print(line)
    finally:
        if existed and orig_sa is not None:
            sa.write_text(orig_sa, encoding="utf-8")
        elif not existed:
            sa.unlink(missing_ok=True)

    return 0


if __name__ == "__main__":
    raise SystemExit(main())