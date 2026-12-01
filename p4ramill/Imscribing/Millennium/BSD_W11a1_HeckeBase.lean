import Mathlib
import Imscribing.Millennium.TrilatticeBSD
import Imscribing.Millennium.TrilatticeBSD11a1Fourier
import Imscribing.Millennium.TrilatticeBSDCoreProofs
import Imscribing.Millennium.BSD_W11a1_Modularity

noncomputable section

namespace Imscribing.Millennium.TrilatticeBSD

open scoped ModularForm UpperHalfPlane MatrixGroups BigOperators
open Filter Topology Complex Polynomial

/-! ## Section 1: `SL(2, ℤ)` Helpers and `Γ₀(11)` Coset Decomposition -/

lemma slDenom_eval_hecke (g : SL(2, ℤ)) (z : ℍ) :
    slDenom g z = ((g 1 0 : ℤ) : ℂ) * (z : ℂ) + ((g 1 1 : ℤ) : ℂ) := by
  dsimp [slDenom]
  simp [ModularGroup.denom_apply]

lemma slDenom_ne_zero_hecke (g : SL(2, ℤ)) (z : ℍ) : slDenom g z ≠ 0 := by
  dsimp [slDenom]
  exact UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) z

lemma sl_smul_coe_hecke (g : SL(2, ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) =
      (((g 0 0 : ℤ) : ℂ) * (z : ℂ) + ((g 0 1 : ℤ) : ℂ)) /
        (((g 1 0 : ℤ) : ℂ) * (z : ℂ) + ((g 1 1 : ℤ) : ℂ)) := by
  have hdet : (0 : ℝ) < (g : GL (Fin 2) ℝ).det.val := by simp [ModularGroup.det_coe]
  simp [ModularGroup.sl_moeb, UpperHalfPlane.coe_smul, UpperHalfPlane.num,
    UpperHalfPlane.denom, UpperHalfPlane.σ, hdet]

lemma sl_mul_smul_hecke (a b : SL(2, ℤ)) (z : ℍ) :
    (a * b) • z = a • (b • z) :=
  mul_smul a b z

private lemma sl_T_pow_entries (k : ℕ) :
    ((ModularGroup.T ^ k : SL(2, ℤ)) 0 0 : ℤ) = 1 ∧
    ((ModularGroup.T ^ k : SL(2, ℤ)) 0 1 : ℤ) = (k : ℤ) ∧
    ((ModularGroup.T ^ k : SL(2, ℤ)) 1 0 : ℤ) = 0 ∧
    ((ModularGroup.T ^ k : SL(2, ℤ)) 1 1 : ℤ) = 1 := by
  have hT00 : (ModularGroup.T 0 0 : ℤ) = 1 := by decide
  have hT01 : (ModularGroup.T 0 1 : ℤ) = 1 := by decide
  have hT10 : (ModularGroup.T 1 0 : ℤ) = 0 := by decide
  have hT11 : (ModularGroup.T 1 1 : ℤ) = 1 := by decide
  induction k with
  | zero => simp
  | succ k ih =>
      rcases ih with ⟨h00, h01, h10, h11⟩
      rw [pow_succ]
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · change ((↑(ModularGroup.T ^ k * ModularGroup.T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) _ _) = _
        rw [Matrix.SpecialLinearGroup.coe_mul]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, h00, h01, h10, h11,
          hT00, hT01, hT10, hT11]
        push_cast
        try ring

lemma sl_T_pow_smul_hecke (k : ℕ) (z : ℍ) :
    ((ModularGroup.T ^ k • z : ℍ) : ℂ) = (z : ℂ) + (k : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_smul, UpperHalfPlane.modular_T_smul]
      change ((1 : ℝ) + ((ModularGroup.T ^ k • z : ℍ) : ℂ)) = (z : ℂ) + ((k + 1 : ℕ) : ℂ)
      rw [ih]
      push_cast
      ring

lemma sl_T_inv_smul_hecke (z : ℍ) :
    ((ModularGroup.T⁻¹ • z : ℍ) : ℂ) = (z : ℂ) - 1 := by
  have h := congrArg (fun w : ℍ => (w : ℂ)) (smul_inv_smul ModularGroup.T z)
  rw [UpperHalfPlane.modular_T_smul] at h
  change (1 : ℂ) + ((ModularGroup.T⁻¹ • z : ℍ) : ℂ) = (z : ℂ) at h
  linear_combination h

lemma sl_T_zpow_smul_hecke (n : ℤ) (z : ℍ) :
    ((ModularGroup.T ^ n • z : ℍ) : ℂ) = (z : ℂ) + (n : ℂ) := by
  cases n with
  | ofNat k =>
      simpa using sl_T_pow_smul_hecke k z
  | negSucc k =>
      rw [zpow_negSucc, ← inv_pow]
      have hpow : ∀ m : ℕ, ((ModularGroup.T⁻¹ ^ m • z : ℍ) : ℂ) = (z : ℂ) - (m : ℂ) := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [pow_succ', mul_smul, sl_T_inv_smul_hecke, ih]
            push_cast
            ring
      rw [hpow (k + 1)]
      push_cast
      ring

private def cosetRep (k : Fin 11) : SL(2, ℤ) :=
  ModularGroup.S * ModularGroup.T ^ (k : ℕ)

private def cosetRepInv (k : Fin 11) : SL(2, ℤ) :=
  ⟨!![(k : ℤ), 1; -1, 0], by simp [Matrix.det_fin_two]⟩

private lemma cosetRepInv_mul_cosetRep (k : Fin 11) :
    cosetRepInv k * cosetRep k = 1 := by
  have hS00 : (ModularGroup.S 0 0 : ℤ) = 0 := by decide
  have hS01 : (ModularGroup.S 0 1 : ℤ) = -1 := by decide
  have hS10 : (ModularGroup.S 1 0 : ℤ) = 1 := by decide
  have hS11 : (ModularGroup.S 1 1 : ℤ) = 0 := by decide
  rcases sl_T_pow_entries k with ⟨hT00, hT01, hT10, hT11⟩
  have hCS : (cosetRepInv k : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, -(k : ℤ); 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [cosetRepInv, Matrix.mul_apply, Fin.sum_univ_two, hS00, hS01, hS10, hS11]
  apply Subtype.ext
  change (cosetRepInv k : Matrix (Fin 2) (Fin 2) ℤ) *
      ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.T ^ (k : ℕ) : SL(2, ℤ))) = 1
  rw [← Matrix.mul_assoc, hCS]
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, Fin.isValue]
    try rw [show ((↑(ModularGroup.T ^ (k : ℕ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0) = 1 from hT00]
    try rw [show ((↑(ModularGroup.T ^ (k : ℕ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1) = (k : ℤ) from hT01]
    try rw [show ((↑(ModularGroup.T ^ (k : ℕ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0) = 0 from hT10]
    try rw [show ((↑(ModularGroup.T ^ (k : ℕ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1) = 1 from hT11]
    simp; try ring

private lemma gamma0_11_coset_decomp (δ : SL(2, ℤ)) :
    ∃ γ₀ : CongruenceSubgroup.Gamma0 11,
      δ = (γ₀ : SL(2, ℤ)) ∨ ∃ k : Fin 11, δ = (γ₀ : SL(2, ℤ)) * cosetRep k := by
  by_cases h11 : ((δ 1 0 : ℤ) : ZMod 11) = 0
  · exact ⟨⟨δ, CongruenceSubgroup.Gamma0_mem.mpr h11⟩, Or.inl rfl⟩
  · haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
    let kZ : ZMod 11 := (δ 1 1 : ZMod 11) * ((δ 1 0 : ℤ) : ZMod 11)⁻¹
    let k : Fin 11 := ⟨kZ.val, kZ.val_lt⟩
    let γ₀_mat : SL(2, ℤ) := δ * cosetRepInv k
    have hγ₀_mem : ((γ₀_mat 1 0 : ℤ) : ZMod 11) = 0 := by
      have hInv00 : (cosetRepInv k 0 0 : ℤ) = (k : ℤ) := rfl
      have hInv10 : (cosetRepInv k 1 0 : ℤ) = -1 := rfl
      change (((↑(δ * cosetRepInv k) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) : ZMod 11) = 0
      rw [Matrix.SpecialLinearGroup.coe_mul]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hInv00, hInv10,
        Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one]
      have hkZ : ((k : ℤ) : ZMod 11) = kZ := by
        exact_mod_cast ZMod.natCast_zmod_val kZ
      rw [hkZ]
      dsimp [kZ]
      rw [mul_left_comm, mul_inv_cancel₀ h11, mul_one, mul_neg_one, add_neg_cancel]
    refine ⟨⟨γ₀_mat, CongruenceSubgroup.Gamma0_mem.mpr hγ₀_mem⟩, Or.inr ⟨k, ?_⟩⟩
    change δ = (δ * cosetRepInv k) * cosetRep k
    rw [mul_assoc, cosetRepInv_mul_cosetRep, mul_one]

/-! ## Section 2: `f11` Nonvanishing, Holomorphicity, and Maximum-Modulus Vanishing -/

private def mul11H (z : ℍ) : ℍ :=
  ⟨11 * (z : ℂ), by
    rw [← Complex.ofReal_ofNat 11, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, UpperHalfPlane.coe_im]
    exact mul_pos (by norm_num) z.im_pos⟩

theorem f11_ne_zero (z : ℍ) : f11 z ≠ 0 := by
  have heta1 : ModularForm.eta (z : ℂ) ≠ 0 := ModularForm.eta_ne_zero z.im_pos
  have heta11 : ModularForm.eta (11 * (z : ℂ)) ≠ 0 := ModularForm.eta_ne_zero (mul11H z).im_pos
  dsimp [f11]
  exact mul_ne_zero (pow_ne_zero 2 heta1) (pow_ne_zero 2 heta11)

def qOf (z : ℂ) : ℂ := Complex.exp (2 * ↑Real.pi * Complex.I * z)

lemma qOf_norm (z : ℂ) : ‖qOf z‖ = Real.exp (-2 * Real.pi * z.im) := by
  dsimp [qOf]
  rw [Complex.norm_exp]
  congr 1
  rw [mul_assoc, mul_assoc, Complex.mul_re, Complex.mul_re]
  simp [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma qOf_mem_ball {z : ℂ} (hz : 0 < z.im) : qOf z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [Metric.mem_ball, dist_zero_right, qOf_norm, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

def f11C (z : ℂ) : ℂ := F11 (qOf z)

lemma f11C_eq (z : ℍ) : f11C (z : ℂ) = f11 z := by
  dsimp [f11C, qOf]
  simpa [Function.Periodic.qParam] using (f11_eq_F11 z).symm

lemma f11C_differentiableOn :
    DifferentiableOn ℂ f11C {z : ℂ | 0 < z.im} := by
  have hq : Differentiable ℂ qOf :=
    (differentiable_id.const_mul (2 * ↑Real.pi * Complex.I)).cexp
  intro z hz
  exact (F11_differentiableOn (qOf z) (qOf_mem_ball hz)).comp z
    hq.differentiableAt.differentiableWithinAt (fun _ hw => qOf_mem_ball hw)

lemma f11C_ne_zero {z : ℂ} (hz : 0 < z.im) : f11C z ≠ 0 := by
  change f11C ((⟨z, hz⟩ : ℍ) : ℂ) ≠ 0
  rw [f11C_eq]
  exact f11_ne_zero ⟨z, hz⟩

/-- Maximum-Modulus Vanishing Theorem for weight-0 `Γ₀(11)`-invariant holomorphic
functions on `ℍ` that tend to `0` at both cusps `∞` and `0`. -/
theorem gamma0_11_cusp_vanishing_zero
    (h : ℂ → ℂ)
    (hd : DifferentiableOn ℂ h {z : ℂ | 0 < z.im})
    (hinv : ∀ (γ : CongruenceSubgroup.Gamma0 11) (z : ℍ),
      h (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = h (z : ℂ))
    (hinf : ∀ ε > 0, ∃ Y : ℝ, ∀ z : ℍ, Y ≤ z.im → ‖h (z : ℂ)‖ < ε)
    (hzero : ∀ ε > 0, ∃ Y : ℝ, ∀ z : ℍ, Y ≤ z.im → ‖h ((ModularGroup.S • z : ℍ) : ℂ)‖ < ε) :
    ∀ z : ℍ, h (z : ℂ) = 0 := by
  classical
  intro z₀
  by_contra hz₀
  set ε : ℝ := ‖h (z₀ : ℂ)‖ / 2
  have hε : 0 < ε := half_pos (norm_pos_iff.mpr hz₀)
  obtain ⟨Y₁, hY₁⟩ := hinf ε hε
  obtain ⟨Y₂, hY₂⟩ := hzero ε hε
  let Y : ℝ := max 1 (max Y₁ Y₂)
  have hY1 : Y₁ ≤ Y := le_trans (le_max_left _ _) (le_max_right _ _)
  have hY2 : Y₂ ≤ Y := le_trans (le_max_right _ _) (le_max_right _ _)
  have hY_ge1 : 1 ≤ Y := le_max_left _ _
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    change 0 < (a • x + b • y).im
    simp only [Complex.add_im, Complex.real_smul, Complex.ofReal_im, Complex.mul_im,
      zero_mul, add_zero, Complex.ofReal_re]
    change 0 < x.im at hx
    change 0 < y.im at hy
    by_cases ha0 : a = 0
    · subst ha0; simp at hab; subst hab; simpa using hy
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  have hU_conn : IsPreconnected U := hU_conv.isPreconnected
  let toC : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have htoC_cont : Continuous toC :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  let B : Set ℂ := toC '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 / 2 : ℝ) Y)
  have hB_compact : IsCompact B := (isCompact_Icc.prod isCompact_Icc).image htoC_cont
  have hB_mem : ∀ w ∈ B, w.re ∈ Set.Icc (0 : ℝ) 1 ∧ w.im ∈ Set.Icc (1 / 2 : ℝ) Y := by
    rintro w ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hre : (toC (x, y)).re = x := by simp [toC]
    have him : (toC (x, y)).im = y := by simp [toC]
    rw [hre, him]
    exact ⟨hx, hy⟩
  have hB_sub_U : B ⊆ U := by
    intro w hw
    change 0 < w.im
    linarith [(hB_mem w hw).2.1]
  have hI_mem_B : Complex.I ∈ B := by
    refine ⟨(0, 1), ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, hY_ge1⟩⟩, ?_⟩
    simp [toC]
  let R : Finset SL(2, ℤ) := insert 1 (Finset.univ.image cosetRep)
  let rMob (r : SL(2, ℤ)) (w : ℂ) : ℂ :=
    (((r 0 0 : ℤ) : ℂ) * w + ((r 0 1 : ℤ) : ℂ)) /
      (((r 1 0 : ℤ) : ℂ) * w + ((r 1 1 : ℤ) : ℂ))
  have hrMob_eq : ∀ (r : SL(2, ℤ)) (w : ℍ), rMob r (w : ℂ) = ((r • w : ℍ) : ℂ) :=
    fun r w => (sl_smul_coe_hecke r w).symm
  have hrMob_cont : ∀ r ∈ R, ContinuousOn (rMob r) B := by
    intro r _
    refine ContinuousOn.div
      ((continuousOn_const.mul continuousOn_id).add continuousOn_const)
      ((continuousOn_const.mul continuousOn_id).add continuousOn_const) ?_
    intro w hw
    have hwU : 0 < w.im := hB_sub_U hw
    have hden := slDenom_ne_zero_hecke r ⟨w, hwU⟩
    rwa [slDenom_eval_hecke] at hden
  let K : Set ℂ := ⋃ r ∈ R, rMob r '' B
  have hK_compact : IsCompact K :=
    R.finite_toSet.isCompact_biUnion fun r hr => hB_compact.image_of_continuousOn (hrMob_cont r hr)
  have hK_ne : K.Nonempty := by
    refine ⟨Complex.I, Set.mem_iUnion₂.mpr ⟨1, Finset.mem_insert_self 1 _, ?_⟩⟩
    refine ⟨Complex.I, hI_mem_B, ?_⟩
    change rMob 1 ((UpperHalfPlane.I : ℍ) : ℂ) = Complex.I
    rw [hrMob_eq, one_smul]
    rfl
  have hK_sub_U : K ⊆ U := by
    intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨r, _, w, hwB, rfl⟩
    change rMob r ((⟨w, hB_sub_U hwB⟩ : ℍ) : ℂ) ∈ U
    rw [hrMob_eq]
    exact (r • ⟨w, hB_sub_U hwB⟩ : ℍ).im_pos
  have hReduce : ∀ z : ℍ, (∃ w' ∈ K, h (z : ℂ) = h w') ∨ ‖h (z : ℂ)‖ < ε := by
    intro z
    obtain ⟨δ, hδ_im, _⟩ := ModularGroup.exists_one_half_le_im_smul_and_norm_denom_le z
    let u : ℍ := δ • z
    let n : ℤ := -⌊u.re⌋
    let w : ℍ := ModularGroup.T ^ n • u
    have hw_im : w.im = u.im := by
      have hc := congrArg Complex.im (sl_T_zpow_smul_hecke n u)
      rw [Complex.add_im, Complex.intCast_im, add_zero] at hc
      exact hc
    have hw_re_ge : 0 ≤ w.re := by
      have hc := congrArg Complex.re (sl_T_zpow_smul_hecke n u)
      rw [Complex.add_re, Complex.intCast_re] at hc
      change w.re = u.re + (n : ℝ) at hc
      dsimp [n] at hc
      push_cast at hc
      linarith [Int.floor_le u.re]
    have hw_re_le : w.re ≤ 1 := by
      have hc := congrArg Complex.re (sl_T_zpow_smul_hecke n u)
      rw [Complex.add_re, Complex.intCast_re] at hc
      change w.re = u.re + (n : ℝ) at hc
      dsimp [n] at hc
      push_cast at hc
      linarith [Int.lt_floor_add_one u.re]
    have hw_im_half : 1 / 2 ≤ w.im := hw_im.symm ▸ hδ_im
    have hw_eq : w = (ModularGroup.T ^ n * δ) • z := by
      dsimp [w, u]
      exact (mul_smul (ModularGroup.T ^ n) δ z).symm
    have hz_eq : z = (ModularGroup.T ^ n * δ)⁻¹ • w := by
      rw [hw_eq]
      exact (inv_smul_smul (ModularGroup.T ^ n * δ) z).symm
    obtain ⟨γ₀, hγ₀⟩ := gamma0_11_coset_decomp (ModularGroup.T ^ n * δ)⁻¹
    by_cases hw_big : Y ≤ w.im
    · right
      rcases hγ₀ with hγ₁ | ⟨k, hγ₁⟩
      · have hzw : h (z : ℂ) = h (w : ℂ) := by
          rw [hz_eq, hγ₁]
          exact hinv γ₀ w
        rw [hzw]
        exact hY₁ w (le_trans hY1 hw_big)
      · have hzw : h (z : ℂ) = h ((cosetRep k • w : ℍ) : ℂ) := by
          rw [hz_eq, hγ₁]
          have hmul : (↑γ₀ * cosetRep k) • w = (↑γ₀ : SL(2, ℤ)) • (cosetRep k • w) :=
            mul_smul (↑γ₀ : SL(2, ℤ)) (cosetRep k) w
          rw [hmul]
          exact hinv γ₀ (cosetRep k • w)
        rw [hzw]
        have hcos : cosetRep k • w = ModularGroup.S • (ModularGroup.T ^ (k : ℕ) • w) := by
          dsimp [cosetRep]
          exact mul_smul ModularGroup.S (ModularGroup.T ^ (k : ℕ)) w
        rw [hcos]
        have hTk_im : (ModularGroup.T ^ (k : ℕ) • w).im = w.im := by
          have hc := congrArg Complex.im (sl_T_pow_smul_hecke k w)
          rw [Complex.add_im, Complex.natCast_im, add_zero] at hc
          exact hc
        exact hY₂ (ModularGroup.T ^ (k : ℕ) • w) (le_trans hY2 (hTk_im.symm ▸ hw_big))
    · left
      have hw_le_Y : w.im ≤ Y := le_of_not_ge hw_big
      have hwB : (w : ℂ) ∈ B := by
        refine ⟨(w.re, w.im), ⟨⟨hw_re_ge, hw_re_le⟩, ⟨hw_im_half, hw_le_Y⟩⟩, ?_⟩
        apply Complex.ext <;> simp [toC]
      rcases hγ₀ with hγ₁ | ⟨k, hγ₁⟩
      · refine ⟨(w : ℂ), Set.mem_iUnion₂.mpr ⟨1, Finset.mem_insert_self 1 _, ?_⟩, ?_⟩
        · refine ⟨(w : ℂ), hwB, ?_⟩
          rw [hrMob_eq, one_smul]
        · rw [hz_eq, hγ₁]
          exact hinv γ₀ w
      · refine ⟨((cosetRep k • w : ℍ) : ℂ),
          Set.mem_iUnion₂.mpr ⟨cosetRep k,
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ k)), ?_⟩,
          ?_⟩
        · exact ⟨(w : ℂ), hwB, hrMob_eq (cosetRep k) w⟩
        · rw [hz_eq, hγ₁]
          have hmul : (↑γ₀ * cosetRep k) • w = (↑γ₀ : SL(2, ℤ)) • (cosetRep k • w) :=
            mul_smul (↑γ₀ : SL(2, ℤ)) (cosetRep k) w
          rw [hmul]
          exact hinv γ₀ (cosetRep k • w)
  have hcont : ContinuousOn (fun z => ‖h z‖) K :=
    continuous_norm.comp_continuousOn (hd.continuousOn.mono hK_sub_U)
  obtain ⟨c, hcK, hcMax⟩ := hK_compact.exists_isMaxOn hK_ne hcont
  have hhc_gt : ε < ‖h c‖ := by
    rcases hReduce z₀ with ⟨w₀, hw₀K, hw₀⟩ | hlt
    · have hle : ‖h w₀‖ ≤ ‖h c‖ := hcMax hw₀K
      rw [← hw₀] at hle
      dsimp [ε] at *
      linarith
    · exfalso
      dsimp [ε] at hlt
      have hpos : 0 < ‖h (z₀ : ℂ)‖ := norm_pos_iff.mpr hz₀
      linarith
  have hmax : IsMaxOn (norm ∘ h) U c := by
    intro x hx
    rcases hReduce ⟨x, hx⟩ with ⟨w', hw'K, hxw'⟩ | hlt
    · change ‖h x‖ ≤ ‖h c‖
      have hx' : h ((⟨x, hx⟩ : ℍ) : ℂ) = h w' := hxw'
      change h x = h w' at hx'
      rw [hx']
      exact hcMax hw'K
    · change ‖h x‖ ≤ ‖h c‖
      have hx' : ‖h ((⟨x, hx⟩ : ℍ) : ℂ)‖ < ε := hlt
      change ‖h x‖ < ε at hx'
      linarith
  have hconst : Set.EqOn h (Function.const ℂ (h c)) U :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hU_conn hU_open hd (hK_sub_U hcK) hmax
  let zY : ℍ := ⟨(Y : ℂ) * Complex.I, by
    change 0 < ((Y : ℂ) * Complex.I).im
    simp [Complex.mul_im]
    linarith⟩
  have hzY_im : Y ≤ zY.im := by
    change Y ≤ ((Y : ℂ) * Complex.I).im
    simp [Complex.mul_im]
  have hzY_lt : ‖h (zY : ℂ)‖ < ε := hY₁ zY (le_trans hY1 hzY_im)
  have hzY_eq : h (zY : ℂ) = h c := hconst zY.im_pos
  rw [hzY_eq] at hzY_lt
  linarith

/-! ## Section 3: Fourier Growth Bounds, Power-Series Uniqueness, and `c11 11 = 1` -/

lemma c11_exp_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ‖(c11 n : ℂ)‖ ≤ B * 2 ^ n := by
  have hs : Summable (fun n : ℕ => (c11 n : ℂ) * (1 / 2 : ℂ) ^ n) :=
    (F11_hasSum (q := (1 / 2 : ℂ)) (by norm_num [Metric.mem_ball])).summable
  have ht : Tendsto (fun n : ℕ => ‖(c11 n : ℂ) * (1 / 2 : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa using hs.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht 1 one_pos
  let B0 : ℝ := Finset.sum (Finset.range N) (fun n => ‖(c11 n : ℂ) * (1 / 2 : ℂ) ^ n‖)
  refine ⟨max B0 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun n => ?_⟩
  have hterm : ‖(c11 n : ℂ) * (1 / 2 : ℂ) ^ n‖ ≤ max B0 1 := by
    by_cases hn : n < N
    · exact le_trans
        (Finset.single_le_sum (f := fun n => ‖(c11 n : ℂ) * (1 / 2 : ℂ) ^ n‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hn))
        (le_max_left B0 1)
    · have h1 := hN n (not_lt.mp hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
      exact le_trans h1.le (le_max_right _ _)
  rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num] at hterm
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc
    ‖(c11 n : ℂ)‖ = ‖(c11 n : ℂ)‖ * (1 / 2 : ℝ) ^ n * (2 : ℝ) ^ n := by
      rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ max B0 1 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hterm h2n.le

lemma f11C_sub_qOf_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℍ, ‖qOf (z : ℂ)‖ ≤ 1 / 4 →
      ‖f11C (z : ℂ) - qOf (z : ℂ)‖ ≤ C * ‖qOf (z : ℂ)‖ ^ 2 := by
  obtain ⟨B, hB_pos, hB⟩ := c11_exp_bound
  refine ⟨8 * B, by positivity, fun z hz => ?_⟩
  have hq_ball : qOf (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 := qOf_mem_ball z.im_pos
  have hsum := (F11_hasSum hq_ball).summable
  have htsum : f11C (z : ℂ) = ∑' n : ℕ, (c11 n : ℂ) * (qOf (z : ℂ)) ^ n :=
    (F11_hasSum hq_ball).tsum_eq.symm
  rw [htsum, ← hsum.sum_add_tsum_nat_add 2]
  have h01 : ∑ i ∈ Finset.range 2, (c11 i : ℂ) * (qOf (z : ℂ)) ^ i = qOf (z : ℂ) := by
    simp [Finset.sum_range_succ, c11_zero, c11_one]
  rw [h01, add_sub_cancel_left]
  have htail_sum : Summable (fun k : ℕ => B * (2 * ‖qOf (z : ℂ)‖) ^ (k + 2)) := by
    have hq_lt : 2 * ‖qOf (z : ℂ)‖ < 1 := by linarith
    have hg : Summable (fun k : ℕ => (2 * ‖qOf (z : ℂ)‖) ^ k) :=
      summable_geometric_of_lt_one (by positivity) hq_lt
    simpa [pow_add, mul_assoc] using (hg.mul_right ((2 * ‖qOf (z : ℂ)‖) ^ 2)).mul_left B
  have hterm_le : ∀ k : ℕ, ‖(c11 (k + 2) : ℂ) * (qOf (z : ℂ)) ^ (k + 2)‖ ≤
      B * (2 * ‖qOf (z : ℂ)‖) ^ (k + 2) := by
    intro k
    rw [norm_mul, norm_pow, mul_pow]
    calc
      ‖(c11 (k + 2) : ℂ)‖ * ‖qOf (z : ℂ)‖ ^ (k + 2)
          ≤ (B * 2 ^ (k + 2)) * ‖qOf (z : ℂ)‖ ^ (k + 2) :=
            mul_le_mul_of_nonneg_right (hB (k + 2)) (by positivity)
      _ = B * (2 ^ (k + 2) * ‖qOf (z : ℂ)‖ ^ (k + 2)) := by ring
  have hbound :
      ‖∑' k : ℕ, (c11 (k + 2) : ℂ) * (qOf (z : ℂ)) ^ (k + 2)‖ ≤
        ∑' k : ℕ, B * (2 * ‖qOf (z : ℂ)‖) ^ (k + 2) :=
    (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le htail_sum)).trans
      (Summable.tsum_le_tsum hterm_le
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le htail_sum) htail_sum)
  have hgeom :
      (∑' k : ℕ, B * (2 * ‖qOf (z : ℂ)‖) ^ (k + 2)) =
        B * (2 * ‖qOf (z : ℂ)‖) ^ 2 * ∑' k : ℕ, (2 * ‖qOf (z : ℂ)‖) ^ k := by
    have hEq : (fun k : ℕ => B * (2 * ‖qOf (z : ℂ)‖) ^ (k + 2)) =
        fun k : ℕ => (B * (2 * ‖qOf (z : ℂ)‖) ^ 2) * (2 * ‖qOf (z : ℂ)‖) ^ k := by
      funext k; ring
    rw [hEq, tsum_mul_left]
  have htsum_geom : ∑' k : ℕ, (2 * ‖qOf (z : ℂ)‖) ^ k ≤ 2 := by
    rw [tsum_geometric_of_lt_one (by positivity) (by linarith)]
    have h1 : (1 / 2 : ℝ) ≤ 1 - 2 * ‖qOf (z : ℂ)‖ := by linarith
    have h2 : (1 - 2 * ‖qOf (z : ℂ)‖)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) h1
    linarith [show ((1 / 2 : ℝ)⁻¹ : ℝ) = 2 by norm_num]
  calc
    ‖∑' k : ℕ, (c11 (k + 2) : ℂ) * (qOf (z : ℂ)) ^ (k + 2)‖
        ≤ B * (2 * ‖qOf (z : ℂ)‖) ^ 2 * ∑' k : ℕ, (2 * ‖qOf (z : ℂ)‖) ^ k :=
          hbound.trans_eq hgeom
    _ ≤ B * (2 * ‖qOf (z : ℂ)‖) ^ 2 * 2 :=
          mul_le_mul_of_nonneg_left htsum_geom (by positivity)
    _ = 8 * B * ‖qOf (z : ℂ)‖ ^ 2 := by ring

lemma f11C_norm_ge_half_qOf :
    ∃ Y₀ : ℝ, 0 < Y₀ ∧ ∀ z : ℍ, Y₀ ≤ z.im → (1 / 2 : ℝ) * ‖qOf (z : ℂ)‖ ≤ ‖f11C (z : ℂ)‖ := by
  obtain ⟨C, hC_pos, hC⟩ := f11C_sub_qOf_le
  let δ : ℝ := min (1 / 4) (1 / (2 * C))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  let Y₀ : ℝ := max 1 (-Real.log δ / (2 * Real.pi))
  refine ⟨Y₀, lt_of_lt_of_le one_pos (le_max_left _ _), fun z hz => ?_⟩
  have hz_log : -Real.log δ / (2 * Real.pi) ≤ z.im :=
    le_trans (le_max_right _ _) hz
  have hq_le_δ : ‖qOf (z : ℂ)‖ ≤ δ := by
    rw [qOf_norm, ← Real.exp_log hδ_pos]
    apply Real.exp_le_exp.mpr
    have hpi : 0 < 2 * Real.pi := by positivity [Real.pi_pos]
    have hmul : -Real.log δ ≤ 2 * Real.pi * z.im := (div_le_iff₀' hpi).mp hz_log
    have him : (z : ℂ).im = z.im := rfl
    rw [him]
    linarith
  have hq_le_quarter : ‖qOf (z : ℂ)‖ ≤ 1 / 4 := hq_le_δ.trans (min_le_left _ _)
  have hq_le_inv2C : ‖qOf (z : ℂ)‖ ≤ 1 / (2 * C) := hq_le_δ.trans (min_le_right _ _)
  have hsub := hC z hq_le_quarter
  have hC_sq : C * ‖qOf (z : ℂ)‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖qOf (z : ℂ)‖ := by
    calc
      C * ‖qOf (z : ℂ)‖ ^ 2 = (C * ‖qOf (z : ℂ)‖) * ‖qOf (z : ℂ)‖ := by ring
      _ ≤ (C * (1 / (2 * C))) * ‖qOf (z : ℂ)‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le_inv2C hC_pos.le) (norm_nonneg _)
      _ = (1 / 2 : ℝ) * ‖qOf (z : ℂ)‖ := by field_simp [hC_pos.ne']
  have htri := norm_sub_norm_le (qOf (z : ℂ)) (f11C (z : ℂ))
  rw [norm_sub_rev] at htri
  linarith

theorem eq_zero_of_tsum_ball_eq_zero (d : ℕ → ℂ)
    (hsum : ∀ q ∈ Metric.ball (0 : ℂ) 1, Summable (fun k : ℕ => d k * q ^ k))
    (hzero : ∀ q ∈ Metric.ball (0 : ℂ) 1, ∑' k : ℕ, d k * q ^ k = 0) :
    ∀ m : ℕ, d m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_contra hm
    have hhalf : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by norm_num [Metric.mem_ball]
    have hs_half : Summable (fun k : ℕ => d k * (1 / 2 : ℂ) ^ k) := hsum _ hhalf
    have hs_tail : Summable (fun j : ℕ => ‖d (j + m + 1)‖ * (1 / 2 : ℝ) ^ j) := by
      have hs1 : Summable (fun j : ℕ => ‖d (j + (m + 1)) * (1 / 2 : ℂ) ^ (j + (m + 1))‖) :=
        ((summable_nat_add_iff (m + 1)).mpr hs_half).norm
      have hpow : (1 / 2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
      have hs2 := hs1.mul_right (((1 / 2 : ℝ) ^ (m + 1))⁻¹)
      refine hs2.congr fun j => ?_
      rw [norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num, pow_add,
        mul_assoc, mul_assoc, mul_inv_cancel₀ hpow, mul_one, add_assoc]
    let M : ℝ := ∑' j : ℕ, ‖d (j + m + 1)‖ * (1 / 2 : ℝ) ^ j
    have hM_nonneg : 0 ≤ M := tsum_nonneg fun j => mul_nonneg (norm_nonneg _) (by positivity)
    let r : ℝ := min (1 / 2) (‖d m‖ / (2 * (M + 1)))
    have hr_pos : 0 < r := lt_min (by norm_num) (div_pos (norm_pos_iff.mpr hm) (by linarith))
    have hr_le : r ≤ 1 / 2 := min_le_left _ _
    have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr_pos]
      linarith
    have hz := hzero (r : ℂ) hr_ball
    have hsr := hsum (r : ℂ) hr_ball
    rw [← hsr.sum_add_tsum_nat_add m] at hz
    have hpref : ∑ i ∈ Finset.range m, d i * (r : ℂ) ^ i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [ih i (Finset.mem_range.mp hi), zero_mul]
    rw [hpref, zero_add] at hz
    have hsr_m : Summable (fun k : ℕ => d (k + m) * (r : ℂ) ^ (k + m)) :=
      (summable_nat_add_iff m).mpr hsr
    rw [← hsr_m.sum_add_tsum_nat_add 1] at hz
    simp only [Finset.sum_range_one, zero_add] at hz
    have htail_r :
        (∑' j : ℕ, d (j + 1 + m) * (r : ℂ) ^ (j + 1 + m)) =
          (r : ℂ) ^ m * ((r : ℂ) * ∑' j : ℕ, d (j + m + 1) * (r : ℂ) ^ j) := by
      have hEq : (fun j : ℕ => d (j + 1 + m) * (r : ℂ) ^ (j + 1 + m)) =
          fun j : ℕ => (r : ℂ) ^ m * ((r : ℂ) * (d (j + m + 1) * (r : ℂ) ^ j)) := by
        funext j
        have h1 : j + 1 + m = j + m + 1 := by omega
        have h2 : (r : ℂ) ^ (j + m + 1) = (r : ℂ) ^ (m + 1 + j) := by congr 1; omega
        rw [h1, h2, pow_add, pow_add]
        ring
      rw [hEq, tsum_mul_left, tsum_mul_left]
    rw [htail_r, mul_comm (d m), ← mul_add] at hz
    have hr_ne : (r : ℂ) ^ m ≠ 0 := pow_ne_zero m (Complex.ofReal_ne_zero.mpr hr_pos.ne')
    have hdm_eq : d m = -((r : ℂ) * ∑' j : ℕ, d (j + m + 1) * (r : ℂ) ^ j) :=
      eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hz).resolve_left hr_ne)
    have htail_le : ‖∑' j : ℕ, d (j + m + 1) * (r : ℂ) ^ j‖ ≤ M := by
      have hterm_le : ∀ j : ℕ, ‖d (j + m + 1) * (r : ℂ) ^ j‖ ≤ ‖d (j + m + 1)‖ * (1 / 2 : ℝ) ^ j := by
        intro j
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hr_le j) (norm_nonneg _)
      have hs_r : Summable (fun j : ℕ => ‖d (j + m + 1) * (r : ℂ) ^ j‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hs_tail
      exact (norm_tsum_le_tsum_norm hs_r).trans (Summable.tsum_le_tsum hterm_le hs_r hs_tail)
    have hnorm_dm : ‖d m‖ ≤ r * M := by
      rw [hdm_eq, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
      exact mul_le_mul_of_nonneg_left htail_le hr_pos.le
    have hr_le2 : r ≤ ‖d m‖ / (2 * (M + 1)) := min_le_right _ _
    have hlt : r * M < ‖d m‖ := by
      calc
        r * M ≤ (‖d m‖ / (2 * (M + 1))) * M := mul_le_mul_of_nonneg_right hr_le2 hM_nonneg
        _ < ‖d m‖ := by
          have hM1 : 0 < 2 * (M + 1) := by linarith
          rw [div_mul_eq_mul_div, div_lt_iff₀ hM1]
          have hdm_pos : 0 < ‖d m‖ := norm_pos_iff.mpr hm
          nlinarith
    linarith

private lemma coeff_mul_one_sub_X_pow' (P : Polynomial ℤ) (m k : ℕ) :
    (P * (1 - Polynomial.X ^ m)).coeff k =
      P.coeff k - if m ≤ k then P.coeff (k - m) else 0 := by
  rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul]
  split_ifs with hmk
  · have hsum :
        ∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * (Polynomial.X ^ m).coeff x.2 =
          P.coeff (k - m) := by
      rw [Finset.sum_eq_single (k - m, m)]
      · simp
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        rw [Polynomial.coeff_X_pow, if_neg (fun hxm => hne (Prod.ext (by omega) hxm)), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hmk)) hnot
    rw [hsum]
  · have hsum :
        ∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * (Polynomial.X ^ m).coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      rw [Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
    rw [hsum, sub_zero]

private lemma coeff_mul_one_sub_X_pow_sq' (P : Polynomial ℤ) (m k : ℕ) :
    (P * (1 - Polynomial.X ^ m) * (1 - Polynomial.X ^ m)).coeff k =
      P.coeff k - 2 * (if m ≤ k then P.coeff (k - m) else 0) +
        (if 2 * m ≤ k then P.coeff (k - 2 * m) else 0) := by
  rw [coeff_mul_one_sub_X_pow', coeff_mul_one_sub_X_pow']
  split_ifs with h1 h2
  · rw [coeff_mul_one_sub_X_pow', if_pos (by omega), show k - m - m = k - 2 * m from by omega]; ring
  · rw [coeff_mul_one_sub_X_pow', if_neg (by omega)]; ring
  · omega
  · ring

private lemma poly11_coeff_step' (P : Polynomial ℤ) {k m : ℕ} (hkm : k < m) :
    (P * (1 - Polynomial.X ^ m)).coeff k = P.coeff k := by
  rw [coeff_mul_one_sub_X_pow', if_neg (by omega), sub_zero]

private lemma poly11_succ_hecke (N : ℕ) :
    poly11 (N + 1) =
      poly11 N * (1 - Polynomial.X ^ (N + 1)) * (1 - Polynomial.X ^ (N + 1)) *
        (1 - Polynomial.X ^ (11 * (N + 1))) * (1 - Polynomial.X ^ (11 * (N + 1))) := by
  dsimp [poly11]
  rw [Finset.prod_range_succ, Finset.prod_range_succ]
  ring

private def stepSmall11 (f : ℕ → ℤ) (m k : ℕ) : ℤ :=
  f k - 2 * (if m ≤ k then f (k - m) else 0) + (if 2 * m ≤ k then f (k - 2 * m) else 0)

private def poly11Small11 : ℕ → ℕ → ℤ
  | 0, k => if k = 1 then 1 else 0
  | 1, k => stepSmall11 (stepSmall11 (poly11Small11 0) 1) 11 k
  | N + 2, k => stepSmall11 (poly11Small11 (N + 1)) (N + 2) k

private lemma poly11_zero_coeff_all (k : ℕ) :
    (poly11 0).coeff k = poly11Small11 0 k := by
  have h0 : poly11 0 = Polynomial.X := by simp [poly11]
  rw [h0, Polynomial.coeff_X]
  by_cases hk1 : k = 1 <;> simp [poly11Small11, hk1, eq_comm]

private lemma poly11_one_coeff_all (k : ℕ) :
    (poly11 1).coeff k = poly11Small11 1 k := by
  rw [poly11_succ_hecke 0]
  have hstep : ∀ j : ℕ,
      (poly11 0 * (1 - Polynomial.X ^ 1) * (1 - Polynomial.X ^ 1)).coeff j =
        stepSmall11 (poly11Small11 0) 1 j := by
    intro j
    rw [coeff_mul_one_sub_X_pow_sq']
    dsimp [stepSmall11]
    rw [poly11_zero_coeff_all j]
    congr 1
    · congr 1
      split_ifs with h1
      · rw [poly11_zero_coeff_all (j - 1)]
      · rfl
    · split_ifs with h2
      · rw [poly11_zero_coeff_all (j - 2)]
      · rfl
  rw [show (0 + 1 : ℕ) = 1 by rfl, mul_one, coeff_mul_one_sub_X_pow_sq']
  change stepSmall11 (fun j => (poly11 0 * (1 - Polynomial.X ^ 1) * (1 - Polynomial.X ^ 1)).coeff j) 11 k =
    stepSmall11 (stepSmall11 (poly11Small11 0) 1) 11 k
  simp only [hstep]

private lemma poly11_coeff_eq_small11 (N : ℕ) :
    ∀ k : ℕ, k ≤ 11 → (poly11 N).coeff k = poly11Small11 N k := by
  induction N with
  | zero => intro k _; exact poly11_zero_coeff_all k
  | succ N ih =>
      intro k hk
      cases N with
      | zero => exact poly11_one_coeff_all k
      | succ M =>
          have hk11 : k < 11 * (M + 2) := by omega
          rw [poly11_succ_hecke (M + 1), poly11_coeff_step' _ hk11, poly11_coeff_step' _ hk11,
            coeff_mul_one_sub_X_pow_sq']
          dsimp [poly11Small11, stepSmall11]
          rw [ih k hk]
          congr 1
          · congr 1
            split_ifs with h1'
            · rw [ih (k - (M + 2)) (by omega)]
            · rfl
          · split_ifs with h2'
            · rw [ih (k - 2 * (M + 2)) (by omega)]
            · rfl

theorem c11_eleven : c11 11 = 1 := by
  rw [← poly11_coeff_eq_c11 (N := 11) le_rfl, poly11_coeff_eq_small11 11 11 le_rfl]
  decide

end Imscribing.Millennium.TrilatticeBSD
