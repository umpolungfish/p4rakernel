
import Mathlib
import Imscribing.Millennium.TrilatticeBSD
import Imscribing.Millennium.TrilatticeBSDArithmetic
import Imscribing.Millennium.TrilatticeBSDResolution
import Imscribing.Millennium.TrilatticeBSDUnconditional
import Imscribing.Millennium.TrilatticeBSD11a1Analytic
import Imscribing.Millennium.TrilatticeBSD11a1Global

noncomputable section

namespace Imscribing.Millennium.TrilatticeBSD

/-!
# Core Proofs for General `W / ℚ` (Front B) & Concrete `W11a1` (Front A)

- **Front B (all `W : WeierstrassCurve ℚ`, `[W.IsElliptic]`)**:
  1. `exists_integral_model`, `hasGoodReductionAt_of_integral_iso`, and
     `exists_globalMinimalModel : Nonempty (GlobalMinimalModel W)`.
  2. `weierstrass_psi_sq_eq`, `weierstrass_double_x_formula`, `rat_div_height_le`,
     and `rawXHeight_double_upper_bound`.
- **Front A (`W11a1`)**:
  1. Concrete cusp kernel `K11` via `ModularForm.eta` with `K11_eq_tprod`,
     `K11_pos`, `K11_le_q11`, `K11_cont`, `K11_exp_decay`.
  2. `W11a1_not_goodReductionAt_11` and unconditional
     `W11a1_localTamagawa : ∀ p : ℕ, [Fact p.Prime] → LocalTamagawaData W11a1 p`.
-/

/-! ## Section 1 (Front B): General Global Minimal Model over `ℚ` -/

/-- Scale `W : WeierstrassCurve ℚ` by clearing all coefficient denominators into `WeierstrassCurve ℤ`. -/
theorem exists_integral_model (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (M : WeierstrassCurve ℤ) (C : WeierstrassCurve.VariableChange ℚ),
      C • W = M.map (Int.castRingHom ℚ) := by
  let d : ℕ := W.a₁.den * W.a₂.den * W.a₃.den * W.a₄.den * W.a₆.den
  have hd_pos : 0 < d := by
    dsimp [d]
    exact mul_pos (mul_pos (mul_pos (mul_pos W.a₁.den_pos W.a₂.den_pos)
      W.a₃.den_pos) W.a₄.den_pos) W.a₆.den_pos
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let u : ℚˣ := (Units.mk0 (d : ℚ) hd_ne)⁻¹
  let C : WeierstrassCurve.VariableChange ℚ := ⟨u, 0, 0, 0⟩
  have hu_inv : ((u⁻¹ : ℚˣ) : ℚ) = (d : ℚ) := by
    dsimp [u]
    simp
  have scale_int : ∀ (q : ℚ) (k : ℕ), 1 ≤ k → q.den ∣ d →
      ∃ m : ℤ, (d : ℚ) ^ k * q = (m : ℚ) := by
    intro q k hk hdiv
    obtain ⟨t, ht⟩ := hdiv
    have hk1 : k = 1 + (k - 1) := by omega
    have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    refine ⟨q.num * (t : ℤ) * (d : ℤ) ^ (k - 1), ?_⟩
    conv_lhs => rw [hk1, pow_add, pow_one, hq]
    have hd_cast : (d : ℚ) = (q.den : ℚ) * (t : ℚ) := by exact_mod_cast ht
    push_cast
    rw [hd_cast]
    field_simp [hden_ne]
  have hd1 : W.a₁.den ∣ d := by
    dsimp [d]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_right _ _) _) _) _
  have hd2 : W.a₂.den ∣ d := by
    dsimp [d]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_left _ _) _) _) _
  have hd3 : W.a₃.den ∣ d := by
    dsimp [d]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hd4 : W.a₄.den ∣ d := by
    dsimp [d]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hd6 : W.a₆.den ∣ d := by
    dsimp [d]
    exact dvd_mul_left _ _
  obtain ⟨m₁, hm₁⟩ := scale_int W.a₁ 1 (by omega) hd1
  obtain ⟨m₂, hm₂⟩ := scale_int W.a₂ 2 (by omega) hd2
  obtain ⟨m₃, hm₃⟩ := scale_int W.a₃ 3 (by omega) hd3
  obtain ⟨m₄, hm₄⟩ := scale_int W.a₄ 4 (by omega) hd4
  obtain ⟨m₆, hm₆⟩ := scale_int W.a₆ 6 (by omega) hd6
  refine ⟨⟨m₁, m₂, m₃, m₄, m₆⟩, C, ?_⟩
  rw [WeierstrassCurve.variableChange_def]
  ext <;> simp only [WeierstrassCurve.map]
  · rw [hu_inv]
    simpa [C] using hm₁
  · rw [hu_inv]
    simpa [C] using hm₂
  · rw [hu_inv]
    simpa [C] using hm₃
  · rw [hu_inv]
    simpa [C] using hm₄
  · rw [hu_inv]
    simpa [C] using hm₆

/-- Any integral model `M` of `W` over `ℚ` guarantees good reduction at every prime
not dividing `M.Δ`. -/
theorem hasGoodReductionAt_of_integral_iso
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (M : WeierstrassCurve ℤ) (C : WeierstrassCurve.VariableChange ℚ)
    (hIso : C • W = M.map (Int.castRingHom ℚ))
    (p : ℕ) [hp : Fact p.Prime]
    (hpNotBad : p ∉ M.Δ.natAbs.primeFactors) :
    HasGoodReductionAt W p := by
  have hMΔ_ne : M.Δ ≠ 0 := by
    have hUnit : IsUnit (C • W).Δ := WeierstrassCurve.isUnit_Δ (C • W)
    have hne : (C • W).Δ ≠ 0 := hUnit.ne_zero
    rw [hIso, WeierstrassCurve.map_Δ] at hne
    exact Int.cast_ne_zero.mp hne
  have hp_ndvd_nat : ¬ p ∣ M.Δ.natAbs := by
    intro hdvd
    apply hpNotBad
    exact Nat.mem_primeFactors.mpr ⟨hp.out, hdvd, Int.natAbs_ne_zero.mpr hMΔ_ne⟩
  let Wp : WeierstrassCurve ℚ_[p] := W.map (Rat.castHom ℚ_[p])
  let Cp : WeierstrassCurve.VariableChange ℚ_[p] := C.map (Rat.castHom ℚ_[p])
  let Mp : WeierstrassCurve ℚ_[p] := M.map (Int.castRingHom ℚ_[p])
  have hMp_eq : Cp • Wp = Mp := by
    dsimp [Cp, Wp, Mp]
    rw [WeierstrassCurve.map_variableChange, hIso, WeierstrassCurve.map_map]
    have hcomp : (Rat.castHom ℚ_[p]).comp (Int.castRingHom ℚ) = Int.castRingHom ℚ_[p] := by
      ext z
      simp
    rw [hcomp]
  have hMp_int : WeierstrassCurve.IsIntegral ℤ_[p] Mp :=
    WeierstrassCurve.isIntegral_of_exists_lift ℤ_[p]
      ⟨(M.a₁ : ℤ_[p]), by simp [Mp]⟩
      ⟨(M.a₂ : ℤ_[p]), by simp [Mp]⟩
      ⟨(M.a₃ : ℤ_[p]), by simp [Mp]⟩
      ⟨(M.a₄ : ℤ_[p]), by simp [Mp]⟩
      ⟨(M.a₆ : ℤ_[p]), by simp [Mp]⟩
  have hMpΔ : Mp.Δ = algebraMap ℤ_[p] ℚ_[p] (M.Δ : ℤ_[p]) := by
    dsimp [Mp]
    rw [WeierstrassCurve.map_Δ]
    rfl
  have hNorm_MΔ : ‖(M.Δ : ℤ_[p])‖ = 1 := by
    have hle : ‖(M.Δ : ℤ_[p])‖ ≤ 1 := by
      simpa using IsUltrametricDist.norm_intCast_le_one ℚ_[p] M.Δ
    refine le_antisymm hle (not_lt.mp fun hlt => ?_)
    have hdvd_int : (p : ℤ_[p]) ∣ (M.Δ : ℤ_[p]) :=
      (PadicInt.norm_lt_one_iff_dvd (M.Δ : ℤ_[p])).mp hlt
    have hdvd_Z : (p : ℤ) ∣ M.Δ := by
      have h1 : ((p : ℕ) : ℤ_[p]) ^ 1 ∣ (M.Δ : ℤ_[p]) := by simpa using hdvd_int
      have h2 := (PadicInt.pow_p_dvd_int_iff 1 M.Δ).mp h1
      simpa using h2
    exact hp_ndvd_nat (Int.natCast_dvd.mp hdvd_Z)
  have huM : IsUnit (M.Δ : ℤ_[p]) := PadicInt.isUnit_iff.mpr hNorm_MΔ
  let v := IsDedekindDomain.HeightOneSpectrum.valuation ℚ_[p]
    (IsDiscreteValuationRing.maximalIdeal ℤ_[p])
  have hvMp : v Mp.Δ = 1 := by
    rw [hMpΔ]
    have hle : v (algebraMap ℤ_[p] ℚ_[p] (M.Δ : ℤ_[p])) ≤ 1 :=
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation_le_one (M.Δ : ℤ_[p])
    have hnotlt : ¬ v (algebraMap ℤ_[p] ℚ_[p] (M.Δ : ℤ_[p])) < 1 := by
      rw [IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := ℚ_[p])
        (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) (M.Δ : ℤ_[p])]
      exact IsLocalRing.notMem_maximalIdeal.mpr huM
    exact le_antisymm hle (not_lt.mp hnotlt)
  unfold HasGoodReductionAt
  change ‖(WeierstrassCurve.minimal ℤ_[p] Wp).Δ‖ = 1
  unfold WeierstrassCurve.minimal
  let C₀ := (WeierstrassCurve.exists_isMinimal ℤ_[p] Wp).choose
  have hMin : WeierstrassCurve.IsMinimal ℤ_[p] (C₀ • Wp) :=
    (WeierstrassCurve.exists_isMinimal ℤ_[p] Wp).choose_spec
  have hMinInt : WeierstrassCurve.IsIntegral ℤ_[p] (C₀ • Wp) := by
    simpa using hMin.val_Δ_maximal.1
  have hMax := hMin.val_Δ_maximal.2
  have hJInt : WeierstrassCurve.IsIntegral ℤ_[p] ((Cp * C₀⁻¹) • (C₀ • Wp)) := by
    rw [mul_smul, inv_smul_smul, hMp_eq]
    exact hMp_int
  have hValAuxLe :
      WeierstrassCurve.valuation_Δ_aux ℤ_[p] ((Cp * C₀⁻¹) • (C₀ • Wp)) ≤
        WeierstrassCurve.valuation_Δ_aux ℤ_[p]
          ((1 : WeierstrassCurve.VariableChange ℚ_[p]) • (C₀ • Wp)) := by
    by_contra hlt
    exact hlt (hMax hJInt (lt_of_not_ge hlt).le)
  rw [mul_smul, inv_smul_smul, hMp_eq, one_smul] at hValAuxLe
  haveI : WeierstrassCurve.IsIntegral ℤ_[p] Mp := hMp_int
  haveI : WeierstrassCurve.IsIntegral ℤ_[p] (C₀ • Wp) := hMinInt
  have hValCoe :
      (WeierstrassCurve.valuation_Δ_aux ℤ_[p] Mp : WithZero (Multiplicative ℤ)) ≤
        (WeierstrassCurve.valuation_Δ_aux ℤ_[p] (C₀ • Wp) : WithZero (Multiplicative ℤ)) :=
    Subtype.coe_le_coe.mpr hValAuxLe
  rw [WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (R := ℤ_[p]) Mp,
      WeierstrassCurve.valuation_Δ_aux_eq_of_isIntegral (R := ℤ_[p]) (C₀ • Wp)] at hValCoe
  change v Mp.Δ ≤ v (C₀ • Wp).Δ at hValCoe
  obtain ⟨Wm_int, hWm_eq⟩ := hMinInt.integral
  have hWmΔ : (C₀ • Wp).Δ = algebraMap ℤ_[p] ℚ_[p] Wm_int.Δ := by
    rw [hWm_eq]
    exact WeierstrassCurve.map_Δ Wm_int (algebraMap ℤ_[p] ℚ_[p])
  have hvLe : v (C₀ • Wp).Δ ≤ 1 := by
    rw [hWmΔ]
    exact (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).valuation_le_one Wm_int.Δ
  have hvOne : v (algebraMap ℤ_[p] ℚ_[p] Wm_int.Δ) = 1 := by
    rw [← hWmΔ]
    exact le_antisymm hvLe (hvMp ▸ hValCoe)
  have hNotMem :
      Wm_int.Δ ∉ (IsDiscreteValuationRing.maximalIdeal ℤ_[p]).asIdeal := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := ℚ_[p])
      (IsDiscreteValuationRing.maximalIdeal ℤ_[p]) Wm_int.Δ]
    change ¬ v (algebraMap ℤ_[p] ℚ_[p] Wm_int.Δ) < 1
    rw [hvOne]
    exact lt_irrefl 1
  have hUnitWm : IsUnit Wm_int.Δ := by
    rw [← IsLocalRing.notMem_maximalIdeal]
    exact hNotMem
  have hNormWm : ‖Wm_int.Δ‖ = 1 := PadicInt.isUnit_iff.mp hUnitWm
  have hNormEq : ‖(C₀ • Wp).Δ‖ = ‖Wm_int.Δ‖ := by
    rw [hWmΔ]
    rfl
  exact hNormEq.trans hNormWm

/-- Unconditional existence of a `GlobalMinimalModel W` minimizing `|Δ|` over `ℤ`
for **every** elliptic curve `W : WeierstrassCurve ℚ`. -/
theorem exists_globalMinimalModel (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    Nonempty (GlobalMinimalModel W) := by
  classical
  let P : ℕ → Prop := fun k =>
    0 < k ∧ ∃ (M : WeierstrassCurve ℤ) (C : WeierstrassCurve.VariableChange ℚ),
      C • W = M.map (Int.castRingHom ℚ) ∧ M.Δ.natAbs = k
  have hex : ∃ k : ℕ, P k := by
    obtain ⟨M, C, hIso⟩ := exists_integral_model W
    have hne : M.Δ ≠ 0 := by
      have hUnit : IsUnit (C • W).Δ := WeierstrassCurve.isUnit_Δ (C • W)
      have hne' : (C • W).Δ ≠ 0 := hUnit.ne_zero
      rw [hIso, WeierstrassCurve.map_Δ] at hne'
      exact Int.cast_ne_zero.mp hne'
    exact ⟨M.Δ.natAbs, Int.natAbs_pos.mpr hne, M, C, hIso, rfl⟩
  have hk₀ := Nat.find_spec hex
  let M₀ := hk₀.2.choose
  let hM₀ := hk₀.2.choose_spec
  let C₀ := hM₀.choose
  have hIso₀ : C₀ • W = M₀.map (Int.castRingHom ℚ) := hM₀.choose_spec.1
  exact ⟨{
    minimalCurve := M₀
    changeToMinimal := C₀
    is_isomorphic := hIso₀
    good_outside_discriminant := fun p _ hpNotBad =>
      hasGoodReductionAt_of_integral_iso W M₀ C₀ hIso₀ p hpNotBad
  }⟩

/-! ## Section 2 (Front B): General Weierstrass Doubling Law & Height Upper Bound -/

/-- For any `W : WeierstrassCurve ℚ` and any point `(x, y)` on `W`,
`ψ(x, y)² = 4 x³ + b₂ x² + 2 b₄ x + b₆`. -/
theorem weierstrass_psi_sq_eq (W : WeierstrassCurve ℚ) {x y : ℚ}
    (heq : W.toAffine.Equation x y) :
    (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  dsimp only [WeierstrassCurve.toAffine] at heq
  unfold WeierstrassCurve.b₂ WeierstrassCurve.b₄ WeierstrassCurve.b₆
  linear_combination 4 * heq

/-- General univariate `x`-coordinate doubling formula for **every** `W : WeierstrassCurve ℚ`:
`(4x³ + b₂x² + 2b₄x + b₆) · x(2P) = x⁴ - b₄x² - 2b₆x - b₈`. -/
theorem weierstrass_double_x_formula (W : WeierstrassCurve ℚ) [W.IsElliptic]
    {x y x2 y2 : ℚ}
    (hns : W.toAffine.Nonsingular x y)
    (hns2 : W.toAffine.Nonsingular x2 y2)
    (h2P : (2 : ℕ) • (.some hns : RationalPoints W) = .some hns2) :
    (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) * x2 =
      x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈ := by
  have heq : W.toAffine.Equation x y := hns.1
  have hpsi2 : (2 * y + W.a₁ * x + W.a₃) ^ 2 =
      4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ :=
    weierstrass_psi_sq_eq W heq
  have hsum : (.some hns : RationalPoints W) + .some hns = .some hns2 := by
    simpa [two_nsmul] using h2P
  have hne_neg : ¬ (x = x ∧ y = W.toAffine.negY x y) := by
    intro hvert
    have hneg_eq : (.some hns : RationalPoints W) = -(.some hns) := by
      rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
      exact hvert
    have h0 : (.some hns : RationalPoints W) + .some hns = 0 := by
      conv_lhs => rhs; rw [hneg_eq]
      exact add_neg_cancel _
    rw [h0] at hsum
    cases hsum
  rw [WeierstrassCurve.Affine.Point.add_some hne_neg,
    WeierstrassCurve.Affine.Point.some.injEq] at hsum
  have hx2 : x2 = W.toAffine.addX x x (W.toAffine.slope x x y y) := hsum.1.symm
  have hpsi_ne : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
    intro h0
    apply hne_neg
    refine ⟨rfl, ?_⟩
    unfold WeierstrassCurve.Affine.negY
    linarith
  have hslope :
      W.toAffine.slope x x y y =
        (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y) / (2 * y + W.a₁ * x + W.a₃) := by
    unfold WeierstrassCurve.Affine.slope
    rw [if_pos rfl, if_neg (fun hy => hne_neg ⟨rfl, hy⟩)]
    unfold WeierstrassCurve.Affine.negY
    dsimp only [WeierstrassCurve.toAffine]
    congr 1
    ring
  rw [hx2, hslope]
  unfold WeierstrassCurve.Affine.addX
  dsimp only [WeierstrassCurve.toAffine]
  rw [← hpsi2]
  rw [WeierstrassCurve.Affine.equation_iff] at heq
  dsimp only [WeierstrassCurve.toAffine] at heq
  unfold WeierstrassCurve.b₄ WeierstrassCurve.b₆ WeierstrassCurve.b₈
  field_simp [hpsi_ne]
  linear_combination -(W.a₁ ^ 2 + 4 * W.a₂ + 8 * x) * heq

/-- For any rational `q = (N : ℚ) / (M : ℚ)` with integers `N, M` (`M ≠ 0`),
the height of `q` is at most `log (max |N| |M|)`. -/
theorem rat_div_height_le (W : WeierstrassCurve ℚ) {N M : ℤ} (hM : M ≠ 0)
    {x y : ℚ} (hns : W.toAffine.Nonsingular x y)
    (hx : x = (N : ℚ) / (M : ℚ)) :
    rawXHeight W (.some hns) ≤ Real.log ((max N.natAbs M.natAbs : ℕ) : ℝ) := by
  dsimp only [rawXHeight]
  have hMul : (x.num : ℚ) * (M : ℚ) = (N : ℚ) * (x.den : ℚ) := by
    have h1 : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
    rw [h1] at hx
    have hd_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_pos.ne'
    have hm_ne : (M : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM
    field_simp [hd_ne, hm_ne] at hx
    linarith
  have hZ : x.num * M = N * (x.den : ℤ) := by exact_mod_cast hMul
  have hN_le : x.num.natAbs ≤ N.natAbs := by
    have hdvd_Z : (x.num : ℤ) ∣ N * (x.den : ℤ) := ⟨M, hZ.symm⟩
    have hdvd_nat : x.num.natAbs ∣ N.natAbs * x.den := by
      simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdvd_Z
    have hdvd_N : x.num.natAbs ∣ N.natAbs := x.reduced.dvd_of_dvd_mul_right hdvd_nat
    by_cases hN0 : N.natAbs = 0
    · have hN : N = 0 := Int.natAbs_eq_zero.mp hN0
      rw [hN, Int.cast_zero, zero_div] at hx
      rw [hx]
      simp [hN0]
    · exact Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hdvd_N
  have hM_le : x.den ≤ M.natAbs := by
    have hdvd_Z : (x.den : ℤ) ∣ x.num * M := ⟨N, by linarith⟩
    have hdvd_nat : x.den ∣ x.num.natAbs * M.natAbs := by
      have h1 := Int.natAbs_dvd_natAbs.mpr hdvd_Z
      simpa [Int.natAbs_mul] using h1
    have hdvd_M : x.den ∣ M.natAbs := x.reduced.symm.dvd_of_dvd_mul_left hdvd_nat
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hM) hdvd_M
  have hmax : max x.num.natAbs x.den ≤ max N.natAbs M.natAbs :=
    max_le (le_trans hN_le (le_max_left _ _)) (le_trans hM_le (le_max_right _ _))
  have hpos1 : (0 : ℝ) < ((max x.num.natAbs x.den : ℕ) : ℝ) := by
    have : 0 < max x.num.natAbs x.den := lt_of_lt_of_le x.den_pos (le_max_right _ _)
    exact_mod_cast this
  exact Real.log_le_log hpos1 (by exact_mod_cast hmax)

/-- Explicit curve-dependent multiplicative height constant for doubling on `W / ℚ`. -/
def doubleHeightConst (W : WeierstrassCurve ℚ) : ℕ :=
  let D := W.b₂.den * W.b₄.den * W.b₆.den * W.b₈.den
  max
    (D + D * W.b₄.num.natAbs + 2 * D * W.b₆.num.natAbs + D * W.b₈.num.natAbs)
    (4 * D + D * W.b₂.num.natAbs + 2 * D * W.b₄.num.natAbs + D * W.b₆.num.natAbs) + 1

/-- Unconditional height upper bound for doubling on **every** `W : WeierstrassCurve ℚ`:
`rawXHeight W ((2 : ℕ) • P) ≤ 4 * rawXHeight W P + Real.log (doubleHeightConst W)`. -/
theorem rawXHeight_double_upper_bound (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (P : RationalPoints W) :
    rawXHeight W ((2 : ℕ) • P) ≤
      4 * rawXHeight W P + Real.log (doubleHeightConst W : ℝ) := by
  have hC_ge1 : (1 : ℕ) ≤ doubleHeightConst W := by
    dsimp [doubleHeightConst]
    omega
  have hC_log_nonneg : 0 ≤ Real.log (doubleHeightConst W : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hC_ge1)
  cases h2P : (2 : ℕ) • P with
  | zero =>
      rw [rawXHeight_zero]
      linarith [rawXHeight_nonneg W P]
  | @some x2 y2 hns2 =>
      cases P with
      | zero =>
          change (2 : ℕ) • (0 : RationalPoints W) = .some hns2 at h2P
          rw [nsmul_zero] at h2P
          cases h2P
      | @some x y hns =>
          have hform := weierstrass_double_x_formula W hns hns2 h2P
          have hpsi2 : (2 * y + W.a₁ * x + W.a₃) ^ 2 =
              4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ :=
            weierstrass_psi_sq_eq W hns.1
          have hne_neg : ¬ (x = x ∧ y = W.toAffine.negY x y) := by
            intro hvert
            have hneg_eq : (.some hns : RationalPoints W) = -(.some hns) := by
              rw [WeierstrassCurve.Affine.Point.neg_some, WeierstrassCurve.Affine.Point.some.injEq]
              exact hvert
            have h0 : (.some hns : RationalPoints W) + .some hns = 0 := by
              conv_lhs => rhs; rw [hneg_eq]
              exact add_neg_cancel _
            have hsum : (.some hns : RationalPoints W) + .some hns = .some hns2 := by
              simpa [two_nsmul] using h2P
            rw [h0] at hsum
            cases hsum
          have hpsi_ne : 2 * y + W.a₁ * x + W.a₃ ≠ 0 := by
            intro h0
            apply hne_neg
            refine ⟨rfl, ?_⟩
            unfold WeierstrassCurve.Affine.negY
            linarith
          have hg_ne : 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ ≠ 0 := by
            rw [← hpsi2]
            exact pow_ne_zero 2 hpsi_ne
          let D : ℕ := W.b₂.den * W.b₄.den * W.b₆.den * W.b₈.den
          have hD_pos : 0 < D := by
            dsimp [D]
            exact mul_pos (mul_pos (mul_pos W.b₂.den_pos W.b₄.den_pos)
              W.b₆.den_pos) W.b₈.den_pos
          have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
          have clear_rat : ∀ q : ℚ, q.den ∣ D → ∃ z : ℤ, (D : ℚ) * q = (z : ℚ) ∧
              z.natAbs ≤ D * q.num.natAbs := by
            intro q hdiv
            obtain ⟨t, ht⟩ := hdiv
            have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
            have hqd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
            refine ⟨q.num * (t : ℤ), ?_, ?_⟩
            · conv_lhs => rw [hq]
              have hd_cast : (D : ℚ) = (q.den : ℚ) * (t : ℚ) := by exact_mod_cast ht
              rw [hd_cast]
              push_cast
              field_simp [hqd_ne]
            · rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
              have ht_le : t ≤ D := by
                calc
                  t = 1 * t := (one_mul t).symm
                  _ ≤ q.den * t := Nat.mul_le_mul_right t q.den_pos
                  _ = D := ht.symm
              exact Nat.mul_le_mul_right q.num.natAbs ht_le
          obtain ⟨z2, hz2_eq, hz2_le⟩ := clear_rat W.b₂ (by
            dsimp [D]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
          obtain ⟨z4, hz4_eq, hz4_le⟩ := clear_rat W.b₄ (by
            dsimp [D]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
          obtain ⟨z6, hz6_eq, hz6_le⟩ := clear_rat W.b₆ (by
            dsimp [D]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
          obtain ⟨z8, hz8_eq, hz8_le⟩ := clear_rat W.b₈ (by
            dsimp [D]; exact dvd_mul_left _ _)
          let a : ℤ := x.num
          let b : ℕ := x.den
          have hb_pos : 0 < b := x.den_pos
          have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
          have hx_eq : x = (a : ℚ) / (b : ℚ) := (Rat.num_div_den x).symm
          let N2 : ℤ := (D : ℤ) * a ^ 4 - z4 * a ^ 2 * (b : ℤ) ^ 2 -
            2 * z6 * a * (b : ℤ) ^ 3 - z8 * (b : ℤ) ^ 4
          let M2 : ℤ := 4 * (D : ℤ) * a ^ 3 * (b : ℤ) + z2 * a ^ 2 * (b : ℤ) ^ 2 +
            2 * z4 * a * (b : ℤ) ^ 3 + z6 * (b : ℤ) ^ 4
          have hN2_eq :
              (N2 : ℚ) = (D : ℚ) * (b : ℚ) ^ 4 * (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) := by
            dsimp [N2]
            rw [hx_eq]
            push_cast
            field_simp [hb_ne]
            rw [← hz4_eq, ← hz6_eq, ← hz8_eq]
            ring
          have hM2_eq :
              (M2 : ℚ) = (D : ℚ) * (b : ℚ) ^ 4 * (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) := by
            dsimp [M2]
            rw [hx_eq]
            push_cast
            field_simp [hb_ne]
            rw [← hz2_eq, ← hz4_eq, ← hz6_eq]
            ring
          have hM2_ne : M2 ≠ 0 := by
            intro h0
            have hQ0 : (M2 : ℚ) = 0 := by exact_mod_cast h0
            rw [hM2_eq] at hQ0
            rcases mul_eq_zero.mp hQ0 with hdb | hg0
            · exact mul_ne_zero hD_ne (pow_ne_zero 4 hb_ne) hdb
            · exact hg_ne hg0
          have hx2_div : x2 = (N2 : ℚ) / (M2 : ℚ) := by
            have hM2Q_ne : (M2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hM2_ne
            rw [eq_div_iff hM2Q_ne, hM2_eq, hN2_eq]
            calc
              x2 * ((D : ℚ) * (b : ℚ) ^ 4 * (4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆))
                  = (D : ℚ) * (b : ℚ) ^ 4 *
                      ((4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆) * x2) := by ring
              _ = (D : ℚ) * (b : ℚ) ^ 4 * (x ^ 4 - W.b₄ * x ^ 2 - 2 * W.b₆ * x - W.b₈) := by
                    rw [hform]
          have hH := rat_div_height_le W hM2_ne hns2 hx2_div
          let H0 : ℕ := max a.natAbs b
          have ha_le : a.natAbs ≤ H0 := le_max_left _ _
          have hb_le : b ≤ H0 := le_max_right _ _
          have hH0_pos : 0 < H0 := lt_of_lt_of_le hb_pos hb_le
          have hN2_bound : N2.natAbs ≤ doubleHeightConst W * H0 ^ 4 := by
            have htri : N2.natAbs ≤
                ((D : ℤ) * a ^ 4).natAbs + (z4 * a ^ 2 * (b : ℤ) ^ 2).natAbs +
                  (2 * z6 * a * (b : ℤ) ^ 3).natAbs + (z8 * (b : ℤ) ^ 4).natAbs := by
              dsimp [N2]
              have h1 := Int.natAbs_sub_le ((D : ℤ) * a ^ 4 - z4 * a ^ 2 * (b : ℤ) ^ 2 -
                2 * z6 * a * (b : ℤ) ^ 3) (z8 * (b : ℤ) ^ 4)
              have h2 := Int.natAbs_sub_le ((D : ℤ) * a ^ 4 - z4 * a ^ 2 * (b : ℤ) ^ 2)
                (2 * z6 * a * (b : ℤ) ^ 3)
              have h3 := Int.natAbs_sub_le ((D : ℤ) * a ^ 4) (z4 * a ^ 2 * (b : ℤ) ^ 2)
              omega
            have hpow1 : a.natAbs ^ 4 ≤ H0 ^ 4 := Nat.pow_le_pow_left ha_le 4
            have hpow2 : a.natAbs ^ 2 * b ^ 2 ≤ H0 ^ 4 := by
              calc
                a.natAbs ^ 2 * b ^ 2 ≤ H0 ^ 2 * H0 ^ 2 :=
                  Nat.mul_le_mul (Nat.pow_le_pow_left ha_le 2) (Nat.pow_le_pow_left hb_le 2)
                _ = H0 ^ 4 := by ring
            have hpow3 : a.natAbs * b ^ 3 ≤ H0 ^ 4 := by
              calc
                a.natAbs * b ^ 3 ≤ H0 * H0 ^ 3 :=
                  Nat.mul_le_mul ha_le (Nat.pow_le_pow_left hb_le 3)
                _ = H0 ^ 4 := by ring
            have hpow4 : b ^ 4 ≤ H0 ^ 4 := Nat.pow_le_pow_left hb_le 4
            have ht1 : ((D : ℤ) * a ^ 4).natAbs ≤ D * H0 ^ 4 := by
              rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
              exact Nat.mul_le_mul_left D hpow1
            have ht2 : (z4 * a ^ 2 * (b : ℤ) ^ 2).natAbs ≤ (D * W.b₄.num.natAbs) * H0 ^ 4 := by
              simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
              rw [mul_assoc]
              exact Nat.mul_le_mul hz4_le hpow2
            have ht3 : (2 * z6 * a * (b : ℤ) ^ 3).natAbs ≤ (2 * D * W.b₆.num.natAbs) * H0 ^ 4 := by
              simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
              change 2 * z6.natAbs * a.natAbs * b ^ 3 ≤ (2 * D * W.b₆.num.natAbs) * H0 ^ 4
              calc
                2 * z6.natAbs * a.natAbs * b ^ 3
                    = (2 * z6.natAbs) * (a.natAbs * b ^ 3) := by ring
                _ ≤ (2 * (D * W.b₆.num.natAbs)) * H0 ^ 4 :=
                      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hz6_le) hpow3
                _ = (2 * D * W.b₆.num.natAbs) * H0 ^ 4 := by ring
            have ht4 : (z8 * (b : ℤ) ^ 4).natAbs ≤ (D * W.b₈.num.natAbs) * H0 ^ 4 := by
              simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
              exact Nat.mul_le_mul hz8_le hpow4
            have hcoef :
                D + D * W.b₄.num.natAbs + 2 * D * W.b₆.num.natAbs + D * W.b₈.num.natAbs ≤
                  doubleHeightConst W := by
              dsimp only [D, doubleHeightConst]
              omega
            calc
              N2.natAbs ≤ D * H0 ^ 4 + (D * W.b₄.num.natAbs) * H0 ^ 4 +
                  (2 * D * W.b₆.num.natAbs) * H0 ^ 4 + (D * W.b₈.num.natAbs) * H0 ^ 4 :=
                    le_trans htri (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4)
              _ = (D + D * W.b₄.num.natAbs + 2 * D * W.b₆.num.natAbs +
                    D * W.b₈.num.natAbs) * H0 ^ 4 := by ring
              _ ≤ doubleHeightConst W * H0 ^ 4 := Nat.mul_le_mul_right _ hcoef
          have hM2_bound : M2.natAbs ≤ doubleHeightConst W * H0 ^ 4 := by
            have htri : M2.natAbs ≤
                (4 * (D : ℤ) * a ^ 3 * (b : ℤ)).natAbs + (z2 * a ^ 2 * (b : ℤ) ^ 2).natAbs +
                  (2 * z4 * a * (b : ℤ) ^ 3).natAbs + (z6 * (b : ℤ) ^ 4).natAbs := by
              dsimp [M2]
              have h1 := Int.natAbs_add_le (4 * (D : ℤ) * a ^ 3 * (b : ℤ) +
                z2 * a ^ 2 * (b : ℤ) ^ 2 + 2 * z4 * a * (b : ℤ) ^ 3) (z6 * (b : ℤ) ^ 4)
              have h2 := Int.natAbs_add_le (4 * (D : ℤ) * a ^ 3 * (b : ℤ) +
                z2 * a ^ 2 * (b : ℤ) ^ 2) (2 * z4 * a * (b : ℤ) ^ 3)
              have h3 := Int.natAbs_add_le (4 * (D : ℤ) * a ^ 3 * (b : ℤ))
                (z2 * a ^ 2 * (b : ℤ) ^ 2)
              omega
            have hpow1 : a.natAbs ^ 3 * b ≤ H0 ^ 4 := by
              calc
                a.natAbs ^ 3 * b ≤ H0 ^ 3 * H0 :=
                  Nat.mul_le_mul (Nat.pow_le_pow_left ha_le 3) hb_le
                _ = H0 ^ 4 := by ring
            have hpow2 : a.natAbs ^ 2 * b ^ 2 ≤ H0 ^ 4 := by
              calc
                a.natAbs ^ 2 * b ^ 2 ≤ H0 ^ 2 * H0 ^ 2 :=
                  Nat.mul_le_mul (Nat.pow_le_pow_left ha_le 2) (Nat.pow_le_pow_left hb_le 2)
                _ = H0 ^ 4 := by ring
            have hpow3 : a.natAbs * b ^ 3 ≤ H0 ^ 4 := by
              calc
                a.natAbs * b ^ 3 ≤ H0 * H0 ^ 3 :=
                  Nat.mul_le_mul ha_le (Nat.pow_le_pow_left hb_le 3)
                _ = H0 ^ 4 := by ring
            have hpow4 : b ^ 4 ≤ H0 ^ 4 := Nat.pow_le_pow_left hb_le 4
            have ht1 : (4 * (D : ℤ) * a ^ 3 * (b : ℤ)).natAbs ≤ (4 * D) * H0 ^ 4 := by
              simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
              change 4 * D * a.natAbs ^ 3 * b ≤ (4 * D) * H0 ^ 4
              calc
                4 * D * a.natAbs ^ 3 * b = (4 * D) * (a.natAbs ^ 3 * b) := by ring
                _ ≤ (4 * D) * H0 ^ 4 := Nat.mul_le_mul_left _ hpow1
            have ht2 : (z2 * a ^ 2 * (b : ℤ) ^ 2).natAbs ≤ (D * W.b₂.num.natAbs) * H0 ^ 4 := by
              simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
              rw [mul_assoc]
              exact Nat.mul_le_mul hz2_le hpow2
            have ht3 : (2 * z4 * a * (b : ℤ) ^ 3).natAbs ≤ (2 * D * W.b₄.num.natAbs) * H0 ^ 4 := by
              simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
              change 2 * z4.natAbs * a.natAbs * b ^ 3 ≤ (2 * D * W.b₄.num.natAbs) * H0 ^ 4
              calc
                2 * z4.natAbs * a.natAbs * b ^ 3
                    = (2 * z4.natAbs) * (a.natAbs * b ^ 3) := by ring
                _ ≤ (2 * (D * W.b₄.num.natAbs)) * H0 ^ 4 :=
                      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hz4_le) hpow3
                _ = (2 * D * W.b₄.num.natAbs) * H0 ^ 4 := by ring
            have ht4 : (z6 * (b : ℤ) ^ 4).natAbs ≤ (D * W.b₆.num.natAbs) * H0 ^ 4 := by
              simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
              exact Nat.mul_le_mul hz6_le hpow4
            have hcoef :
                4 * D + D * W.b₂.num.natAbs + 2 * D * W.b₄.num.natAbs + D * W.b₆.num.natAbs ≤
                  doubleHeightConst W := by
              dsimp only [D, doubleHeightConst]
              omega
            calc
              M2.natAbs ≤ (4 * D) * H0 ^ 4 + (D * W.b₂.num.natAbs) * H0 ^ 4 +
                  (2 * D * W.b₄.num.natAbs) * H0 ^ 4 + (D * W.b₆.num.natAbs) * H0 ^ 4 :=
                    le_trans htri (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4)
              _ = (4 * D + D * W.b₂.num.natAbs + 2 * D * W.b₄.num.natAbs +
                    D * W.b₆.num.natAbs) * H0 ^ 4 := by ring
              _ ≤ doubleHeightConst W * H0 ^ 4 := Nat.mul_le_mul_right _ hcoef
          have hMaxBound : max N2.natAbs M2.natAbs ≤ doubleHeightConst W * H0 ^ 4 :=
            max_le hN2_bound hM2_bound
          have hMaxPos : (0 : ℝ) < ((max N2.natAbs M2.natAbs : ℕ) : ℝ) := by
            have : 0 < max N2.natAbs M2.natAbs :=
              lt_of_lt_of_le (Int.natAbs_pos.mpr hM2_ne) (le_max_right _ _)
            exact_mod_cast this
          have hLogLe :
              Real.log ((max N2.natAbs M2.natAbs : ℕ) : ℝ) ≤
                Real.log ((doubleHeightConst W : ℝ) * (H0 : ℝ) ^ 4) := by
            refine Real.log_le_log hMaxPos ?_
            exact_mod_cast hMaxBound
          have hC_ne : (doubleHeightConst W : ℝ) ≠ 0 := by
            have : 0 < doubleHeightConst W := hC_ge1
            exact Nat.cast_ne_zero.mpr this.ne'
          have hH0_ne : (H0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH0_pos.ne'
          have hLogMul :
              Real.log ((doubleHeightConst W : ℝ) * (H0 : ℝ) ^ 4) =
                Real.log (doubleHeightConst W : ℝ) + 4 * Real.log (H0 : ℝ) := by
            rw [Real.log_mul hC_ne (pow_ne_zero 4 hH0_ne), Real.log_pow]
            push_cast
            ring
          have hxH : rawXHeight W (.some hns) = Real.log (H0 : ℝ) := rfl
          calc
            rawXHeight W (.some hns2)
                ≤ Real.log ((max N2.natAbs M2.natAbs : ℕ) : ℝ) := hH
            _ ≤ Real.log ((doubleHeightConst W : ℝ) * (H0 : ℝ) ^ 4) := hLogLe
            _ = Real.log (doubleHeightConst W : ℝ) + 4 * Real.log (H0 : ℝ) := hLogMul
            _ = 4 * rawXHeight W (.some hns) + Real.log (doubleHeightConst W : ℝ) := by
                  rw [hxH]
                  ring

/-! ## Section 3 (Front A): Concrete `K11` via `ModularForm.eta` & `11a1` Tamagawa -/

/-- Explicit nome `q₁₁(t) = exp(-2π t / √11)`. -/
noncomputable def q11 (t : ℝ) : ℝ :=
  Real.exp (-2 * Real.pi * t / Real.sqrt 11)

theorem q11_pos (t : ℝ) : 0 < q11 t :=
  Real.exp_pos _

theorem q11_lt_one {t : ℝ} (ht : 0 < t) : q11 t < 1 := by
  unfold q11
  rw [Real.exp_lt_one_iff]
  have hden : 0 < Real.sqrt 11 := Real.sqrt_pos.mpr (by norm_num)
  have hnum : -2 * Real.pi * t < 0 := by
    have : 0 < 2 * Real.pi * t := by positivity
    linarith
  exact div_neg_of_neg_of_pos hnum hden

/-- Upper-half-plane Fricke parameter `τ₁₁(t) = i · t / √11`. -/
noncomputable def tau11 (t : ℝ) : ℂ :=
  Complex.I * (t : ℂ) / (Real.sqrt 11 : ℂ)

theorem tau11_mem_upperHalfPlane {t : ℝ} (ht : 0 < t) :
    tau11 t ∈ UpperHalfPlane.upperHalfPlaneSet := by
  change 0 < (tau11 t).im
  have hEq : tau11 t = Complex.I * Complex.ofReal (t / Real.sqrt 11) := by
    unfold tau11
    push_cast
    ring
  rw [hEq, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  have hpos : 0 < t / Real.sqrt 11 := div_pos ht (Real.sqrt_pos.mpr (by norm_num))
  linarith

theorem eleven_tau11_mem_upperHalfPlane {t : ℝ} (ht : 0 < t) :
    11 * tau11 t ∈ UpperHalfPlane.upperHalfPlaneSet := by
  change 0 < (11 * tau11 t).im
  have h : (11 * tau11 t).im = 11 * (tau11 t).im := by
    simp [Complex.mul_im]
  rw [h]
  have him : 0 < (tau11 t).im := tau11_mem_upperHalfPlane ht
  linarith

/-- Explicit level-11 weight-2 cusp kernel `K₁₁(t) = (η(i t / √11)² η(11 i t / √11)²).re`. -/
noncomputable def K11 (t : ℝ) : ℝ :=
  ((ModularForm.eta (tau11 t)) ^ 2 * (ModularForm.eta (11 * tau11 t)) ^ 2).re

private theorem tprod_one_sub_pow_ofReal (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (∏' n : ℕ, (1 - Complex.ofReal x ^ (n + 1))) =
      Complex.ofReal (∏' n : ℕ, (1 - x ^ (n + 1))) ∧
    0 ≤ (∏' n : ℕ, (1 - x ^ (n + 1))) ∧
    (∏' n : ℕ, (1 - x ^ (n + 1))) ≤ 1 := by
  have hSumm : Summable (fun n : ℕ => ‖-(Complex.ofReal x ^ (n + 1))‖) := by
    have hnorm_eq : (fun n : ℕ => ‖-(Complex.ofReal x ^ (n + 1))‖) =
        fun n : ℕ => x * x ^ n := by
      funext n
      rw [norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0,
        pow_succ']
    rw [hnorm_eq]
    exact (summable_geometric_of_lt_one hx0 hx1).mul_left x
  have hmC : Multipliable (fun n : ℕ => 1 - Complex.ofReal x ^ (n + 1)) := by
    simpa [sub_eq_add_neg] using multipliable_one_add_of_summable hSumm
  have hHasC := hmC.hasProd
  have hPartEq : ∀ s : Finset ℕ,
      ∏ n ∈ s, (1 - Complex.ofReal x ^ (n + 1)) =
        Complex.ofReal (∏ n ∈ s, (1 - x ^ (n + 1))) := by
    intro s
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun n _ => ?_
    push_cast
    rfl
  have hHasR :
      HasProd (fun n : ℕ => 1 - x ^ (n + 1))
        (∏' n : ℕ, (1 - Complex.ofReal x ^ (n + 1))).re := by
    have hT : Filter.Tendsto (fun s : Finset ℕ => (∏ n ∈ s, (1 - Complex.ofReal x ^ (n + 1))).re)
        Filter.atTop (nhds (∏' n : ℕ, (1 - Complex.ofReal x ^ (n + 1))).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp hHasC
    refine hT.congr (fun s => ?_)
    rw [hPartEq s, Complex.ofReal_re]
  have himZero : (∏' n : ℕ, (1 - Complex.ofReal x ^ (n + 1))).im = 0 := by
    have hT : Filter.Tendsto (fun s : Finset ℕ => (∏ n ∈ s, (1 - Complex.ofReal x ^ (n + 1))).im)
        Filter.atTop (nhds (∏' n : ℕ, (1 - Complex.ofReal x ^ (n + 1))).im) :=
      Complex.continuous_im.continuousAt.tendsto.comp hHasC
    have hConst : Filter.Tendsto
        (fun s : Finset ℕ => (∏ n ∈ s, (1 - Complex.ofReal x ^ (n + 1))).im)
        Filter.atTop (nhds 0) := by
      refine tendsto_const_nhds.congr (fun s => ?_)
      rw [hPartEq s, Complex.ofReal_im]
    exact tendsto_nhds_unique hT hConst
  have hTprodEq :
      (∏' n : ℕ, (1 - Complex.ofReal x ^ (n + 1))) =
        Complex.ofReal (∏' n : ℕ, (1 - x ^ (n + 1))) := by
    apply Complex.ext
    · rw [Complex.ofReal_re, hHasR.tprod_eq]
    · rw [Complex.ofReal_im]
      exact himZero
  have hTend : Filter.Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, (1 - x ^ (n + 1)))
      Filter.atTop (nhds (∏' n : ℕ, (1 - x ^ (n + 1)))) := by
    simpa [hHasR.tprod_eq] using hHasR.tendsto_prod_nat
  have hTermBounds : ∀ n : ℕ, 0 ≤ 1 - x ^ (n + 1) ∧ 1 - x ^ (n + 1) ≤ 1 := by
    intro n
    have hp0 : 0 ≤ x ^ (n + 1) := pow_nonneg hx0 (n + 1)
    have hp1 : x ^ (n + 1) ≤ 1 := pow_le_one₀ hx0 hx1.le
    exact ⟨by linarith, by linarith⟩
  have hNonneg : 0 ≤ (∏' n : ℕ, (1 - x ^ (n + 1))) := by
    refine ge_of_tendsto hTend ?_
    exact Filter.Eventually.of_forall fun N =>
      Finset.prod_nonneg fun n _ => (hTermBounds n).1
  have hLeOne : (∏' n : ℕ, (1 - x ^ (n + 1))) ≤ 1 := by
    refine le_of_tendsto hTend ?_
    exact Filter.Eventually.of_forall fun N =>
      Finset.prod_le_one (fun n _ => (hTermBounds n).1) (fun n _ => (hTermBounds n).2)
  exact ⟨hTprodEq, hNonneg, hLeOne⟩

private theorem K11_complex_eq {t : ℝ} (ht : 0 < t) :
    (ModularForm.eta (tau11 t)) ^ 2 * (ModularForm.eta (11 * tau11 t)) ^ 2 =
      Complex.ofReal (q11 t *
        (∏' n : ℕ, (1 - q11 t ^ (n + 1))) ^ 2 *
        (∏' n : ℕ, (1 - (q11 t ^ 11) ^ (n + 1))) ^ 2) := by
  have hqParam1 :
      Function.Periodic.qParam 1 (tau11 t) = Complex.ofReal (q11 t) := by
    unfold Function.Periodic.qParam tau11 q11
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hExp :
        2 * ↑Real.pi * Complex.I * (Complex.I * ↑t / ↑(Real.sqrt 11)) / ((1 : ℝ) : ℂ) =
          Complex.ofReal (-2 * Real.pi * t / Real.sqrt 11) := by
      calc
        2 * ↑Real.pi * Complex.I * (Complex.I * ↑t / ↑(Real.sqrt 11)) / ((1 : ℝ) : ℂ)
            = 2 * ↑Real.pi * (Complex.I * Complex.I) * ↑t / ↑(Real.sqrt 11) := by
                simp only [Complex.ofReal_one, div_one]; ring
        _ = 2 * ↑Real.pi * (-1) * ↑t / ↑(Real.sqrt 11) := by rw [hI]
        _ = Complex.ofReal (-2 * Real.pi * t / Real.sqrt 11) := by push_cast; ring
    rw [hExp, ← Complex.ofReal_exp]
  have hqParam11 :
      Function.Periodic.qParam 1 (11 * tau11 t) = Complex.ofReal (q11 t ^ 11) := by
    unfold Function.Periodic.qParam
    have h1 :
        2 * ↑Real.pi * Complex.I * (11 * tau11 t) / ((1 : ℝ) : ℂ) =
          (11 : ℕ) * (2 * ↑Real.pi * Complex.I * tau11 t / ((1 : ℝ) : ℂ)) := by
      simp only [Complex.ofReal_one, div_one]
      push_cast
      ring
    rw [h1, Complex.exp_nat_mul]
    have h2 : Complex.exp (2 * ↑Real.pi * Complex.I * tau11 t / ((1 : ℝ) : ℂ)) =
        Complex.ofReal (q11 t) := hqParam1
    rw [h2]
    push_cast
    rfl
  have hq24 :
      Function.Periodic.qParam 24 (tau11 t) ^ 2 *
        Function.Periodic.qParam 24 (11 * tau11 t) ^ 2 =
      Complex.ofReal (q11 t) := by
    unfold Function.Periodic.qParam
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have h1 :
        ↑(2 : ℕ) * (2 * ↑Real.pi * Complex.I * tau11 t / ((24 : ℝ) : ℂ)) +
          ↑(2 : ℕ) * (2 * ↑Real.pi * Complex.I * (11 * tau11 t) / ((24 : ℝ) : ℂ)) =
        2 * ↑Real.pi * Complex.I * tau11 t / ((1 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1]
    exact hqParam1
  have h1 := tprod_one_sub_pow_ofReal (q11 t) (q11_pos t).le (q11_lt_one ht)
  have h11_lt : q11 t ^ 11 < 1 := pow_lt_one₀ (q11_pos t).le (q11_lt_one ht) (by norm_num)
  have h11 := tprod_one_sub_pow_ofReal (q11 t ^ 11) (pow_nonneg (q11_pos t).le 11) h11_lt
  have hprod1 :
      (∏' n : ℕ, (1 - ModularForm.eta_q n (tau11 t))) =
        Complex.ofReal (∏' n : ℕ, (1 - q11 t ^ (n + 1))) := by
    have hterm :
        (fun n : ℕ => 1 - ModularForm.eta_q n (tau11 t)) =
          fun n : ℕ => 1 - Complex.ofReal (q11 t) ^ (n + 1) := by
      funext n
      change 1 - Function.Periodic.qParam 1 (tau11 t) ^ (n + 1) = _
      rw [hqParam1]
    rw [hterm]
    exact h1.1
  have hprod11 :
      (∏' n : ℕ, (1 - ModularForm.eta_q n (11 * tau11 t))) =
        Complex.ofReal (∏' n : ℕ, (1 - (q11 t ^ 11) ^ (n + 1))) := by
    have hterm :
        (fun n : ℕ => 1 - ModularForm.eta_q n (11 * tau11 t)) =
          fun n : ℕ => 1 - Complex.ofReal (q11 t ^ 11) ^ (n + 1) := by
      funext n
      change 1 - Function.Periodic.qParam 1 (11 * tau11 t) ^ (n + 1) = _
      rw [hqParam11]
    rw [hterm]
    exact h11.1
  unfold ModularForm.eta
  calc
    (Function.Periodic.qParam 24 (tau11 t) *
        ∏' n : ℕ, (1 - ModularForm.eta_q n (tau11 t))) ^ 2 *
      (Function.Periodic.qParam 24 (11 * tau11 t) *
        ∏' n : ℕ, (1 - ModularForm.eta_q n (11 * tau11 t))) ^ 2
        = (Function.Periodic.qParam 24 (tau11 t) ^ 2 *
            Function.Periodic.qParam 24 (11 * tau11 t) ^ 2) *
          (∏' n : ℕ, (1 - ModularForm.eta_q n (tau11 t))) ^ 2 *
          (∏' n : ℕ, (1 - ModularForm.eta_q n (11 * tau11 t))) ^ 2 := by ring
    _ = Complex.ofReal (q11 t) *
          Complex.ofReal (∏' n : ℕ, (1 - q11 t ^ (n + 1))) ^ 2 *
          Complex.ofReal (∏' n : ℕ, (1 - (q11 t ^ 11) ^ (n + 1))) ^ 2 := by
            rw [hq24, hprod1, hprod11]
    _ = Complex.ofReal (q11 t *
          (∏' n : ℕ, (1 - q11 t ^ (n + 1))) ^ 2 *
          (∏' n : ℕ, (1 - (q11 t ^ 11) ^ (n + 1))) ^ 2) := by
            push_cast
            ring

/-- Explicit infinite-product representation of `K₁₁(t)` for `t > 0`. -/
theorem K11_eq_tprod {t : ℝ} (ht : 0 < t) :
    K11 t =
      q11 t *
        (∏' n : ℕ, (1 - q11 t ^ (n + 1))) ^ 2 *
        (∏' n : ℕ, (1 - (q11 t ^ 11) ^ (n + 1))) ^ 2 := by
  unfold K11
  rw [K11_complex_eq ht, Complex.ofReal_re]

/-- Unconditional positivity of `K₁₁(t)` for all `t > 0`. -/
theorem K11_pos {t : ℝ} (ht : 0 < t) : 0 < K11 t := by
  have heta1 : ModularForm.eta (tau11 t) ≠ 0 :=
    ModularForm.eta_ne_zero (tau11_mem_upperHalfPlane ht)
  have heta11 : ModularForm.eta (11 * tau11 t) ≠ 0 :=
    ModularForm.eta_ne_zero (eleven_tau11_mem_upperHalfPlane ht)
  have hprod_ne :
      (ModularForm.eta (tau11 t)) ^ 2 * (ModularForm.eta (11 * tau11 t)) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 heta1) (pow_ne_zero 2 heta11)
  have hK_nonneg : 0 ≤ K11 t := by
    rw [K11_eq_tprod ht]
    exact mul_nonneg (mul_nonneg (q11_pos t).le (sq_nonneg _)) (sq_nonneg _)
  have hK_ne : K11 t ≠ 0 := by
    intro h0
    apply hprod_ne
    rw [K11_complex_eq ht, ← K11_eq_tprod ht, h0, Complex.ofReal_zero]
  exact lt_of_le_of_ne hK_nonneg hK_ne.symm

/-- `K₁₁(t) ≤ q₁₁(t)` for all `t > 0`. -/
theorem K11_le_q11 {t : ℝ} (ht : 0 < t) : K11 t ≤ q11 t := by
  have h1 := tprod_one_sub_pow_ofReal (q11 t) (q11_pos t).le (q11_lt_one ht)
  have h11_lt : q11 t ^ 11 < 1 := pow_lt_one₀ (q11_pos t).le (q11_lt_one ht) (by norm_num)
  have h11 := tprod_one_sub_pow_ofReal (q11 t ^ 11) (pow_nonneg (q11_pos t).le 11) h11_lt
  have hP1_sq : (∏' n : ℕ, (1 - q11 t ^ (n + 1))) ^ 2 ≤ 1 := by
    have hp1 : (∏' n : ℕ, (1 - q11 t ^ (n + 1))) ≤ 1 := h1.2.2
    have hp0 : 0 ≤ (∏' n : ℕ, (1 - q11 t ^ (n + 1))) := h1.2.1
    nlinarith
  have hP11_sq : (∏' n : ℕ, (1 - (q11 t ^ 11) ^ (n + 1))) ^ 2 ≤ 1 := by
    have hp1 : (∏' n : ℕ, (1 - (q11 t ^ 11) ^ (n + 1))) ≤ 1 := h11.2.2
    have hp0 : 0 ≤ (∏' n : ℕ, (1 - (q11 t ^ 11) ^ (n + 1))) := h11.2.1
    nlinarith
  rw [K11_eq_tprod ht]
  calc
    q11 t * (∏' n : ℕ, (1 - q11 t ^ (n + 1))) ^ 2 *
        (∏' n : ℕ, (1 - (q11 t ^ 11) ^ (n + 1))) ^ 2
        ≤ q11 t * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP1_sq (q11_pos t).le)
            hP11_sq (sq_nonneg _) (mul_nonneg (q11_pos t).le zero_le_one)
    _ = q11 t := by ring

/-- Unconditional continuity of `K₁₁` on `(0, ∞)`. -/
theorem K11_cont : ContinuousOn K11 (Set.Ioi 0) := by
  intro t ht
  have htau_cont : Continuous tau11 := by
    unfold tau11
    fun_prop
  have h11tau_cont : Continuous (fun s : ℝ => 11 * tau11 s) :=
    continuous_const.mul htau_cont
  have heta1 : ContinuousAt (fun s : ℝ => ModularForm.eta (tau11 s)) t :=
    (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
      (tau11_mem_upperHalfPlane ht)).continuousAt.comp htau_cont.continuousAt
  have heta11 : ContinuousAt (fun s : ℝ => ModularForm.eta (11 * tau11 s)) t :=
    ContinuousAt.comp (g := ModularForm.eta)
      (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet
        (eleven_tau11_mem_upperHalfPlane ht)).continuousAt
      h11tau_cont.continuousAt
  have hprod : ContinuousAt
      (fun s : ℝ => (ModularForm.eta (tau11 s)) ^ 2 * (ModularForm.eta (11 * tau11 s)) ^ 2) t :=
    (heta1.pow 2).mul (heta11.pow 2)
  exact (Complex.continuous_re.continuousAt.comp hprod).continuousWithinAt

/-- Unconditional exponential decay `K₁₁(t) = O(exp(-2π t / √11))` at `∞`. -/
theorem K11_exp_decay :
    (fun t : ℝ => (K11 t : ℂ)) =O[Filter.atTop]
      fun t : ℝ => Real.exp (-(2 * Real.pi / Real.sqrt 11) * t) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, Filter.eventually_atTop.mpr ⟨1, fun t ht => ?_⟩⟩
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht
  have hExp_eq :
      q11 t = Real.exp (-(2 * Real.pi / Real.sqrt 11) * t) := by
    unfold q11
    congr 1
    ring
  rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (K11_pos ht_pos), abs_of_pos (Real.exp_pos _), one_mul, ← hExp_eq]
  exact K11_le_q11 ht_pos

/-- Unconditional proof that `W11a1` has **bad** reduction at `p = 11` (`¬ HasGoodReductionAt W11a1 11`). -/
theorem W11a1_not_goodReductionAt_11 :
    ¬ (@HasGoodReductionAt W11a1 11 ⟨by norm_num⟩) := by
  haveI : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  intro hGood
  unfold HasGoodReductionAt WeierstrassCurve.minimal at hGood
  let W11 : WeierstrassCurve ℚ_[11] := W11a1.map (Rat.castHom ℚ_[11])
  let C₀ := (WeierstrassCurve.exists_isMinimal ℤ_[11] W11).choose
  change ‖(C₀ • W11).Δ‖ = 1 at hGood
  let u : ℚ_[11] := (C₀.u⁻¹ : ℚ_[11])
  have hDelta : (C₀ • W11).Δ = u ^ 12 * W11.Δ := by
    simpa [u] using WeierstrassCurve.variableChange_Δ W11 C₀
  have hW11Δ : W11.Δ = -(11 : ℚ_[11]) := by
    dsimp [W11]
    rw [WeierstrassCurve.map_Δ, W11a1_Δ,
      map_neg (Rat.castHom ℚ_[11]), map_ofNat (Rat.castHom ℚ_[11])]
  have hNorm11 : ‖(-(11 : ℚ_[11]))‖ = (11 : ℝ)⁻¹ := by
    rw [norm_neg]
    simpa using (Padic.norm_p (p := 11))
  have hProd : ‖u‖ ^ 12 * (11 : ℝ)⁻¹ = 1 := by
    rw [hDelta, hW11Δ, norm_mul, norm_pow, hNorm11] at hGood
    exact hGood
  have huInvPow : ‖u⁻¹‖ ^ 12 = (11 : ℝ)⁻¹ := by
    rw [norm_inv, inv_pow]
    have hu12_pos : 0 < ‖u‖ ^ 12 := by
      by_contra h0
      have hz : ‖u‖ ^ 12 = 0 := le_antisymm (not_lt.mp h0) (pow_nonneg (norm_nonneg _) 12)
      rw [hz, zero_mul] at hProd
      exact zero_ne_one hProd
    have h11_eq : ‖u‖ ^ 12 = 11 := by linarith
    rw [h11_eq]
  have huInv_lt1 : ‖u⁻¹‖ < 1 := by
    by_contra hge
    have h1 : 1 ≤ ‖u⁻¹‖ := not_lt.mp hge
    have hpow : 1 ≤ ‖u⁻¹‖ ^ 12 := one_le_pow₀ h1
    rw [huInvPow] at hpow
    norm_num at hpow
  let z : ℤ_[11] := ⟨u⁻¹, huInv_lt1.le⟩
  have hz_norm : ‖z‖ = ‖u⁻¹‖ := rfl
  have hdvd : (11 : ℤ_[11]) ∣ z :=
    (PadicInt.norm_lt_one_iff_dvd z).mp (hz_norm ▸ huInv_lt1)
  obtain ⟨w, hw⟩ := hdvd
  have hw_le : ‖w‖ ≤ 1 := PadicInt.norm_le_one w
  have h11z_norm : ‖(11 : ℤ_[11])‖ = (11 : ℝ)⁻¹ := by
    have hcoe : ((11 : ℤ_[11]) : ℚ_[11]) = (11 : ℚ_[11]) :=
      map_ofNat (algebraMap ℤ_[11] ℚ_[11]) 11
    change ‖((11 : ℤ_[11]) : ℚ_[11])‖ = (11 : ℝ)⁻¹
    rw [hcoe]
    simpa using (Padic.norm_p (p := 11))
  have hz_le : ‖z‖ ≤ (11 : ℝ)⁻¹ := by
    rw [hw, norm_mul, h11z_norm]
    calc
      (11 : ℝ)⁻¹ * ‖w‖ ≤ (11 : ℝ)⁻¹ * 1 := mul_le_mul_of_nonneg_left hw_le (by norm_num)
      _ = (11 : ℝ)⁻¹ := mul_one _
  have hz_pow_le : ‖z‖ ^ 12 ≤ ((11 : ℝ)⁻¹) ^ 12 :=
    pow_le_pow_left₀ (norm_nonneg z) hz_le 12
  rw [hz_norm, huInvPow] at hz_pow_le
  norm_num at hz_pow_le

/-- Unconditional prime-indexed Tamagawa data for `W11a1` (`c_p = 1` at `p ≠ 11`, `c₁₁ = 5`). -/
def W11a1_localTamagawa (p : ℕ) [Fact p.Prime] : LocalTamagawaData W11a1 p where
  componentGroup := if p = 11 then ZMod 5 else PUnit
  componentGroup_addCommGroup := by
    split_ifs <;> infer_instance
  componentGroup_finite := by
    split_ifs <;> infer_instance
  goodReduction_trivial hGood := by
    by_cases hp11 : p = 11
    · subst hp11
      exact absurd hGood (by convert W11a1_not_goodReductionAt_11)
    · simp only [hp11, ↓reduceIte]
      exact Nat.card_unique

theorem W11a1_tamagawa_11_eq_five :
    tamagawaValue W11a1_localTamagawa 11 = 5 := by
  unfold tamagawaValue
  rw [dif_pos (by norm_num : Nat.Prime 11)]
  dsimp only [W11a1_localTamagawa]
  rw [if_pos rfl, Nat.card_zmod]

theorem W11a1_tamagawa_good_eq_one {p : ℕ} [Fact p.Prime] (hp11 : p ≠ 11) :
    tamagawaValue W11a1_localTamagawa p = 1 := by
  have hpNotBad : p ∉ W11a1_int.Δ.natAbs.primeFactors := by
    rw [W11a1_badPrimes]
    simpa using hp11
  exact tamagawaValue_eq_one_of_good W11a1_localTamagawa (W11a1_hasGoodReductionAt p hpNotBad)

end Imscribing.Millennium.TrilatticeBSD