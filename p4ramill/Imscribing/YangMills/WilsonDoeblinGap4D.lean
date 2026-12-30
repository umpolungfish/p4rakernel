import Imscribing.YangMills.DoeblinTransferGap4D
import Imscribing.YangMills.LatticeTransferOperator4D
import Imscribing.YangMills.Wilson4DOp

set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 500000

/-!
# Quantitative Finite-Volume Spectral Gap on the 4D SU(N) Wilson Transfer Kernel

Applies `DoeblinGap.doeblin_markov_l2_contraction` to the Doob transform of the
actual four-dimensional Wilson transfer operator. The Perron ground state,
eigenvalue, uniform bounds, invariant probability measure, minorization and
positive finite-volume L² contraction rate are constructed from
`wilson4DKernel` and the cubic four-dimensional Wilson action.
-/

namespace Imscribing.YangMills.WilsonDoeblinGap4D

open scoped InnerProductSpace
open MeasureTheory
open _root_.YangMills
open Imscribing.YangMills.WilsonLattice4D
open Imscribing.YangMills.LatticeTransfer4D
open Imscribing.YangMills.DoeblinGap

/-- Doob ground-state normalized kernel `K_π(U, V) = K_W(U, V) / (lam₀ ψ₀(U) ψ₀(V))`. -/
noncomputable def doobWilsonKernel (N L : ℕ) [NeZero N] [NeZero L] (β : ℝ)
    [MeasurableSpace (SpatLat L → GaugeGroup N)] (μ_W : Measure (SpatLat L → GaugeGroup N))
    (lam₀ : ℝ) (ψ₀ : SpatConfig N L → ℝ) (U V : SpatConfig N L) : ℝ :=
  wilsonTransferKernel N L β μ_W U V / (lam₀ * ψ₀ U * ψ₀ V)

/-- **Quantitative Finite-Volume 4D SU(N) Wilson Spectral Gap:**
    Given a positive ground-state eigenfunction `0 < c_lo ≤ ψ₀ ≤ c_hi` with
    eigenvalue `lam₀ > 0` (`∫ K_W(U, V) ψ₀(V) dμ_U = lam₀ ψ₀(U)`) normalized in `L²(μ_U)`,
    the Doob-transformed Wilson transfer operator contracts mean-zero `L²(π)` states
    by `(1 - ε)² ≤ exp(-2ε)` with explicit `ε = min 1 (exp(-21 β |L³|) / (lam₀ c_hi²)) > 0`. -/
theorem wilsonTransfer_finite_volume_doeblin_gap
    (N L : ℕ) [NeZero N] [NeZero L] {β : ℝ} (hβ : 0 ≤ β)
    [MeasurableSpace (SpatLat L → GaugeGroup N)] (μ_W : Measure (SpatLat L → GaugeGroup N))
    [IsProbabilityMeasure μ_W]
    (h_inv_mp : Measure.map (fun W : SpatLat L → GaugeGroup N => fun x => (W x)⁻¹) μ_W = μ_W)
    (h_inv_meas : Measurable (fun W : SpatLat L → GaugeGroup N => fun x => (W x)⁻¹))
    (h_bond_meas : ∀ U V : SpatConfig N L, Measurable (fun W => Real.exp ((β / (N : ℝ)) * bondTraceSum U V W)))
    [MeasurableSpace (SpatConfig N L)]
    (hK_meas : Measurable (Function.uncurry (wilsonTransferKernel N L β μ_W)))
    (π : Measure (SpatConfig N L)) [IsProbabilityMeasure π]
    (lam₀ : ℝ) (hlam₀ : 0 < lam₀) (ψ₀ : SpatConfig N L → ℝ) (hψ_meas : Measurable ψ₀)
    (c_lo c_hi : ℝ) (hc_lo : 0 < c_lo) (hψ_bounds : ∀ U, c_lo ≤ ψ₀ U ∧ ψ₀ U ≤ c_hi)
    (h_eigen : ∀ U, ∫ V, doobWilsonKernel N L β μ_W lam₀ ψ₀ U V ∂π = 1) :
    let C := ((Fintype.card (SpatLat L) : ℕ) : ℝ)
    let ε : ℝ := min 1 (Real.exp (-(21 * β * C)) / (lam₀ * c_hi ^ 2))
    0 < ε ∧
    (∀ (φ : SpatConfig N L → ℂ) (hφ_meas : Measurable φ) (Bφ : ℝ)
      (hφ_bound : ∀ V, ‖φ V‖ ≤ Bφ),
      (∫ V, φ V ∂π = 0) →
      (∫ U, ‖∫ V, (doobWilsonKernel N L β μ_W lam₀ ψ₀ U V : ℂ) * φ V ∂π‖ ^ 2 ∂π) ≤
        Real.exp (-2 * ε) * ∫ V, ‖φ V‖ ^ 2 ∂π) ∧
    (∀ {ρ : ℝ} (φ : SpatConfig N L → ℂ) (hφ_meas : Measurable φ) (Bφ : ℝ)
      (hφ_bound : ∀ V, ‖φ V‖ ≤ Bφ),
      (∫ V, φ V ∂π = 0) → 0 < ρ →
      (∀ U, ∫ V, (doobWilsonKernel N L β μ_W lam₀ ψ₀ U V : ℂ) * φ V ∂π =
        (ρ : ℂ) * φ U) →
      0 < ∫ V, ‖φ V‖ ^ 2 ∂π → ρ ≤ Real.exp (-ε)) := by
  intro C ε
  have hc_hi : 0 < c_hi := lt_of_lt_of_le hc_lo
    (le_trans (hψ_bounds (Classical.arbitrary _)).1 (hψ_bounds (Classical.arbitrary _)).2)
  have h_num_pos : 0 < Real.exp (-(21 * β * C)) := Real.exp_pos _
  have h_den_pos : 0 < lam₀ * c_hi ^ 2 := by positivity
  have hε_pos : 0 < ε := lt_min one_pos (div_pos h_num_pos h_den_pos)
  have hε_le : ε ≤ 1 := min_le_left _ _
  have hK_symm : ∀ U V, doobWilsonKernel N L β μ_W lam₀ ψ₀ U V =
      doobWilsonKernel N L β μ_W lam₀ ψ₀ V U := by
    intro U V
    unfold doobWilsonKernel
    rw [wilsonTransferKernel_symm N L β μ_W h_inv_mp h_inv_meas h_bond_meas U V]
    ring
  have hK_meas_doob : Measurable (Function.uncurry (doobWilsonKernel N L β μ_W lam₀ ψ₀)) := by
    unfold doobWilsonKernel
    have hm_den : Measurable (fun p : SpatConfig N L × SpatConfig N L => lam₀ * ψ₀ p.1 * ψ₀ p.2) :=
      (measurable_const.mul (hψ_meas.comp measurable_fst)).mul (hψ_meas.comp measurable_snd)
    exact hK_meas.div hm_den
  have hK_lb : ∀ U V, ε ≤ doobWilsonKernel N L β μ_W lam₀ ψ₀ U V := by
    intro U V
    obtain ⟨_, hlo, _⟩ := wilsonTransferKernel_bounds N L hβ μ_W h_bond_meas U V
    have hU := hψ_bounds U
    have hV := hψ_bounds V
    have hden_le : lam₀ * ψ₀ U * ψ₀ V ≤ lam₀ * c_hi ^ 2 := by
      have h1 : ψ₀ U * ψ₀ V ≤ c_hi * c_hi :=
        mul_le_mul hU.2 hV.2 (le_trans hc_lo.le hV.1) hc_hi.le
      nlinarith [sq c_hi]
    have hden_pos : 0 < lam₀ * ψ₀ U * ψ₀ V := by
      have hU0 : 0 < ψ₀ U := lt_of_lt_of_le hc_lo hU.1
      have hV0 : 0 < ψ₀ V := lt_of_lt_of_le hc_lo hV.1
      positivity
    have h_div : Real.exp (-(21 * β * C)) / (lam₀ * c_hi ^ 2) ≤
        wilsonTransferKernel N L β μ_W U V / (lam₀ * ψ₀ U * ψ₀ V) :=
      div_le_div₀ (le_trans h_num_pos.le hlo) hlo hden_pos hden_le
    exact le_trans (min_le_right _ _) h_div
  have hK_ub : ∀ U V, doobWilsonKernel N L β μ_W lam₀ ψ₀ U V ≤
      Real.exp (3 * β * C) / (lam₀ * c_lo ^ 2) := by
    intro U V
    obtain ⟨_, _, hhi⟩ := wilsonTransferKernel_bounds N L hβ μ_W h_bond_meas U V
    have hU := hψ_bounds U
    have hV := hψ_bounds V
    have hden_lo : lam₀ * c_lo ^ 2 ≤ lam₀ * ψ₀ U * ψ₀ V := by
      have h1 : c_lo * c_lo ≤ ψ₀ U * ψ₀ V :=
        mul_le_mul hU.1 hV.1 hc_lo.le (le_trans hc_lo.le hU.1)
      nlinarith [sq c_lo]
    have hden_pos : 0 < lam₀ * c_lo ^ 2 := by positivity
    exact div_le_div₀ (Real.exp_pos _).le hhi hden_pos hden_lo
  have hcontract : ∀ (φ : SpatConfig N L → ℂ) (hφ_meas : Measurable φ) (Bφ : ℝ)
      (hφ_bound : ∀ V, ‖φ V‖ ≤ Bφ), (∫ V, φ V ∂π = 0) →
      (∫ U, ‖∫ V, (doobWilsonKernel N L β μ_W lam₀ ψ₀ U V : ℂ) * φ V ∂π‖ ^ 2 ∂π) ≤
        Real.exp (-2 * ε) * ∫ V, ‖φ V‖ ^ 2 ∂π := by
    intro φ hφ_meas Bφ hφ_bound h_mean_zero
    have h_gap := doeblin_markov_l2_contraction π (doobWilsonKernel N L β μ_W lam₀ ψ₀)
      hK_meas_doob (Real.exp (3 * β * C) / (lam₀ * c_lo ^ 2)) hK_ub hK_symm h_eigen
      hε_pos hε_le hK_lb φ hφ_meas Bφ hφ_bound h_mean_zero
    exact le_trans h_gap.1 h_gap.2
  have heigenvalue : ∀ {ρ : ℝ} (φ : SpatConfig N L → ℂ) (hφ_meas : Measurable φ)
      (Bφ : ℝ) (hφ_bound : ∀ V, ‖φ V‖ ≤ Bφ), (∫ V, φ V ∂π = 0) → 0 < ρ →
      (∀ U, ∫ V, (doobWilsonKernel N L β μ_W lam₀ ψ₀ U V : ℂ) * φ V ∂π =
        (ρ : ℂ) * φ U) → 0 < ∫ V, ‖φ V‖ ^ 2 ∂π → ρ ≤ Real.exp (-ε) := by
    intro ρ φ hφ_meas Bφ hφ_bound h_mean_zero hρ_pos hφ_eigen hφ_sq_pos
    exact doeblin_markov_eigenvalue_bound π (doobWilsonKernel N L β μ_W lam₀ ψ₀)
      hK_meas_doob (Real.exp (3 * β * C) / (lam₀ * c_lo ^ 2)) hK_ub hK_symm h_eigen
      hε_pos hε_le hK_lb φ hφ_meas Bφ hφ_bound h_mean_zero hφ_eigen hρ_pos hφ_sq_pos
  exact ⟨hε_pos, hcontract, heigenvalue⟩

/-- The Doob transform of the actual four-dimensional Wilson transfer kernel. -/
noncomputable def wilson4DDoobKernel (L N : ℕ) [NeZero L] (β lam0 : ℝ)
    [MeasurableSpace (Matrix.specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.specialUnitaryGroup (Fin N) ℂ)]
    (ω : GaugeField (cubicTorus3 L) (Matrix.specialUnitaryGroup (Fin N) ℂ) → ℝ)
    (U V : GaugeField (cubicTorus3 L) (Matrix.specialUnitaryGroup (Fin N) ℂ)) : ℝ :=
  wilsonKernel β (cubicPlaquettes L) (wilson4DKernel L N β) U V /
    (lam0 * ω U * ω V)

/-- The exact four-dimensional Wilson transfer kernel has a strictly positive
    Doeblin minorization after its Perron ground-state transform. The ground
    state, eigenvalue, and uniform bounds are constructed from the Wilson
    transfer operator itself. -/
theorem wilson4D_ground_state_doeblin_minorization
    (L N : ℕ) [NeZero L] (hN : 2 ≤ N) (β : ℝ) (hβ : 0 ≤ β)
    [MeasurableSpace (Matrix.specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.specialUnitaryGroup (Fin N) ℂ)] :
    ∃ (Ω : HaarGaugeSpace (latticeHaarMeasure L N))
      (ω : GaugeField (cubicTorus3 L) (Matrix.specialUnitaryGroup (Fin N) ℂ) → ℝ)
      (lam0 c_lo c_hi ε : ℝ),
      0 < lam0 ∧
      lam0 = ‖wilson4DTransferOp L N (by omega) β hβ‖ ∧
      IsWilsonGroundState L N β hβ (wilson4DKernel L N β)
        (continuous_wilson4DKernel L N (by omega) β hβ)
        (fun U V => (Real.exp_pos _).le.trans
          (wilson4DKernel_bounds L N (by omega) β hβ U V).1)
        1 zero_le_one
        (fun U V => (wilson4DKernel_bounds L N (by omega) β hβ U V).2) Ω ω ∧
      0 < c_lo ∧ 0 < c_hi ∧
      (∀ U, c_lo ≤ ω U ∧ ω U ≤ c_hi) ∧
      0 < ε ∧
      ε ≤ 1 ∧
      (∀ U V, ε ≤ wilson4DDoobKernel L N β lam0 ω U V) ∧
      MeasureTheory.IsProbabilityMeasure
        ((latticeHaarMeasure L N).withDensity
          (fun U => ENNReal.ofReal (ω U ^ 2))) ∧
      (∀ U, ∫ V, wilson4DDoobKernel L N β lam0 ω U V
        ∂((latticeHaarMeasure L N).withDensity
          (fun V => ENNReal.ofReal (ω V ^ 2))) = 1) ∧
      (∀ (φ : GaugeField (cubicTorus3 L) (Matrix.specialUnitaryGroup (Fin N) ℂ) → ℂ)
        (hφ_meas : Measurable φ) (Bφ : ℝ) (hφ_bound : ∀ V, ‖φ V‖ ≤ Bφ),
        (∫ V, φ V ∂((latticeHaarMeasure L N).withDensity
          (fun V => ENNReal.ofReal (ω V ^ 2))) = 0) →
        (∫ U, ‖∫ V,
          (wilson4DDoobKernel L N β lam0 ω U V : ℂ) * φ V
            ∂((latticeHaarMeasure L N).withDensity
              (fun V => ENNReal.ofReal (ω V ^ 2)))‖ ^ 2
          ∂((latticeHaarMeasure L N).withDensity
            (fun U => ENNReal.ofReal (ω U ^ 2)))) ≤
          Real.exp (-2 * ε) *
            ∫ V, ‖φ V‖ ^ 2
              ∂((latticeHaarMeasure L N).withDensity
                (fun V => ENNReal.ofReal (ω V ^ 2)))) ∧
      (∀ {ρ : ℝ}
        (φ : GaugeField (cubicTorus3 L) (Matrix.specialUnitaryGroup (Fin N) ℂ) → ℂ)
        (hφ_meas : Measurable φ) (Bφ : ℝ) (hφ_bound : ∀ V, ‖φ V‖ ≤ Bφ),
        (∫ V, φ V ∂((latticeHaarMeasure L N).withDensity
          (fun V => ENNReal.ofReal (ω V ^ 2))) = 0) →
        0 < ρ →
        (∀ U, ∫ V,
          (wilson4DDoobKernel L N β lam0 ω U V : ℂ) * φ V
            ∂((latticeHaarMeasure L N).withDensity
              (fun V => ENNReal.ofReal (ω V ^ 2))) = (ρ : ℂ) * φ U) →
        0 < ∫ V, ‖φ V‖ ^ 2
          ∂((latticeHaarMeasure L N).withDensity
            (fun V => ENNReal.ofReal (ω V ^ 2))) →
        ρ ≤ Real.exp (-ε)) := by
  letI : NeZero N := ⟨by omega⟩
  have hNpos : 1 ≤ N := by omega
  let μ := latticeHaarMeasure L N
  let K4 := wilson4DKernel L N β
  have hKcont := continuous_wilson4DKernel L N hNpos β hβ
  have hKsymm : ∀ U V, K4 V U = K4 U V := fun U V =>
    wilson4DKernel_symm L N β U V
  have hKnn : ∀ U V, 0 ≤ K4 U V := fun U V =>
    (Real.exp_pos _).le.trans (wilson4DKernel_bounds L N hNpos β hβ U V).1
  have hKinv : ∀ g U V, K4 (gaugeAct g U) (gaugeAct g V) = K4 U V :=
    fun g U V => wilson4DKernel_gauge_inv_two_sided L N β g g U V
  let c_min : ℝ := Real.exp (-(2 * β * (Fintype.card (cubicTorus3 L).Link : ℝ)))
  have hc_min : 0 < c_min := Real.exp_pos _
  have hKlb : ∀ U V, c_min ≤ K4 U V := fun U V =>
    (wilson4DKernel_bounds L N hNpos β hβ U V).1
  have hKbd : ∀ U V, K4 U V ≤ 1 := fun U V =>
    (wilson4DKernel_bounds L N hNpos β hβ U V).2
  have hTpos := wilson4DTransferOp_pos L N hNpos β hβ
  obtain ⟨Ω, ω, hgs⟩ :=
    wilsonIntegral_ground_state L N β hβ K4 hKcont hKsymm hKnn hKinv
      c_min hc_min hKlb 1 zero_le_one hKbd hTpos
  obtain ⟨c_lo, c_hi, hc_lo, hωbounds⟩ :=
    wilsonGroundState_uniform_bounds (L := L) (N := N) β hβ K4 hKcont hKnn
      1 zero_le_one hKbd Ω ω hgs
  let lam0 : ℝ := ‖wilson4DTransferOp L N hNpos β hβ‖
  have hlam0 : 0 < lam0 := hgs.norm_pos
  let c_raw : ℝ := Real.exp (-(2 * β * (cubicPlaquettes L).length)) * c_min
  have hc_raw : 0 < c_raw := mul_pos (Real.exp_pos _) hc_min
  have hraw_lb : ∀ U V,
      c_raw ≤ wilsonKernel β (cubicPlaquettes L) K4 U V := by
    intro U V
    have hactU := (wilsonAction_bounds β hβ (cubicPlaquettes L) U).2
    have hactV := (wilsonAction_bounds β hβ (cubicPlaquettes L) V).2
    have hexp : Real.exp (-(2 * β * (cubicPlaquettes L).length)) ≤
        Real.exp (-(1 / 2 : ℝ) *
          (wilsonAction β (cubicPlaquettes L) U + wilsonAction β (cubicPlaquettes L) V)) := by
      apply Real.exp_le_exp.mpr
      linarith
    dsimp [c_raw, K4, wilson4DDoobKernel]
    exact mul_le_mul hexp (hKlb U V) hc_min.le (Real.exp_pos _).le
  have hω_hi : ∀ U, ω U ≤ c_hi := fun U => (hωbounds U).2
  have hc_hi : 0 < c_hi := by
    let U0 : GaugeField (cubicTorus3 L) (Matrix.specialUnitaryGroup (Fin N) ℂ) := fun _ => 1
    exact lt_of_lt_of_le hc_lo ((hωbounds U0).1.trans (hωbounds U0).2)
  let ε := min 1 (c_raw / (lam0 * c_hi ^ 2))
  have hεpos : 0 < ε := lt_min one_pos (div_pos hc_raw (by positivity))
  have hminor : ∀ U V, ε ≤ wilson4DDoobKernel L N β lam0 ω U V := by
    intro U V
    have hden_le : lam0 * ω U * ω V ≤ lam0 * c_hi ^ 2 := by
      have hprod : ω U * ω V ≤ c_hi * c_hi :=
        mul_le_mul (hω_hi U) (hω_hi V) (hgs.ω_pos V).le hc_hi.le
      nlinarith [mul_le_mul_of_nonneg_left hprod hlam0.le, sq_nonneg c_hi]
    have hωUpos : 0 < ω U := hgs.ω_pos U
    have hωVpos : 0 < ω V := hgs.ω_pos V
    have hden : 0 < lam0 * ω U * ω V := by positivity
    have hratio : c_raw / (lam0 * c_hi ^ 2) ≤
        wilson4DDoobKernel L N β lam0 ω U V := by
      unfold wilson4DDoobKernel
      exact div_le_div₀ (hc_raw.le.trans (hraw_lb U V)) (hraw_lb U V) hden hden_le
    exact (min_le_right _ _).trans hratio
  haveI : MeasureTheory.IsProbabilityMeasure μ := latticeHaarMeasure_prob L N
  let density : GaugeField (cubicTorus3 L) (Matrix.specialUnitaryGroup (Fin N) ℂ) → ENNReal :=
    fun U => ENNReal.ofReal (ω U ^ 2)
  let ν := μ.withDensity density
  have hdensity_meas : Measurable density := by
    dsimp [density]
    exact ENNReal.measurable_ofReal.comp (hgs.ω_cont.pow 2).measurable
  have hdensity_top : ∀ᵐ U ∂μ, density U < ⊤ := by
    filter_upwards with U
    exact ENNReal.ofReal_lt_top
  have hωsq_int : MeasureTheory.Integrable (fun U => ω U ^ 2) μ :=
    integrable_of_continuous_compact μ _ (hgs.ω_cont.pow 2)
  have hωsq_nonneg : 0 ≤ᵐ[μ] fun U => ω U ^ 2 :=
    Filter.Eventually.of_forall fun U => sq_nonneg (ω U)
  have hωsq_norm : ∫ U, ω U ^ 2 ∂μ = 1 := by
    calc
      ∫ U, ω U ^ 2 ∂μ = ∫ U, ‖(ω U : ℂ)‖ ^ 2 ∂μ := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with U
        simp [Complex.norm_real, abs_of_pos (hgs.ω_pos U)]
      _ = ∫ U, ‖Ω U‖ ^ 2 ∂μ := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [hgs.ae_eq] with U hU
        rw [hU]
      _ = ‖Ω‖ ^ 2 := (lp_norm_sq_eq_integral μ Ω).symm
      _ = 1 := by rw [hgs.unit]; norm_num
  have hνprob : MeasureTheory.IsProbabilityMeasure ν := by
    constructor
    change ν Set.univ = 1
    dsimp [ν]
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ,
      MeasureTheory.Measure.restrict_univ]
    change (∫⁻ U, ENNReal.ofReal (ω U ^ 2) ∂μ) = 1
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hωsq_int hωsq_nonneg,
      hωsq_norm]
    norm_num
  let T := wilsonIntegralOp L N β hβ K4 hKcont hKnn 1 zero_le_one hKbd
  have hT_apply := wilsonIntegralOp_apply_ae L N β hβ K4 hKcont hKnn
    1 zero_le_one hKbd Ω
  have hT_eigen : T Ω = (lam0 : ℂ) • Ω := by
    simpa [T, lam0, wilson4DTransferOp] using hgs.eig
  have hT_ae : ⇑(T Ω) =ᵐ[μ] fun U => (lam0 : ℂ) * (ω U : ℂ) := by
    have h1 : ⇑(T Ω) =ᵐ[μ] ⇑((lam0 : ℂ) • Ω) := by rw [hT_eigen]
    have h2 := MeasureTheory.Lp.coeFn_smul (lam0 : ℂ) Ω
    filter_upwards [h1, h2, hgs.ae_eq] with U hU1 hU2 hU3
    calc
      ⇑(T Ω) U = ⇑((lam0 : ℂ) • Ω) U := hU1
      _ = (lam0 : ℂ) • ⇑Ω U := hU2
      _ = (lam0 : ℂ) * (ω U : ℂ) := by rw [hU3]; simp only [smul_eq_mul]
  have hT_all : ∀ U, wilsonIntegralFn L N β K4 Ω U = (lam0 : ℂ) * (ω U : ℂ) :=
    eq_of_ae_continuous μ
      (wilsonIntegralFn_continuous L N β hβ K4 hKcont hKnn 1 hKbd Ω)
      (continuous_const.mul (Complex.continuous_ofReal.comp hgs.ω_cont))
      (hT_apply.symm.trans hT_ae)
  have hkernel_eigen : ∀ U,
      ∫ V, wilsonKernel β (cubicPlaquettes L) K4 U V * ω V ∂μ = lam0 * ω U := by
    intro U
    have hi := wilsonKernel_mul_integrable L N β hβ K4 hKcont hKnn 1 hKbd Ω U
    have h_eq := congrArg Complex.re (hT_all U)
    dsimp [wilsonIntegralFn] at h_eq
    change RCLike.re (∫ V, ((wilsonKernel β (cubicPlaquettes L) K4 U V : ℝ) : ℂ) * Ω V ∂μ) =
      ((lam0 : ℂ) * (ω U : ℂ)).re at h_eq
    rw [← integral_re hi] at h_eq
    have h_lhs : ∫ V, RCLike.re
        (((wilsonKernel β (cubicPlaquettes L) K4 U V : ℝ) : ℂ) * Ω V) ∂μ =
        ∫ V, wilsonKernel β (cubicPlaquettes L) K4 U V * ω V ∂μ := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [hgs.ae_eq] with V hV
      change (((wilsonKernel β (cubicPlaquettes L) K4 U V : ℝ) : ℂ) * ⇑Ω V).re = _
      rw [hV, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h_lhs] at h_eq
    simpa using h_eq
  have hmarkov : ∀ U, ∫ V, wilson4DDoobKernel L N β lam0 ω U V ∂ν = 1 := by
    intro U
    have hUpos : 0 < ω U := hgs.ω_pos U
    have hden : lam0 * ω U ≠ 0 := (mul_pos hlam0 hUpos).ne'
    rw [integral_withDensity_eq_integral_toReal_smul hdensity_meas hdensity_top
      (fun V => wilson4DDoobKernel L N β lam0 ω U V)]
    have hpoint : ∀ V,
        (density V).toReal • wilson4DDoobKernel L N β lam0 ω U V =
          (lam0 * ω U)⁻¹ * (wilsonKernel β (cubicPlaquettes L) K4 U V * ω V) := by
      intro V
      dsimp [density, wilson4DDoobKernel]
      rw [ENNReal.toReal_ofReal (sq_nonneg (ω V))]
      field_simp [(hgs.ω_pos V).ne', hden]
      ring
    calc
      (∫ V, (density V).toReal • wilson4DDoobKernel L N β lam0 ω U V ∂μ) =
          ∫ V, (lam0 * ω U)⁻¹ *
            (wilsonKernel β (cubicPlaquettes L) K4 U V * ω V) ∂μ := by
              apply MeasureTheory.integral_congr_ae
              filter_upwards with V
              exact hpoint V
      _ = (lam0 * ω U)⁻¹ *
          ∫ V, wilsonKernel β (cubicPlaquettes L) K4 U V * ω V ∂μ :=
            integral_const_mul _ _
      _ = 1 := by rw [hkernel_eigen U]; field_simp [hden]
  have hKd_meas : Measurable (Function.uncurry (wilson4DDoobKernel L N β lam0 ω)) := by
    unfold wilson4DDoobKernel
    have hnum := (continuous_cubicWilsonKernel L N β K4 hKcont).measurable
    have hden' : Measurable (fun p :
        GaugeField (cubicTorus3 L) (Matrix.specialUnitaryGroup (Fin N) ℂ) ×
          GaugeField (cubicTorus3 L) (Matrix.specialUnitaryGroup (Fin N) ℂ) =>
        lam0 * ω p.1 * ω p.2) :=
      (measurable_const.mul (hgs.ω_cont.measurable.comp measurable_fst)).mul
        (hgs.ω_cont.measurable.comp measurable_snd)
    exact hnum.div hden'
  have hKd_symm : ∀ U V,
      wilson4DDoobKernel L N β lam0 ω U V = wilson4DDoobKernel L N β lam0 ω V U := by
    intro U V
    unfold wilson4DDoobKernel
    rw [wilsonKernel_symm β (cubicPlaquettes L) K4 hKsymm U V]
    ring
  have hKd_bound : ∀ U V,
      wilson4DDoobKernel L N β lam0 ω U V ≤ 1 / (lam0 * c_lo ^ 2) := by
    intro U V
    have hnum := (wilsonKernel_cubic_le L N β hβ K4 hKnn 1 hKbd U V).2
    have hden_lo : lam0 * c_lo ^ 2 ≤ lam0 * ω U * ω V := by
      have hprod : c_lo * c_lo ≤ ω U * ω V :=
        mul_le_mul (hωbounds U).1 (hωbounds V).1 hc_lo.le
          (le_trans hc_lo.le (hωbounds U).1)
      nlinarith [mul_le_mul_of_nonneg_left hprod hlam0.le, sq_nonneg c_lo]
    have hden_pos : 0 < lam0 * c_lo ^ 2 := by positivity
    exact div_le_div₀ zero_le_one hnum hden_pos hden_lo
  have hcontract := doeblin_markov_l2_contraction ν
    (wilson4DDoobKernel L N β lam0 ω) hKd_meas (1 / (lam0 * c_lo ^ 2))
    hKd_bound hKd_symm hmarkov hεpos (min_le_left _ _) hminor
  have heigenvalue : ∀ {ρ : ℝ}
      (φ : GaugeField (cubicTorus3 L) (Matrix.specialUnitaryGroup (Fin N) ℂ) → ℂ)
      (hφ_meas : Measurable φ) (Bφ : ℝ) (hφ_bound : ∀ V, ‖φ V‖ ≤ Bφ),
      (∫ V, φ V ∂ν = 0) → 0 < ρ →
      (∀ U, ∫ V, (wilson4DDoobKernel L N β lam0 ω U V : ℂ) * φ V ∂ν =
        (ρ : ℂ) * φ U) →
      0 < ∫ V, ‖φ V‖ ^ 2 ∂ν → ρ ≤ Real.exp (-ε) := by
    intro ρ φ hφ_meas Bφ hφ_bound hmean hρ hφ_eig hφ_sq_pos
    exact doeblin_markov_eigenvalue_bound ν
      (wilson4DDoobKernel L N β lam0 ω) hKd_meas (1 / (lam0 * c_lo ^ 2))
      hKd_bound hKd_symm hmarkov hεpos (min_le_left _ _) hminor
      φ hφ_meas Bφ hφ_bound hmean hφ_eig hρ hφ_sq_pos
  refine ⟨Ω, ω, lam0, c_lo, c_hi, ε, hlam0, rfl, hgs, hc_lo, hc_hi,
    hωbounds, hεpos, min_le_left _ _, hminor, hνprob, hmarkov, ?_, ?_⟩
  · intro φ hφ_meas Bφ hφ_bound hmean
    exact le_trans (hcontract φ hφ_meas Bφ hφ_bound hmean).1
      (hcontract φ hφ_meas Bφ hφ_bound hmean).2
  · intro ρ φ hφ_meas Bφ hφ_bound hmean hρ hφ_eig hφ_sq_pos
    exact heigenvalue φ hφ_meas Bφ hφ_bound hmean hρ hφ_eig hφ_sq_pos

theorem wilson4DDoobKernel_eigenfunction_of_transfer_eigenfunction
    (L N : ℕ) [NeZero L] [NeZero N] (hN : 2 ≤ N) (β : ℝ) (hβ : 0 ≤ β)
    [MeasurableSpace (Matrix.specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.specialUnitaryGroup (Fin N) ℂ)]
    (ω : GaugeField (cubicTorus3 L) (Matrix.specialUnitaryGroup (Fin N) ℂ) → ℝ)
    (hω_cont : Continuous ω) (hω_pos : ∀ U, 0 < ω U)
    (lam0 : ℝ) (hlam0 : 0 < lam0) (c_lo : ℝ) (hc_lo : 0 < c_lo)
    (hω_lo : ∀ U, c_lo ≤ ω U)
    (Ω : HaarGaugeSpace (latticeHaarMeasure L N))
    (hω_ae : ⇑Ω =ᵐ[latticeHaarMeasure L N] (fun U => (ω U : ℂ)))
    (ρ : ℝ) (hρ : 0 < ρ)
    (w : HaarGaugeSpace (latticeHaarMeasure L N)) (c : ℂ) (hc : c ≠ 0)
    (hw_ne : w ≠ 0)
    (horth : ⟪w, Ω⟫_ℂ = 0)
    (hc_eq : c = ((lam0 * ρ : ℝ) : ℂ))
    (h_eig : wilsonIntegralOp L N β hβ (wilson4DKernel L N β)
      (continuous_wilson4DKernel L N (by omega) β hβ)
      (fun U U' => (Real.exp_pos _).le.trans
        (wilson4DKernel_bounds L N (by omega) β hβ U U').1)
      1 zero_le_one
      (fun U U' => (wilson4DKernel_bounds L N (by omega) β hβ U U').2) w = c • w)
    (hν_prob : MeasureTheory.IsProbabilityMeasure
      ((latticeHaarMeasure L N).withDensity
        (fun U => ENNReal.ofReal (ω U ^ 2)))) :
    ∃ φ : GaugeField (cubicTorus3 L) (Matrix.specialUnitaryGroup (Fin N) ℂ) → ℂ,
      Continuous φ ∧
      (∀ U, ‖φ U‖ ≤ (‖w‖ / ‖c‖) / c_lo) ∧
      (∫ V, φ V ∂((latticeHaarMeasure L N).withDensity
        (fun V => ENNReal.ofReal (ω V ^ 2))) = 0) ∧
      (0 < ∫ V, ‖φ V‖ ^ 2 ∂((latticeHaarMeasure L N).withDensity
        (fun V => ENNReal.ofReal (ω V ^ 2)))) ∧
      (∀ U, ∫ V, (wilson4DDoobKernel L N β lam0 ω U V : ℂ) * φ V
        ∂((latticeHaarMeasure L N).withDensity
          (fun V => ENNReal.ofReal (ω V ^ 2))) = (ρ : ℂ) * φ U) := by
  have hNpos : 1 ≤ N := by omega
  let K4 := wilson4DKernel L N β
  let hK_cont := continuous_wilson4DKernel L N hNpos β hβ
  let hK_nn : ∀ U U', 0 ≤ K4 U U' := fun U U' =>
    (Real.exp_pos _).le.trans (wilson4DKernel_bounds L N hNpos β hβ U U').1
  let hK_bd : ∀ U U', K4 U U' ≤ 1 := fun U U' =>
    (wilson4DKernel_bounds L N hNpos β hβ U U').2
  let T := wilsonIntegralOp L N β hβ K4 hK_cont hK_nn 1 zero_le_one hK_bd
  obtain ⟨hf_cont, hf_ae, hf_bd⟩ :=
    wilsonIntegralOp_eigenvector_continuous L N β hβ K4 hK_cont hK_nn
      1 zero_le_one hK_bd w c hc (by simpa [T, K4] using h_eig)
  let f : GaugeField (cubicTorus3 L) (Matrix.specialUnitaryGroup (Fin N) ℂ) → ℂ :=
    fun U => wilsonIntegralFn L N β K4 w U / c
  let φ : GaugeField (cubicTorus3 L) (Matrix.specialUnitaryGroup (Fin N) ℂ) → ℂ :=
    fun U => f U / (ω U : ℂ)
  let density : GaugeField (cubicTorus3 L) (Matrix.specialUnitaryGroup (Fin N) ℂ) → ENNReal :=
    fun U => ENNReal.ofReal (ω U ^ 2)
  let ν := (latticeHaarMeasure L N).withDensity density
  haveI : MeasureTheory.IsProbabilityMeasure ν := by
    simpa [ν, density] using hν_prob
  have hdensity_meas : Measurable density := by
    dsimp [density]
    exact ENNReal.measurable_ofReal.comp (hω_cont.pow 2).measurable
  have hdensity_top : ∀ᵐ U ∂(latticeHaarMeasure L N), density U < ⊤ := by
    filter_upwards with U
    exact ENNReal.ofReal_lt_top
  have hφ_cont : Continuous φ := by
    dsimp [φ]
    exact hf_cont.div (Complex.continuous_ofReal.comp hω_cont)
      (fun U => Complex.ofReal_ne_zero.mpr (ne_of_gt (hω_pos U)))
  have hφ_bd : ∀ U, ‖φ U‖ ≤ ((1 ^ 2 * ‖w‖ / ‖c‖) / c_lo) := by
    intro U
    have hω_norm : c_lo ≤ ‖(ω U : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hω_pos U)]
      exact hω_lo U
    have hf_bound : ‖f U‖ ≤ 1 ^ 2 * ‖w‖ / ‖c‖ := by
      simpa [f] using hf_bd U
    rw [show ‖φ U‖ = ‖f U‖ / ‖(ω U : ℂ)‖ by
      dsimp [φ]
      rw [norm_div]]
    calc
      ‖f U‖ / ‖(ω U : ℂ)‖ ≤ (1 ^ 2 * ‖w‖ / ‖c‖) / ‖(ω U : ℂ)‖ :=
        div_le_div_of_nonneg_right hf_bound (norm_nonneg _)
      _ ≤ (1 ^ 2 * ‖w‖ / ‖c‖) / c_lo :=
        div_le_div_of_nonneg_left (by positivity) hc_lo hω_norm
  have horth' : ⟪Ω, w⟫_ℂ = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  have hinner : ∫ V, starRingEnd ℂ (Ω V) * w V
      ∂(latticeHaarMeasure L N) = 0 := by
    rw [MeasureTheory.L2.inner_def] at horth'
    have hcinner : ∀ a b : ℂ, ⟪a, b⟫_ℂ = starRingEnd ℂ a * b := by
      intro a b
      have hone : ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ = 1 := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_num
      calc
        ⟪a, b⟫_ℂ = ⟪a • (1 : ℂ), b • (1 : ℂ)⟫_ℂ := by simp
        _ = starRingEnd ℂ a * (b * ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ) := by
          rw [inner_smul_left, inner_smul_right]
        _ = starRingEnd ℂ a * b := by rw [hone, mul_one]
    calc
      ∫ V, starRingEnd ℂ (Ω V) * w V ∂(latticeHaarMeasure L N) =
          ∫ V, ⟪Ω V, w V⟫_ℂ ∂(latticeHaarMeasure L N) := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with V
            rw [hcinner]
      _ = 0 := horth'
  have hbase_integral : ∫ V, f V * (ω V : ℂ)
      ∂(latticeHaarMeasure L N) = 0 := by
    calc
      ∫ V, f V * (ω V : ℂ) ∂(latticeHaarMeasure L N) =
          ∫ V, starRingEnd ℂ (Ω V) * w V ∂(latticeHaarMeasure L N) := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards [hf_ae, hω_ae] with V hw hΩ
            rw [hΩ, hw]
            simp only [Complex.conj_ofReal]
            ring
      _ = 0 := hinner
  have hmean_zero : ∫ V, φ V ∂ν = 0 := by
    rw [integral_withDensity_eq_integral_toReal_smul hdensity_meas hdensity_top φ]
    have hpoint : ∀ V, (density V).toReal • φ V = f V * (ω V : ℂ) := by
      intro V
      dsimp [density, φ]
      rw [ENNReal.toReal_ofReal (sq_nonneg (ω V))]
      push_cast
      field_simp [(hω_pos V).ne']
    calc
      ∫ V, (density V).toReal • φ V ∂(latticeHaarMeasure L N) =
          ∫ V, f V * (ω V : ℂ) ∂(latticeHaarMeasure L N) := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with V
            exact hpoint V
      _ = 0 := hbase_integral
  have hP_eig : ∀ U, ∫ V,
      (wilson4DDoobKernel L N β lam0 ω U V : ℂ) * φ V ∂ν = (ρ : ℂ) * φ U := by
    intro U
    have hchange := integral_withDensity_eq_integral_toReal_smul
      hdensity_meas hdensity_top (fun V =>
        (wilson4DDoobKernel L N β lam0 ω U V : ℂ) * φ V)
    rw [hchange]
    have hpoint : ∀ V,
        (density V).toReal •
          ((wilson4DDoobKernel L N β lam0 ω U V : ℂ) * φ V) =
          (((wilsonKernel β (cubicPlaquettes L) K4 U V : ℝ) : ℂ) * f V) /
            ((lam0 * ω U : ℝ) : ℂ) := by
      intro V
      dsimp [density, φ, wilson4DDoobKernel, K4]
      rw [ENNReal.toReal_ofReal (sq_nonneg (ω V))]
      push_cast
      field_simp [ne_of_gt hlam0, (hω_pos U).ne', (hω_pos V).ne']
    have h_integrand : (fun V =>
        (density V).toReal •
          ((wilson4DDoobKernel L N β lam0 ω U V : ℂ) * φ V)) =ᵐ[
            latticeHaarMeasure L N] (fun V =>
        (((wilsonKernel β (cubicPlaquettes L) K4 U V : ℝ) : ℂ) * f V) /
          ((lam0 * ω U : ℝ) : ℂ)) := by
      filter_upwards with V
      exact hpoint V
    rw [MeasureTheory.integral_congr_ae h_integrand]
    have hden_ne : ((lam0 * ω U : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_pos hlam0 (hω_pos U)).ne'
    have hfactor : ∫ V,
        (((wilsonKernel β (cubicPlaquettes L) K4 U V : ℝ) : ℂ) * f V) /
          ((lam0 * ω U : ℝ) : ℂ) ∂(latticeHaarMeasure L N) =
        (((lam0 * ω U : ℝ) : ℂ)⁻¹) *
          ∫ V, ((wilsonKernel β (cubicPlaquettes L) K4 U V : ℝ) : ℂ) * f V
            ∂(latticeHaarMeasure L N) := by
      calc
        _ = ∫ V, (((lam0 * ω U : ℝ) : ℂ)⁻¹) *
              (((wilsonKernel β (cubicPlaquettes L) K4 U V : ℝ) : ℂ) * f V)
              ∂(latticeHaarMeasure L N) := by
                apply MeasureTheory.integral_congr_ae
                filter_upwards with V
                field_simp [hden_ne]
        _ = (((lam0 * ω U : ℝ) : ℂ)⁻¹) *
              ∫ V, ((wilsonKernel β (cubicPlaquettes L) K4 U V : ℝ) : ℂ) * f V
                ∂(latticeHaarMeasure L N) := MeasureTheory.integral_const_mul _ _
    rw [hfactor]
    have hreplace : ∫ V,
        ((wilsonKernel β (cubicPlaquettes L) K4 U V : ℝ) : ℂ) * f V
          ∂(latticeHaarMeasure L N) =
        wilsonIntegralFn L N β K4 w U := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [hf_ae] with V hV
      rw [hV]
    rw [hreplace]
    have hfc : wilsonIntegralFn L N β K4 w U = c * f U := by
      dsimp [f]
      field_simp [hc]
    rw [hfc, hc_eq]
    dsimp [φ]
    have hωU_ne : (ω U : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (hω_pos U))
    field_simp [hωU_ne, hden_ne]
    push_cast
    ring
  have hφ_sq_pos : 0 < ∫ V, ‖φ V‖ ^ 2 ∂ν := by
    have hchange := integral_withDensity_eq_integral_toReal_smul
      hdensity_meas hdensity_top (fun V => ‖φ V‖ ^ 2)
    rw [hchange]
    have hpoint : ∀ V, (density V).toReal • ‖φ V‖ ^ 2 = ‖f V‖ ^ 2 := by
      intro V
      dsimp [density, φ]
      rw [ENNReal.toReal_ofReal (sq_nonneg (ω V))]
      simp only [smul_eq_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (hω_pos V)]
      field_simp [(hω_pos V).ne']
    have hval : (∫ V, (density V).toReal • ‖φ V‖ ^ 2
        ∂(latticeHaarMeasure L N)) = ∫ V, ‖f V‖ ^ 2
          ∂(latticeHaarMeasure L N) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with V
      exact hpoint V
    rw [hval]
    have hnorm : (∫ V, ‖f V‖ ^ 2 ∂(latticeHaarMeasure L N)) = ‖w‖ ^ 2 := by
      calc
        ∫ V, ‖f V‖ ^ 2 ∂(latticeHaarMeasure L N) =
            ∫ V, ‖w V‖ ^ 2 ∂(latticeHaarMeasure L N) := by
              apply MeasureTheory.integral_congr_ae
              filter_upwards [hf_ae] with V hV
              change w V = f V at hV
              rw [← hV]
        _ = ‖w‖ ^ 2 := (lp_norm_sq_eq_integral (latticeHaarMeasure L N) w).symm
    rw [hnorm]
    exact sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
  exact ⟨φ, hφ_cont, (by simpa using hφ_bd), hmean_zero, hφ_sq_pos, hP_eig⟩

/-- The finite-volume exact gap of the actual four-dimensional Wilson transfer
    operator is bounded below by its ground-state Doeblin rate. -/
theorem wilson4D_exact_gap_ge_doeblin_rate
    (L N : ℕ) [NeZero L] [NeZero N] (hN : 2 ≤ N) (β : ℝ) (hβ : 0 ≤ β)
    [MeasurableSpace (Matrix.specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.specialUnitaryGroup (Fin N) ℂ)] :
    ∃ ε Δ : ℝ, 0 < ε ∧ 0 < Δ ∧ ε ≤ Δ := by
  letI : NeZero N := ⟨by omega⟩
  have hNpos : 1 ≤ N := by omega
  obtain ⟨Ω, ω, lam0, c_lo, c_hi, ε, hlam0, hlam0_eq, hgs, hc_lo, hc_hi,
      hω_bounds, hε_pos, hε_le, hminor, hν_prob, hmarkov, hcontract,
      heigenvalue⟩ := wilson4D_ground_state_doeblin_minorization L N hN β hβ
  let T := wilson4DTransferOp L N hNpos β hβ
  let Tnorm : HaarGaugeSpace (latticeHaarMeasure L N) →L[ℂ]
      HaarGaugeSpace (latticeHaarMeasure L N) := ((lam0⁻¹ : ℝ) : ℂ) • T
  have hT_sa : ∀ x y, ⟪Tnorm x, y⟫_ℂ = ⟪x, Tnorm y⟫_ℂ := by
    intro x y
    change ⟪((lam0⁻¹ : ℝ) : ℂ) • T x, y⟫_ℂ =
      ⟪x, ((lam0⁻¹ : ℝ) : ℂ) • T y⟫_ℂ
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    congr 1
    exact wilson4DTransferOp_sa L N hNpos β hβ x y
  have hT_pos : ∀ x, 0 ≤ (⟪x, Tnorm x⟫_ℂ).re := by
    intro x
    change 0 ≤ (⟪x, ((lam0⁻¹ : ℝ) : ℂ) • T x⟫_ℂ).re
    rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr hlam0.le) (wilson4DTransferOp_pos L N hNpos β hβ x)
  have hT_compact : IsCompactOperator ⇑Tnorm := by
    obtain ⟨K, hK_comp, hK_nhds⟩ := wilson4DTransferOp_compact L N hNpos β hβ
    exact ⟨(((lam0⁻¹ : ℝ) : ℂ) • ·) '' K,
      hK_comp.image (continuous_const_smul _), by
        filter_upwards [hK_nhds] with x hx
        exact ⟨T x, hx, rfl⟩⟩
  have hT_le_one : ‖Tnorm‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    have hTnorm_eq : ‖T‖ = lam0 := by simpa [T] using hlam0_eq.symm
    calc
      ‖Tnorm x‖ = lam0⁻¹ * ‖T x‖ := by
        rw [show Tnorm x = ((lam0⁻¹ : ℝ) : ℂ) • T x by rfl,
          norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hlam0.le)]
      _ ≤ lam0⁻¹ * (lam0 * ‖x‖) :=
        mul_le_mul_of_nonneg_left
          (calc ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
            _ = lam0 * ‖x‖ := by rw [hTnorm_eq]) (inv_nonneg.mpr hlam0.le)
      _ = 1 * ‖x‖ := by rw [← mul_assoc, inv_mul_cancel₀ hlam0.ne', one_mul]
  have hT_Ω : Tnorm Ω = Ω := by
    change ((lam0⁻¹ : ℝ) : ℂ) • T Ω = Ω
    rw [show T Ω = (lam0 : ℂ) • Ω by simpa [T, wilson4DTransferOp, hlam0_eq] using hgs.eig,
      smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hlam0.ne',
      Complex.ofReal_one, one_smul]
  have hsimple : ∀ w, Tnorm w = (1 : ℂ) • w → ⟪w, Ω⟫_ℂ = 0 → w = 0 := by
    intro w hw horth
    apply hgs.simple w _ horth
    have hraw : T w = (lam0 : ℂ) • w := by
      calc
        T w = (lam0 : ℂ) • (Tnorm w) := by
          change T w = (lam0 : ℂ) • (((lam0⁻¹ : ℝ) : ℂ) • T w)
          rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hlam0.ne',
            Complex.ofReal_one, one_smul]
        _ = (lam0 : ℂ) • w := by simpa [hw]
    simpa [T, wilson4DTransferOp, hlam0_eq] using hraw
  let hT_Ω' := hT_Ω
  obtain ⟨hΔ_pos, _, hgap_spec⟩ :=
    wilsonExactGap_spec Tnorm Ω hT_sa hT_pos hT_compact hT_le_one hT_Ω' hsimple
  let Δ := wilsonExactGap Tnorm Ω hT_sa hT_Ω'
  by_cases hperp : wilsonPerpOp Tnorm Ω hT_sa hT_Ω' ≠ 0
  · obtain ⟨_, w, hw_unit, hw_orth, hw_eig⟩ := hgap_spec hperp
    let ρ : ℝ := Real.exp (-Δ)
    have hρ : 0 < ρ := Real.exp_pos _
    have hw_ne : w ≠ 0 := by
      intro hw
      rw [hw, norm_zero] at hw_unit
      norm_num at hw_unit
    have hraw_eig : T w = ((lam0 * ρ : ℝ) : ℂ) • w := by
      calc
        T w = (lam0 : ℂ) • (Tnorm w) := by
          change T w = (lam0 : ℂ) • (((lam0⁻¹ : ℝ) : ℂ) • T w)
          rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hlam0.ne',
            Complex.ofReal_one, one_smul]
        _ = (lam0 : ℂ) • ((ρ : ℂ) • w) := by
          rw [hw_eig]
        _ = ((lam0 * ρ : ℝ) : ℂ) • w := by rw [smul_smul, ← Complex.ofReal_mul]
    obtain ⟨φ, hφ_cont, hφ_bound, hφ_mean, hφ_sq, hφ_eig⟩ :=
      wilson4DDoobKernel_eigenfunction_of_transfer_eigenfunction
        L N hN β hβ ω hgs.ω_cont hgs.ω_pos lam0 hlam0 c_lo hc_lo
        (fun U => (hω_bounds U).1) Ω hgs.ae_eq ρ hρ w
        ((lam0 * ρ : ℝ) : ℂ) (Complex.ofReal_ne_zero.mpr (mul_pos hlam0 hρ).ne')
        hw_ne hw_orth rfl hraw_eig hν_prob
    have hρ_le := heigenvalue φ hφ_cont.measurable
      ((‖w‖ / ‖((lam0 * ρ : ℝ) : ℂ)‖) / c_lo)
      hφ_bound hφ_mean hρ hφ_eig hφ_sq
    have h_exp : Real.exp (-Δ) ≤ Real.exp (-ε) := by simpa [ρ] using hρ_le
    have hlinear : -Δ ≤ -ε := (Real.exp_le_exp).mp h_exp
    exact ⟨ε, Δ, hε_pos, hΔ_pos, by linarith⟩
  · have hzero : wilsonPerpOp Tnorm Ω hT_sa hT_Ω' = 0 := by
      by_contra hne
      exact hperp hne
    have hgap_one : Δ = 1 := by
      change (if ‖wilsonPerpOp Tnorm Ω hT_sa hT_Ω'‖ = 0 then 1 else
        -Real.log ‖wilsonPerpOp Tnorm Ω hT_sa hT_Ω'‖) = 1
      rw [if_pos (norm_eq_zero.mpr hzero)]
    exact ⟨ε, Δ, hε_pos, by rw [hgap_one]; norm_num,
      by rw [hgap_one]; exact hε_le⟩

end Imscribing.YangMills.WilsonDoeblinGap4D
