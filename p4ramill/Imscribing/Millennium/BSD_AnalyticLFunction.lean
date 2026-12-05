import Imscribing.Millennium.BSD_Universal_Components

namespace Imscribing.Millennium.BSDResolution

open Millennium.BSD
open Imscribing.Millennium.TrilatticeBSD

structure ModularContinuationData (W : WeierstrassCurve ℚ) [W.IsElliptic] where
  L : ℂ → ℂ
  entire : Differentiable ℂ L
  matches_LSeries :
    ∀ s : ℂ, (3 / 2 : ℝ) < s.re →
      L s = LSeries (unconditionalHasseWeilDirichlet W
        (Classical.choice (exists_globalMinimalModel W))).coeff s
  conductor : ℕ
  conductor_pos : 0 < conductor
  rootNumber : ℂ
  rootNumber_sq : rootNumber = 1 ∨ rootNumber = -1
  functional_equation :
    ∀ s : ℂ,
      (conductor : ℂ) ^ (s / 2) * ((2 * Real.pi : ℂ) ^ (-s)) * Complex.Gamma s * L s =
        rootNumber *
          ((conductor : ℂ) ^ ((2 - s) / 2) * ((2 * Real.pi : ℂ) ^ (-(2 - s))) *
            Complex.Gamma (2 - s) * L (2 - s))
noncomputable def continuedLFunction (W : WeierstrassCurve ℚ) [W.IsElliptic] : ℂ → ℂ := by
  classical
  exact if h : Nonempty (ModularContinuationData W) then (Classical.choice h).L else LFunction W

theorem continuedLFunction_eq_LSeries_of_re_gt
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (s : ℂ) (hs : (3 / 2 : ℝ) < s.re) :
    continuedLFunction W s =
      LSeries (unconditionalHasseWeilDirichlet W
        (Classical.choice (exists_globalMinimalModel W))).coeff s := by
  classical
  dsimp [continuedLFunction]
  split_ifs with h
  · exact (Classical.choice h).matches_LSeries s hs
  · rfl

end Imscribing.Millennium.BSDResolution

#print axioms Imscribing.Millennium.BSDResolution.continuedLFunction
#print axioms Imscribing.Millennium.BSDResolution.continuedLFunction_eq_LSeries_of_re_gt

namespace Imscribing.Millennium.BSDResolution

open Millennium.BSD
open Imscribing.Millennium.TrilatticeBSD

noncomputable def continuedAnalyticRank (W : WeierstrassCurve ℚ) [W.IsElliptic] : ℕ := by
  classical
  exact if h : ∃ (r : ℕ) (a : ℂ),
      Nonempty (EllipticLeadingTermNormalForm W
        (Classical.choice (exists_globalMinimalModel W)) (continuedLFunction W) r a)
    then Classical.choose h else 0

theorem analyticOrderAtOne_eq_continuedAnalyticRank
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (c : Imscribing.Millennium.TrilatticeBSD.Resolution.BSDResolutionClosure W)
    (hMin : c.witness.invariants.minimal = Classical.choice (exists_globalMinimalModel W))
    (hL : c.witness.L = continuedLFunction W) :
    c.analyticOrderAtOne = continuedAnalyticRank W := by
  classical
  dsimp [continuedAnalyticRank]
  have hOrdRank : c.analyticOrderAtOne = c.witness.rank :=
    c.rank_equals_ord_vanishing.2.symm.trans c.master_bsd_resolution_closure.2.1
  have hNF_witness :
      EllipticLeadingTermNormalForm W
        (Classical.choice (exists_globalMinimalModel W))
        (continuedLFunction W) c.witness.rank c.witness.leadingCoeff := by
    have hNF := c.witness.normalForm
    rw [hMin, hL] at hNF
    exact hNF
  split_ifs with h
  · rcases Classical.choose_spec h with ⟨_a, hNonempty⟩
    exact hOrdRank.trans
      (EllipticLeadingTermNormalForm.order_unique hNF_witness (Classical.choice hNonempty))
  · exfalso
    exact h ⟨c.witness.rank, c.witness.leadingCoeff, ⟨hNF_witness⟩⟩

end Imscribing.Millennium.BSDResolution

#print axioms Imscribing.Millennium.BSDResolution.continuedAnalyticRank
#print axioms Imscribing.Millennium.BSDResolution.analyticOrderAtOne_eq_continuedAnalyticRank
