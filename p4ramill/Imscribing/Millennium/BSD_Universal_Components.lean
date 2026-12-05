import Imscribing.Millennium.BSD_Unconditional
import Imscribing.Millennium.BSD_Global_Bridge

namespace Imscribing.Millennium.BSDResolution

open Millennium.BSD
open Imscribing.Millennium.TrilatticeBSD
open Imscribing.Millennium.TrilatticeBSD.Resolution

structure ArithmeticLocalWitness (W : WeierstrassCurve ℚ) [W.IsElliptic] where
  periodData : RealPeriodData W
  shaData : ShaObstructionData W
  tamagawaData : ∀ q : ℕ, [Fact q.Prime] → LocalTamagawaData W q

structure SelmerAndLFunctionWitness
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hWeak : Finite (E_mod_pn W 2 1))
    (loc : ArithmeticLocalWitness W) where
  p : ℕ
  tower : PrimePowerSelmerTower W p (Millennium.BSD.ellipticRank W)
  leadingCoeff : ℂ
  normalForm :
    EllipticLeadingTermNormalForm W
      (Classical.choice (exists_globalMinimalModel W))
      (LFunction W) (Millennium.BSD.ellipticRank W) leadingCoeff
  hLeading :
    leadingCoeff =
      Complex.ofReal
        ({ minimal := Classical.choice (exists_globalMinimalModel W)
           heightData :=
             Imscribing.Millennium.BSDGlobalBridge.unconditionalNeronTateHeightData_of_fg W
               (mordellWeil_fg_of_weak W hWeak)
           periodData := loc.periodData
           shaData := loc.shaData
           tamagawaData := loc.tamagawaData
           torsionFinite := ellipticTorsionSubgroup_finite W
           selmerData := tower.toSelmerCorankBalance
           sha_corank_zero := rfl } :
          EllipticCurveBSDInvariants W
            (Millennium.BSD.ellipticRank W)).toBSDArithmeticFactors.arithmeticVolume
noncomputable def closure_of_weak_mw
    {W : WeierstrassCurve ℚ} [W.IsElliptic]
    (hWeak : Finite (E_mod_pn W 2 1))
    (loc : ArithmeticLocalWitness W)
    (w : SelmerAndLFunctionWitness W hWeak loc) :
    BSDResolutionClosure W :=
  w.tower.toBSDResolutionClosure
    (Classical.choice (exists_globalMinimalModel W))
    (Imscribing.Millennium.BSDGlobalBridge.unconditionalNeronTateHeightData_of_fg W
      (mordellWeil_fg_of_weak W hWeak))
    loc.periodData loc.shaData loc.tamagawaData
    (ellipticTorsionSubgroup_finite W)
    (LFunction W) w.leadingCoeff w.normalForm w.hLeading

theorem bsd_full_of_weak_mw_witnesses
    (hWeak : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic], Finite (E_mod_pn W 2 1))
    (hLoc : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic], Nonempty (ArithmeticLocalWitness W))
    (hSL : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic] (loc : ArithmeticLocalWitness W),
      Nonempty (SelmerAndLFunctionWitness W (hWeak W) loc)) :
    BSDFullConjecture := by
  refine bsd_full_of_universal_closure ?_
  intro W inst
  rcases hLoc W with ⟨loc⟩
  rcases hSL W loc with ⟨w⟩
  exact ⟨closure_of_weak_mw (hWeak W) loc w, rfl, rfl⟩

end Imscribing.Millennium.BSDResolution

#print axioms Imscribing.Millennium.BSDResolution.closure_of_weak_mw
#print axioms Imscribing.Millennium.BSDResolution.bsd_full_of_weak_mw_witnesses
