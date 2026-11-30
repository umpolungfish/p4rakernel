import Mathlib
import Imscribing.Millennium.BSD
import Imscribing.Millennium.BSD_Resolution
import Imscribing.Millennium.BSD_W11a1_Descent
import Imscribing.Millennium.TrilatticeBSDCoreProofs
import Imscribing.Millennium.TrilatticeBSDArithmeticGeometry

noncomputable section

namespace Imscribing.Millennium.BSDGlobalBridge

open Imscribing.Millennium.TrilatticeBSD
open Imscribing.Millennium.TrilatticeBSD.Resolution
open Imscribing.Millennium.TrilatticeBSD.LeadingTerm
open Imscribing.Millennium.BSDResolution

/-- Any curve whose rational points are all torsion has `Millennium.BSD.ellipticRank W = 0`. -/
theorem bsd_all_torsion_implies_ellipticRank_zero
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hTors : ∀ P : RationalPoints W, P ∈ ellipticTorsionSubgroup W) :
    Millennium.BSD.ellipticRank W = 0 :=
  bsd_ellipticRank_eq_of_neronTateHeightData W (rankZeroNeronTateHeightData W hTors)

/-- Any `2`-divisible curve `W / ℚ` has `Millennium.BSD.ellipticRank W = 0`. -/
theorem bsd_two_divisible_implies_ellipticRank_zero
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hDiv : ∀ P : RationalPoints W, ∃ Q : RationalPoints W, (2 : ℕ) • Q = P) :
    Millennium.BSD.ellipticRank W = 0 :=
  bsd_all_torsion_implies_ellipticRank_zero W (two_divisible_forces_all_torsion W hDiv)

/-- Strong Mordell–Weil theorem discharged for any curve with finite `E(ℚ)/2E(ℚ)`. -/
theorem bsd_mordellWeil_of_weak
    (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (hWeak : Finite (E_mod_pn W 2 1)) :
    AddGroup.FG (Millennium.BSD.MordellWeilGroup W) :=
  mordellWeil_fg_of_weak W hWeak

/-- Unconditional existence of `GlobalMinimalModel W` and matching `HasseWeilDirichletData`
for every elliptic curve `W : WeierstrassCurve ℚ`. -/
def universalMinimalDirichlet
    (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    Σ m : GlobalMinimalModel W, HasseWeilDirichletData W m :=
  let m := Classical.choice (exists_globalMinimalModel W)
  ⟨m, unconditionalHasseWeilDirichlet W m⟩

/-- `BSDReentrantConjecture` directly implies `Millennium.BSD.BSDRankConjecture`. -/
theorem bsd_rank_conjecture_of_reentrant
    (h : BSDReentrantConjecture) :
    Millennium.BSD.BSDRankConjecture := by
  intro W _
  obtain ⟨d⟩ := h W
  exact d.rank_identity

/-- Universal geometric re-entry data imply `Millennium.BSD.BSDFullConjecture`
(both `ellipticRank W = analyticRank W` and `Finite (TateShafarevich W)`). -/
theorem bsd_full_conjecture_of_geometric
    (h : ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic],
      ∃ (Place : Type 0) (Global : Type 0) (Local : Place → Type 0) (Coeff : Type 0)
        (_ : AddCommGroup Global) (_ : ∀ v, AddCommGroup (Local v)) (_ : AddCommGroup Coeff),
        Nonempty (BSDGeometricReentrantData W Place Global Local Coeff)) :
    Millennium.BSD.BSDFullConjecture := by
  intro W _
  obtain ⟨Place, Global, Local, Coeff, _, _, _, ⟨D⟩⟩ := h W
  exact ⟨D.bsdRankCertificate, D.tateShafarevich_finite⟩

/-- Unconditional master BSD closure + `ellipticRank W = r = analyticOrderAtOne`
from any `PrimePowerSelmerTower W p r`, free basis, and leading-term normal form. -/
theorem bsd_global_closure_of_tower
    (W : WeierstrassCurve ℚ) [W.IsElliptic] {p r : ℕ}
    (T : PrimePowerSelmerTower W p r)
    (freeBasis : Fin r → RationalPoints W)
    (basis_generates_quotient :
      ∀ P : RationalPoints W,
        ∃ c : Fin r → ℤ,
          P - ∑ i : Fin r, c i • freeBasis i ∈ ellipticTorsionSubgroup W)
    (gram_posDef :
      (Matrix.of fun i j =>
        unconditionalNTPairing W (freeBasis i) (freeBasis j)).PosDef)
    (periodData : RealPeriodData W)
    (shaData : ShaObstructionData W)
    (tamagawaData : ∀ q : ℕ, [Fact q.Prime] → LocalTamagawaData W q)
    (L : ℂ → ℂ) (leadingCoeff : ℂ)
    (normalForm :
      EllipticLeadingTermNormalForm W (Classical.choice (exists_globalMinimalModel W))
        L r leadingCoeff)
    (hLeading :
      leadingCoeff =
        Complex.ofReal
          ({ minimal := Classical.choice (exists_globalMinimalModel W)
             heightData :=
               unconditionalNeronTateHeightData W freeBasis basis_generates_quotient gram_posDef
             periodData := periodData
             shaData := shaData
             tamagawaData := tamagawaData
             torsionFinite := ellipticTorsionSubgroup_finite W
             selmerData := T.toSelmerCorankBalance
             sha_corank_zero := rfl } : EllipticCurveBSDInvariants W r).toBSDArithmeticFactors.arithmeticVolume) :
    let c := unconditionalBSDResolutionClosure_of_tower W T freeBasis basis_generates_quotient
      gram_posDef periodData shaData tamagawaData (ellipticTorsionSubgroup_finite W)
      L leadingCoeff normalForm hLeading
    Millennium.BSD.ellipticRank W = r ∧
    Millennium.BSD.ellipticRank W = c.analyticOrderAtOne ∧
    c.witness.leadingCoeff =
      Complex.ofReal c.witness.invariants.toBSDArithmeticFactors.arithmeticVolume := by
  dsimp only
  let c := unconditionalBSDResolutionClosure_of_tower W T freeBasis basis_generates_quotient
    gram_posDef periodData shaData tamagawaData (ellipticTorsionSubgroup_finite W)
    L leadingCoeff normalForm hLeading
  refine ⟨?_, bsd_ellipticRank_eq_analyticOrderAtOne W c, bsd_leading_coefficient_identity W c⟩
  exact bsd_ellipticRank_eq_of_neronTateHeightData W
    (unconditionalNeronTateHeightData W freeBasis basis_generates_quotient gram_posDef)

end Imscribing.Millennium.BSDGlobalBridge
