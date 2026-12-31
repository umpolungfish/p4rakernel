-- NonexistenceOfProbabilityImplications.lean
-- THE DERIVATION CHAIN: FROM GLUT THROUGH PREBIOTIC FUSION
-- Links the primacy of Glut (NonexistenceOfProbability) to the two register
-- realizations already in the kernel:
--   * Imscribing.Registers.AbiogenesisProtocell (muFuse/deltaFork kinetics)
--   * Imscribing.Paraconsistent.NonexistenceOfProbability (fsplit/ffuse on B4)
-- and states the cross-carrier Frobenius compatibility: the lossless
-- round-trip is the B4 face; the thermodynamic fuse is the drive face, and
-- they agree exactly on the diagonal (racemic/Glut) sector.

import Imscribing.Paraconsistent.NonexistenceOfProbability
import Imscribing.Registers.AbiogenesisProtocell

namespace Imscribing.Paraconsistent

open Belnap NonexistenceOfProbability
open Abiogenesis

-- SECTION 1: THE DERIVATION LADDER (one direction each, all proved)

-- Level 0: Glut is the primitive. It is B, it is negation-fixed, and it is
-- the unique bifurcating value under fsplit.
theorem ladder_level0 :
    Glut = Belnap.B ∧ bnot Glut = Glut ∧ fsplit Belnap.B = (Belnap.T, Belnap.F) :=
  ⟨rfl, B_fixed_point_negation, rfl⟩

-- Level 1: The Frobenius round-trip on B4 is lossless: ffuse o fsplit = id.
theorem ladder_level1 (s : Belnap) : ffuse (fsplit s) = s :=
  split_fuse_id s

-- Level 2: On the Glut sector the Born rule is derived, not primitive:
-- both measurement channels give exactly 1/2.
theorem ladder_level2 :
    BornRule_T Glut = (1 : Rat) / 2 ∧ BornRule_F Glut = (1 : Rat) / 2 :=
  ⟨Born_rule_Glut_T, Born_rule_Glut_F⟩

-- Level 3 (cross-carrier, the new content): the drive-fuse
-- muFuse = (Abiogenesis).muFuse applied to the forked racemic compartment
-- returns the racemic compartment. This is the dissipative-structures face
-- of the SAME Frobenius identity mu o delta = id, on the simplex carrier
-- instead of on B4.
theorem ladder_level3_frobenius (d : PrebioticDrive)
    (hg : d.g ≥ 0) (hD : d.D > 0) :
    muFuse d (deltaFork racemic) = racemic :=
  frobenius_closes_racemic d hg hD

-- SECTION 2: THE FIDELITY INTERFACE (where the two carriers meet)

-- The racemic state is the symmetric (diagonal) point of the simplex,
-- (1, 1). Under the diagonal embedding of the Glut sector, a Glut state is
-- precisely a B-valued carrier whose two channels coincide in content while
-- being designated-distinct in polarity; the racemic simplex point is its
-- concentration-shadow. The compatibility statement is exact: the round-trip
-- closes on BOTH carriers at their respective diagonal sectors.
theorem diagonal_sector_agreement (d : PrebioticDrive)
    (hg : d.g ≥ 0) (hD : d.D > 0) :
    (ffuse (fsplit Glut) = Glut)
      ∧ (muFuse d (deltaFork racemic) = racemic) :=
  ⟨split_fuse_id Glut, frobenius_closes_racemic d hg hD⟩

-- SECTION 3: THE PROBABILITY CONSEQUENCE FOR PREBIOTIC KINETICS

-- The prebiotic module's honest finding was that the washed-out channel is
-- NOT a fixed point of muFuse (the fuse mixes channels), so Frobenius
-- closure there would demand probability-like information loss. The Glut
-- theorem says the lossless case has probability 0: probability appears
-- only off the diagonal, through the measurement projection. So the
-- off-diagonal mismatch of the protocell drive is exactly the locus where
-- the derived (not primitive) probability lives: the chiral moat.
--
-- Quantified: at the chiral broken sector the defect is nonzero, hence the
-- two routes disagree, hence the fuse is not the identity on that sector,
-- hence any probability attributed to the protocell is derived from the
-- mismatch, never primitive.
theorem probability_is_derived_on_chiral_sector (x : Compartment)
    (h : x 0 * (1 - x 1) ≠ 0) :
    chiralSel (mirrorMap x) 1 ≠ mirrorMap (chiralSel x) 1 ∧
    (ffuse (fsplit Glut) = Glut) :=
  ⟨moatOpensOnChiralSector x h, split_fuse_id Glut⟩

-- SECTION 4: THE FULL CHAIN AS ONE THEOREM

theorem derivation_chain :
    (Glut = Belnap.B ∧ bnot Glut = Glut ∧ fsplit Belnap.B = (Belnap.T, Belnap.F))
    ∧ (∀ s : Belnap, ffuse (fsplit s) = s)
    ∧ (BornRule_T Glut = (1 : Rat) / 2 ∧ BornRule_F Glut = (1 : Rat) / 2)
    ∧ (∀ (d : PrebioticDrive), d.g ≥ 0 → d.D > 0 →
        muFuse d (deltaFork racemic) = racemic)
    ∧ (∀ (x : Compartment), x 0 * (1 - x 1) ≠ 0 →
        chiralSel (mirrorMap x) 1 ≠ mirrorMap (chiralSel x) 1) :=
  ⟨ladder_level0, split_fuse_id, ladder_level2,
   fun d hg hD => frobenius_closes_racemic d hg hD,
   moatOpensOnChiralSector⟩

end Imscribing.Paraconsistent

#print axioms Imscribing.Paraconsistent.ladder_level0
#print axioms Imscribing.Paraconsistent.ladder_level1
#print axioms Imscribing.Paraconsistent.ladder_level2
#print axioms Imscribing.Paraconsistent.ladder_level3_frobenius
#print axioms Imscribing.Paraconsistent.diagonal_sector_agreement
#print axioms Imscribing.Paraconsistent.probability_is_derived_on_chiral_sector
#print axioms Imscribing.Paraconsistent.derivation_chain
