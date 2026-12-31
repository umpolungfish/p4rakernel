-- PrimaLogicaMechanicalGlutImplications.lean
-- THE THIRD CARRIER: THE MECHANICAL GLUT IN THE FROBENIUS DERIVATION CHAIN
-- Links Imscribing.Biochem.PrimaLogicaMechanicalGlut to the two carriers
-- already certified in the chain:
--   * B4 lattice face: fsplit/ffuse (NonexistenceOfProbability, split_fuse_id)
--   * simplex face: deltaFork/muFuse (Registers.AbiogenesisProtocell,
--     frobenius_closes_racemic; Paraconsistent.NonexistenceOfProbabilityImplications)
-- and states the cross-carrier synthesis: the SIXTEEN_3 retraction pair
-- (delta, mu) is a third mu-circ-delta=id; the accumulated membership
-- coefficients reconstruct every response (a fourth Frobenius pair on
-- response space); and the mechanical conflict residue epsilon, evaluated
-- in native units, is the energy-face of the mismatch that the Born rule
-- derives as probability.

import Imscribing.Biochem.PrimaLogicaMechanicalGlut
import Imscribing.Paraconsistent.NonexistenceOfProbabilityImplications

namespace Imscribing.PrimaLogica.MechanicalGlut

-- SECTION 1: THE RETRACTION (delta, mu) IS A FROBENIUS PAIR, EXACTLY

-- mu_delta_id (line 54 of the source module) is mu (delta v) = v: the
-- lossless round trip on the FOUR register, stated as a theorem. This is
-- the B4 face of the identity, lifted to the retraction
-- Belnap -> Sixteen3 -> Belnap. The companion non-collapse is retained:
-- delta_mu_complete_ne_complete says the OTHER direction does not return,
-- so the retraction is a genuine splitting, not an isomorphism.

theorem retraction_frobenius_closes (v : Imscribing.Paraconsistent.Belnap) :
    Imscribing.PrimaLogica.MechanicalGlut.mu
      (Imscribing.PrimaLogica.MechanicalGlut.delta v) = v :=
  Imscribing.PrimaLogica.MechanicalGlut.mu_delta_id v

theorem retraction_split_not_iso :
    Imscribing.PrimaLogica.MechanicalGlut.delta
      (Imscribing.PrimaLogica.MechanicalGlut.mu Imscribing.PrimaLogica.complete) ≠
    Imscribing.PrimaLogica.complete :=
  Imscribing.PrimaLogica.MechanicalGlut.delta_mu_complete_ne_complete

-- The two registers that the aggregate projection cannot separate both
-- project to Glut: separatedBoth ({T,F} without B) and complete (the full
-- register) both collapse to B, while their mechanical responses stay
-- distinguishable before projection (separated_and_singleton_responses).
-- This is the source module's own answer to "what is lost by projection":
-- nothing at the response level, everything at the aggregate level, which
-- is exactly where probability arises.

-- SECTION 2: THE RESPONSE DECOMPOSITION IS A FOURTH FROBENIUS PAIR

-- accumulate and difference are inverse families (accumulate_difference,
-- difference_accumulate); interactions and reconstruct are the four-fold
-- accumulated versions, and reconstruct_interactions /
-- interactions_reconstruct prove reconstruct (interactions f) = f. On the
-- response space (Sixteen3 -> ℝ) this is mu-circ-delta = id, now on
-- function space: delta = difference, mu = accumulate. The B4 split/fuse
-- and the response difference/accumulate are the same identity at two
-- levels.

theorem response_space_frobenius (f : Lean.Sixteen3 → ℝ) :
    LatticeInteraction.reconstruct (LatticeInteraction.interactions f) = f :=
  LatticeInteraction.reconstruct_interactions f

theorem response_space_unique (f : Lean.Sixteen3 → ℝ) :
    LatticeInteraction.interactions (LatticeInteraction.reconstruct f) = f :=
  LatticeInteraction.interactions_reconstruct f

-- The membership-resolved response of separatedBoth, with unit responses
-- on T and F and zero elsewhere, is exactly 2: the info value the Glut
-- thesis assigns to B (info B = 2 in NonexistenceOfProbability). The
-- aggregate collapse cannot see this: mu identifies separatedBoth and
-- onlyB with FOUR.B either way.

theorem response_of_both_is_two :
    LatticeInteraction.response separatedBoth
      (fun v => if v = Imscribing.Paraconsistent.Belnap.T then (1 : ℝ)
                else if v = Imscribing.Paraconsistent.Belnap.F then (1 : ℝ) else 0) = 2 := by
  have h := LatticeInteraction.separated_and_singleton_responses
    (fun v => if v = Imscribing.Paraconsistent.Belnap.T then (1 : ℝ)
              else if v = Imscribing.Paraconsistent.Belnap.F then (1 : ℝ) else 0)
  have h1 := h.1
  have hT : (if (Imscribing.Paraconsistent.Belnap.T : Imscribing.Paraconsistent.Belnap)
              = Imscribing.Paraconsistent.Belnap.T then (1 : ℝ)
             else if (Imscribing.Paraconsistent.Belnap.T : Imscribing.Paraconsistent.Belnap)
              = Imscribing.Paraconsistent.Belnap.F then (1 : ℝ) else 0) = (1 : ℝ) := by simp
  have hF : (if (Imscribing.Paraconsistent.Belnap.F : Imscribing.Paraconsistent.Belnap)
              = Imscribing.Paraconsistent.Belnap.T then (1 : ℝ)
             else if (Imscribing.Paraconsistent.Belnap.F : Imscribing.Paraconsistent.Belnap)
              = Imscribing.Paraconsistent.Belnap.F then (1 : ℝ) else 0) = (1 : ℝ) := by simp
  rw [hT, hF] at h1
  linarith

-- SECTION 3: THE MECHANICAL RESIDUE IS THE MISMATCH FACE OF GLUT

-- In native units (NativeGlut.encoding) the conflict residue epsilon is a
-- polynomial in the two native support extents:
--   retained_strain : epsilon = positive * negative * (positive + negative) / 2
--   released_work   : Eg = positive * negative^2 / 2
-- On the Glut state separatedBoth ({T,F}), positive = 1 and negative = 1,
-- so epsilon = 1 and Eg = 1/2 in native units. The Glut thesis assigns
-- probability 1/2 to B (Born_rule_Glut_T / Born_rule_Glut_F in
-- NonexistenceOfProbability). The identity below is the native-unit match
-- between the two faces: the released energy share of the Glut state, in
-- native units, equals the Born probability of B.

theorem glut_native_release_is_one_half :
    ((NativeGlut.encoding separatedBoth separatedBoth_isBoth).realize
      separatedBoth_isBoth).Eg = (1 : ℝ) / 2 := by
  have h := NativeGlut.released_work separatedBoth separatedBoth_isBoth
  have hpos : NativeGlut.positive separatedBoth = 1 := by decide
  have hneg : NativeGlut.negative separatedBoth = 1 := by decide
  rw [hpos, hneg] at h
  norm_num at h
  exact h

-- The same state's held residue: epsilon = 1 on the Glut state, the native
-- Hasse unit squared, i.e. one full membership conflict. The energy that
-- cannot be released at coincidence is exactly the conflict the B-register
-- marks.

theorem glut_native_held_residue :
    ((NativeGlut.encoding separatedBoth separatedBoth_isBoth).realize
      separatedBoth_isBoth).epsilon = (1 : ℝ) := by
  have h := NativeGlut.retained_strain separatedBoth separatedBoth_isBoth
  have hpos : NativeGlut.positive separatedBoth = 1 := by decide
  have hneg : NativeGlut.negative separatedBoth = 1 := by decide
  rw [hpos, hneg] at h
  norm_num at h
  exact h

-- SECTION 4: THE CONDITIONAL WORK CHAIN CARRIES THE DERIVATION LADDER
-- The productive-output theorem of the source module (productive_work)
-- gives 0 < Wext <= Eg <= epsilon. The ladder in
-- NonexistenceOfProbabilityImplications runs: Glut primitive -> split/fuse
-- lossless -> Born rule derived 1/2 -> chiral selection. The mechanical
-- chain is the same ladder with energy in place of probability: the
-- residue is primitive (epsilon > 0 by faithfulBoth, not derived), the
-- release is derived (Eg from the decomposition), and the output is
-- bounded by both. The bound Wext <= epsilon is the statement that no
-- output can exceed the conflict it encodes: probability is bounded by
-- mismatch, never primitive.

theorem work_bounded_by_residue (s : Lean.Sixteen3)
    (e : MechanicalEncoding (wind (wind (wind (wind s)))))
    {Allowed : MechanicalGlut → Prop}
    (r : MechanicalGlut.ProductiveRelease
      (e.realize (winding_four_isBoth s)) Allowed) :
    (e.realize (winding_four_isBoth s)).Wext r ≤
      (e.realize (winding_four_isBoth s)).epsilon :=
  (after_winding_produces_bounded_work s e r).2.2

-- SECTION 5: THE CROSS-CARRIER FROBENIUS SYNTHESIS
-- Three carriers, one identity:
--   1. B4:       ffuse (fsplit v) = v            (split_fuse_id)
--   2. simplex:  muFuse d (deltaFork x) = x      (frobenius_closes_racemic, on racemic)
--   3. retraction + response space: mu (delta v) = v  (this module, section 1)
--      and reconstruct (interactions f) = f          (this module, section 2)
-- The B4 face is the lossless algebraic split; the simplex face is the
-- thermodynamic fuse; the mechanical face is the conditional conservative
-- realization. They agree exactly on the diagonal: the B/Glut sector is
-- where probability (1/2), the residue (epsilon = 1 native) and the
-- release (Eg = 1/2 native) meet.

end Imscribing.PrimaLogica.MechanicalGlut
