import Imscribing.Paraconsistent.TensorFiltrationDepth
import Imscribing.Paraconsistent.FiveStandardReadings

/-!
# Check: the conveyance certificate for the tensor filtration module

Run, from the p4ramill root:

    lake build Imscribing.Paraconsistent.Check

A pass is a zero exit, no errors, and eighty-five axiom audit lines each
reading "does not depend on any axioms". Any line naming an axiom is a
failure. The module itself carries the proofs; this file carries the
reading of them, one section per claim of the manuscript, each theorem
restated with a one-line gloss and instantiated where a number helps.

The map from manuscript to kernel:

| manuscript | kernel |
| --- | --- |
| §1-§2 hinge, leading terms, fermionic case | mat2_comm_entry, sgen_anticomm |
| §6 depth-loss law | depth_loss_additive, depth_loss_law, homogeneous_law_unique, depth_zero_no_loss |
| §6 measurement, support filtration | supportClass_mono, supportClass_mul, support_f0_commutator_ne |
| §8 two depths, identification | supportSize_envHat, supportSize_envHat_full, envHat_flagS |
| §9 two-parameter Rees algebra | inBiFiltration_mul, biRees_contains, biRees_mul, biRees_eval |
| §10-§11 the paraconsistent base, superposition is the glut | superposition_glut, walk_ends, no_explosion, re_entry_not_void, orders_distinct, collapse_surj_not_inj |
| §12 the bridge | moat_embed, bridge_mono, bridge_bounded, bridge_strict, bridge_terminus, bridge_stable, bridge_full, bridge_realizes, bridge_phase_split, bridge_collapse_sink, bridge_collapse_local |
| §15 five standard readings | weyl_eval, lagrange, cs2, robertson_qubit, bell_not_product, retained_not_destroyed, emission |
-/

namespace TensorFiltrationDepthCheck

open TensorFiltrationDepthTemplate
open FiveStandardReadings

/-! ## 1. The base is FOUR, the classical two are a reading (§10, §11)

The truth values are the subsets of {T, F}: Neither, False, True, Both.
The three orders are mutually distinct, the negation re-entry fixes Both,
the informational walk closes at Both, and the classical reading folds
True and Both onto one value while they remain distinct. -/

#check @superposition_glut
#check @walk_ends
#check @no_explosion
#check @re_entry_not_void
#check @orders_distinct
#check @collapse_surj_not_inj

/-- The same pair (False, True) read three ways: incomparable in the
information order, False below True in the truth order, True below False
in the falsity order. No order is derivable from another. -/
example : infoLe vF vT = false ∧ truthLe vF vT = true ∧ falseLe vF vT = false := by
  decide

/-- The fold: True and Both disclose the same classical value while being
distinct states of the base. A difference in resolution, not in being. -/
example : classicalReading vT = classicalReading vB ∧ vT ≠ vB := by
  decide

/-- At the Both state the mark holds, its negation holds, and the state is
not the void. No explosion. -/
example : vB.1 = true ∧ (pneg vB).1 = true ∧ vB ≠ vN ∧ pneg vB = vB := by
  decide

/-! ## 2. The depth-loss law (§6)

Eight record sites, five of them distinguishing the alternatives. Each
distinguishing record contributes the per-round rate, the silent sites
contribute one, the total factor is the rate to the record-difference
depth, and across rounds the rates compose additively. Zero depth loses
nothing in any number of rounds, the Born weights of the disclosure are
fixed points of the walk. -/

#check @depth_loss_additive
#check @depth_loss_law
#check @homogeneous_law_unique
#check @depth_zero_no_loss

/-- Five of eight sites distinguish the alternatives. -/
def flags5 : Fin 8 → Bool := fun k => decide (k.val < 5)

/-- The record-difference depth counts the distinguishing sites. -/
example : depthCount 8 flags5 = 5 := by decide

/-- At rate 2 per distinguishing record the one-round factor is 32, the
three silent sites contribute nothing. -/
example : prodFin 8 (fun k => if flags5 k = true then 2 else 1) = 32 := by decide

/-- Three rounds compose the factor additively, 32 cubed. -/
example : (prodFin 8 (fun k => if flags5 k = true then 2 else 1)) ^ 3 = 32768 := by
  decide

/-- At depth zero the factor is 1 in every round, for every rate. -/
example (n : Nat) :
    (prodFin 8 (fun _ : Fin 8 => if false = true then 3 else 1)) ^ n = 1 :=
  depth_zero_no_loss 8 n 3

/-! ## 3. The support filtration does not collapse (§6, §8)

The support filtration nests and multiplies, and its degree zero is not
the almost-commutative degree zero: a concrete 2x2 instance paired with
the one-site record carries a nonzero self-commutator at degree zero.
The support filtration measures distribution, not noncommutativity. -/

#check @supportClass_mono
#check @supportClass_mul
#check @support_f0_commutator_ne
#check @mat2_comm_entry

/-- The commutator entry of the matrix units, the 1 the theorem reads off. -/
example : mat2Sub (mat2Mul e01 e10) (mat2Mul e10 e01) ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 :=
  mat2_comm_entry

/-! ## 4. The record axis is the support axis (§8)

The conjugate record element carries the True record exactly at the
distinguishing sites, so its operator-support depth equals the
record-difference depth, exactly, and the fully distinguishing record
realizes the maximal depth. The second filtration axis is realized, not
labeled. -/

#check @envHat_flagS
#check @supportSize_envHat
#check @supportSize_envHat_full

/-- The conjugate element of the five-site record has support depth 5. -/
example : supportSize (envHat flags5) = 5 := supportSize_envHat flags5

/-- The fully distinguishing record realizes the maximal depth 8. -/
example : supportSize (envHat (fun _ : Fin 8 => true)) = 8 := supportSize_envHat_full

/-! ## 5. The two-parameter Rees algebra (§9)

The bifiltration multiplies componentwise, and the two-parameter Rees
presentation generates, multiplies, and specializes: each grade embeds
in the specialized algebra through its coefficient. -/

#check @inBiFiltration_mul
#check @biRees_contains
#check @biRees_mul
#check @biRees_eval

/-! ## 6. The fermionic certificate (§2)

The exterior relations of the two-generator graded model: the odd
generators anticommute and square to zero. The leading structure of the
Clifford case is supercommutativity, the graded form of the hinge. -/

#check @sgen_anticomm

/-! ## 7. The bridge (§12)

The classical outcome-selection claim is an unprovable existential on the
paraconsistent base: the direct witness fails, only the double-negation
closure holds. The bridge replaces it with the record-writing walk:
information-monotone, bounded by one site per round, strict until the
terminus, stable past it, realized as support depth on the record axis
while the algebraic axis stands still, with the disclosure collapse
licensed exactly at the re-entry sink. -/

#check @moat_embed
#check @bridge_mono
#check @bridge_bounded
#check @bridge_strict
#check @bridge_terminus
#check @bridge_stable
#check @bridge_full
#check @bridge_phase_split
#check @bridge_collapse_sink
#check @bridge_collapse_local

/-- The walk on eight sites: round 0 writes nothing, round 3 has written
three records, round 8 is the terminus, round 15 reads the same total
record as round 8. -/
example : depthCount 8 (bridgePath 8 0) = 0 := by decide
example : depthCount 8 (bridgePath 8 3) = 3 := by decide
example : depthCount 8 (bridgePath 8 8) = 8 := bridge_terminus 8
example : depthCount 8 (bridgePath 8 15) = 8 := bridge_stable 8 7

/-- The step is bounded: round 6 adds at most one record to round 5. -/
example : depthCount 8 (bridgePath 8 6) ≤ depthCount 8 (bridgePath 8 5) + 1 :=
  bridge_bounded 8 5

/-- Before the terminus the walk is strict: round 3 has not reached 8. -/
example : depthCount 8 (bridgePath 8 3) < 8 := bridge_strict 8 3 (by decide)

/-- The collapse is licensed exactly at the sink. -/
example : bridgeBox vB ∧ ¬ bridgeBox vT ∧ ¬ bridgeBox vN ∧ ¬ bridgeBox vF := by
  decide

/-! ## 8. The headline

The certificate in one statement, assembled from the certified theorems:
the Both state is no classical outcome, the classical two are a fold of
the four, the collapse is licensed only at the sink, the walk terminates
and stabilizes at the maximal depth, and the degree-zero support class
does not collapse. -/

theorem headline :
    (vB ≠ vT ∧ vB ≠ vF ∧ vB ≠ vN) ∧
      (classicalReading vT = classicalReading vB ∧ vT ≠ vB) ∧
      (∀ x : PV, bridgeBox x → x = vB) ∧
      (supportSize (envHat (fun _ : Fin 8 => true)) = 8) ∧
      (depthCount 8 (bridgePath 8 15) = 8) ∧
      (∃ z w : Mat2 × Env PV 1,
        inSupportClass 0 z.1 z.2 ∧ inSupportClass 0 w.1 w.2 ∧
          mat2Sub (compMat2Mul z w).1 (compMat2Mul w z).1 ≠ mat2Zero) :=
  ⟨⟨moat_embed.1, moat_embed.2.1, moat_embed.2.2.1⟩,
    ⟨collapse_surj_not_inj.2.2.1, collapse_surj_not_inj.2.2.2⟩,
    bridge_collapse_local.2.2.2,
    supportSize_envHat_full,
    bridge_stable 8 7,
    support_f0_commutator_ne⟩

/-! ## 9. The axiom audit

Fifty-two load-bearing theorems. A pass is every line below reading
"does not depend on any axioms". -/

#print axioms headline
#print axioms pow_pow
#print axioms mul_pow_nat
#print axioms depth_loss_additive
#print axioms prodFin_depth
#print axioms depth_loss_law
#print axioms depthCount_le
#print axioms depthCount_or
#print axioms depthCount_false
#print axioms supportSize_envOne
#print axioms supportSize_mul
#print axioms supportClass_mono
#print axioms supportClass_mul
#print axioms mat2_comm_entry
#print axioms support_f0_commutator_ne
#print axioms inBiFiltration_mul
#print axioms biRees_contains
#print axioms biRees_mul
#print axioms biRees_eval
#print axioms depthCount_congr
#print axioms depthCount_true
#print axioms supportSize_envHat
#print axioms supportSize_envHat_full
#print axioms homogeneous_law_unique
#print axioms depth_zero_no_loss
#print axioms sgen_anticomm
#print axioms pneg_inv
#print axioms n_bottom
#print axioms b_top
#print axioms walk_ends
#print axioms no_explosion
#print axioms re_entry_not_void
#print axioms orders_distinct
#print axioms superposition_glut
#print axioms collapse_surj_not_inj
#print axioms onePV_mul_one
#print axioms envHat_flagS
#print axioms moat_embed
#print axioms decide_congr
#print axioms bridgePath_step
#print axioms bridge_bounded
#print axioms depthCount_single
#print axioms bridge_mono
#print axioms bridge_depth_le
#print axioms bridge_strict
#print axioms bridge_terminus
#print axioms bridge_stable
#print axioms bridge_realizes
#print axioms bridge_full
#print axioms bridge_phase_split
#print axioms bridge_collapse_sink
#print axioms bridge_collapse_local

/-! ## 8. The five standard quantum results as structural readings (§15)

Each classical separation becomes an internal structure. The principal
symbol theorem is the exact commutator [D, x] = 1 evaluated on the Weyl
model. The Robertson bound is the Lagrange identity in norm form,
saturated by the canonical pair. Entanglement is the Bell tuple in the
composite expectation space, unreachable by any product state.
Decoherence retention is the positive product that the walk step
multiplies by a factor of at least one. Exceptional-point monodromy is a
fixed-point-free involution whose orbits stay inside the spectrum. -/

#check @weyl
#check @weyl_eval
#check @pmul_comm_eval
#check @wt_trim_le
#check @wt_cons_le
#check @trim_replicate_zero
#check @padd_neg_replicate
#check @lagrange
#check @cnorm_coord
#check @cnorm_mul
#check @cnorm_conj
#check @cs2
#check @robertson_qubit
#check @bell_not_product
#check @tensor4_zz
#check @tensor4_xx
#check @prodN_app
#check @prod_pos
#check @prod_le_cons
#check @prod_lt_of_lt
#check @retained_not_destroyed
#check @h0_sq
#check @h0_cube
#check @hz_zero
#check @swapB_involutive
#check @swapB_fixed_iff_zero
#check @swapB_no_fixpoint
#check @root_pair
#check @spectrum_preserved
#check @monodromy_order_two
#check @orbit_closed
#check @emission
#check @emission_ground

/-- The Weyl polynomial [2, 0, 7] evaluates at 3 to 65. -/
example : ev [2, 0, 7] 3 = 65 := rfl

/-- Cauchy-Schwarz on the concrete pair (1, 2), (3, 4). -/
example : cnorm (cmul (cconj (1, 2)) (3, 4)) = cmul (cnorm (1, 2)) (cnorm (3, 4)) :=
  cs2 (1, 2) (3, 4)

/-- The record [2, 1, 2] accumulates to 4. -/
example : prodN [2, 1, 2] = 4 := rfl

/-- Double crossing at the branch 5 returns the branch. -/
example : swapB (swapB 5) = 5 := swapB_involutive 5

#print axioms FiveStandardReadings.weyl
#print axioms FiveStandardReadings.weyl_eval
#print axioms FiveStandardReadings.pmul_comm_eval
#print axioms FiveStandardReadings.wt_trim_le
#print axioms FiveStandardReadings.wt_cons_le
#print axioms FiveStandardReadings.trim_replicate_zero
#print axioms FiveStandardReadings.padd_neg_replicate
#print axioms FiveStandardReadings.lagrange
#print axioms FiveStandardReadings.cnorm_coord
#print axioms FiveStandardReadings.cnorm_mul
#print axioms FiveStandardReadings.cnorm_conj
#print axioms FiveStandardReadings.cs2
#print axioms FiveStandardReadings.robertson_qubit
#print axioms FiveStandardReadings.bell_not_product
#print axioms FiveStandardReadings.tensor4_zz
#print axioms FiveStandardReadings.tensor4_xx
#print axioms FiveStandardReadings.prodN_app
#print axioms FiveStandardReadings.prod_pos
#print axioms FiveStandardReadings.prod_le_cons
#print axioms FiveStandardReadings.prod_lt_of_lt
#print axioms FiveStandardReadings.retained_not_destroyed
#print axioms FiveStandardReadings.h0_sq
#print axioms FiveStandardReadings.h0_cube
#print axioms FiveStandardReadings.hz_zero
#print axioms FiveStandardReadings.swapB_involutive
#print axioms FiveStandardReadings.swapB_fixed_iff_zero
#print axioms FiveStandardReadings.swapB_no_fixpoint
#print axioms FiveStandardReadings.root_pair
#print axioms FiveStandardReadings.spectrum_preserved
#print axioms FiveStandardReadings.monodromy_order_two
#print axioms FiveStandardReadings.orbit_closed
#print axioms FiveStandardReadings.emission
#print axioms FiveStandardReadings.emission_ground

end TensorFiltrationDepthCheck
