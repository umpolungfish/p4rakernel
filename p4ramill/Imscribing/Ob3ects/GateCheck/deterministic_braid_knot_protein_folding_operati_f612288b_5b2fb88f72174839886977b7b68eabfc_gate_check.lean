-- IGProtocol scaffold: ⊢ → ⊙ → ∈ → ⊤ → ⋈ → ⊤ → ⊥ → ⋈ → ⊥ → ∋ → ∈ → ⊤ → ⊥ → ⊞ → ∋ → ∈ → ⊤ → ⊥ → ∋ → ⊡ → ⊣
-- Class: deterministic_braid_knot_protein_folding_operation_sequence
-- Fingerprint: sig=(5,6,9,1)
--   self_ref=False | frobenius_order=3
--   dialetheia_complete=True | period=21
-- Expected tier: O₂dag
-- ∈/∋ pairs: [(2, 9), (10, 14), (15, 18)]

import Imscribing.IGMorphism
import Imscribing.IGFunctor

namespace Imscribing
open Primitives Frobenius IGProtocol
open Dimensionality Topology Relational Polarity Grammar
     Fidelity KineticChar Granularity Criticality Protection Stoichiometry Chirality

-- ── Token → IG field mapping ──────────────────────────────────────────────
--   [0] ⊢     dim    := 𐑼               𐑼 → 𐑼  | initial object — ground of distinction
--   [1] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [2] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [3] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [4] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [5] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [6] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [7] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [8] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [9] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [10] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [11] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [12] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [13] ⊞    stoi   := 𐑳               𐑳 → 𐑳  | engage paradox — B-state, both arms
--   [14] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [15] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [16] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [17] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [18] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [19] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [20] ⊣     top    := 𐑡               𐑡 → 𐑡  | terminal object — connectivity boundary

-- ── Stage Imscriptions (per-node cumulative) ────────────────
private def deterministic_braid_knot_protein_f61228_initial : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_s0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_s1 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_s2 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_s3 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_s4 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_s5 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_s6 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_s7 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_s8 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_s9 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_s10 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_s11 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_s12 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_s13 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := awe }
private def deterministic_braid_knot_protein_f61228_s14 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_s15 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_s16 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_s17 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_s18 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_s19 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def deterministic_braid_knot_protein_f61228_s20 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }

-- ── Label Imscriptions (per-node delta) ─────────────────────
private def deterministic_braid_knot_protein_f61228_l0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_l1 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_l2 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_l3 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_l4 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_l5 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_l6 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_l7 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_l8 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_l9 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_l10 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_l11 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_l12 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_l13 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := up, prot := awe }
private def deterministic_braid_knot_protein_f61228_l14 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_l15 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_l16 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_l17 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_l18 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def deterministic_braid_knot_protein_f61228_l19 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def deterministic_braid_knot_protein_f61228_l20 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }

-- ── Main IGProtocol term ────────────────────────────────────
noncomputable def deterministic_braid_knot_protein_f61228_protocol : IGProtocol deterministic_braid_knot_protein_f61228_initial deterministic_braid_knot_protein_f61228_s20 :=
  .withGram Grammar.measure <|
  (.seq (.arrow deterministic_braid_knot_protein_f61228_l0 deterministic_braid_knot_protein_f61228_initial deterministic_braid_knot_protein_f61228_s0) (.seq (.arrow deterministic_braid_knot_protein_f61228_l1 deterministic_braid_knot_protein_f61228_s0 deterministic_braid_knot_protein_f61228_s1) (.seq (.arrow deterministic_braid_knot_protein_f61228_l2 deterministic_braid_knot_protein_f61228_s1 deterministic_braid_knot_protein_f61228_s2) (.seq (.prod (.seq (.arrow deterministic_braid_knot_protein_f61228_l3 deterministic_braid_knot_protein_f61228_s2 deterministic_braid_knot_protein_f61228_s3) (.seq (.arrow deterministic_braid_knot_protein_f61228_l4 deterministic_braid_knot_protein_f61228_s3 deterministic_braid_knot_protein_f61228_s4) (.arrow deterministic_braid_knot_protein_f61228_l5 deterministic_braid_knot_protein_f61228_s4 deterministic_braid_knot_protein_f61228_s5))) (.seq (.arrow deterministic_braid_knot_protein_f61228_l6 deterministic_braid_knot_protein_f61228_s2 deterministic_braid_knot_protein_f61228_s6) (.seq (.arrow deterministic_braid_knot_protein_f61228_l7 deterministic_braid_knot_protein_f61228_s6 deterministic_braid_knot_protein_f61228_s7) (.arrow deterministic_braid_knot_protein_f61228_l8 deterministic_braid_knot_protein_f61228_s7 deterministic_braid_knot_protein_f61228_s8)))) (.seq (.arrow deterministic_braid_knot_protein_f61228_l9 (tensorProduct deterministic_braid_knot_protein_f61228_s5 deterministic_braid_knot_protein_f61228_s8) deterministic_braid_knot_protein_f61228_s9) (.seq (.arrow deterministic_braid_knot_protein_f61228_l10 deterministic_braid_knot_protein_f61228_s9 deterministic_braid_knot_protein_f61228_s10) (.seq (.prod (.arrow deterministic_braid_knot_protein_f61228_l11 deterministic_braid_knot_protein_f61228_s10 deterministic_braid_knot_protein_f61228_s11) (.seq (.arrow deterministic_braid_knot_protein_f61228_l12 deterministic_braid_knot_protein_f61228_s10 deterministic_braid_knot_protein_f61228_s12) (.arrow deterministic_braid_knot_protein_f61228_l13 deterministic_braid_knot_protein_f61228_s12 deterministic_braid_knot_protein_f61228_s13))) (.seq (.arrow deterministic_braid_knot_protein_f61228_l14 (tensorProduct deterministic_braid_knot_protein_f61228_s11 deterministic_braid_knot_protein_f61228_s13) deterministic_braid_knot_protein_f61228_s14) (.seq (.arrow deterministic_braid_knot_protein_f61228_l15 deterministic_braid_knot_protein_f61228_s14 deterministic_braid_knot_protein_f61228_s15) (.seq (.prod (.arrow deterministic_braid_knot_protein_f61228_l16 deterministic_braid_knot_protein_f61228_s15 deterministic_braid_knot_protein_f61228_s16) (.arrow deterministic_braid_knot_protein_f61228_l17 deterministic_braid_knot_protein_f61228_s15 deterministic_braid_knot_protein_f61228_s17)) (.seq (.arrow deterministic_braid_knot_protein_f61228_l18 (tensorProduct deterministic_braid_knot_protein_f61228_s16 deterministic_braid_knot_protein_f61228_s17) deterministic_braid_knot_protein_f61228_s18) (.seq (.arrow deterministic_braid_knot_protein_f61228_l19 deterministic_braid_knot_protein_f61228_s18 deterministic_braid_knot_protein_f61228_s19) (.arrow deterministic_braid_knot_protein_f61228_l20 deterministic_braid_knot_protein_f61228_s19 deterministic_braid_knot_protein_f61228_s20)))))))))))))

-- ── Evaluation arm sub-defs ───────────────────────────────────

-- truth arm
noncomputable def deterministic_braid_knot_protein_f61228_true_arm : IGProtocol deterministic_braid_knot_protein_f61228_initial deterministic_braid_knot_protein_f61228_s20 :=
  (deterministic_braid_knot_protein_f61228_protocol).restrictToEVALT

-- false arm
noncomputable def deterministic_braid_knot_protein_f61228_false_arm : IGProtocol deterministic_braid_knot_protein_f61228_initial deterministic_braid_knot_protein_f61228_s20 :=
  (deterministic_braid_knot_protein_f61228_protocol).restrictToEVALF

-- ── Verification theorems ─────────────────────────────────────

-- Tier: apply the Grammar to the object (self-application). assess_tier verdict on the imscribed tuple: .O₂dag.
def deterministic_braid_knot_protein_f61228_tier_ground : OuroboricityTier := TierFunctor.obj deterministic_braid_knot_protein_f61228_initial
def deterministic_braid_knot_protein_f61228_tier : OuroboricityTier := TierFunctor.obj deterministic_braid_knot_protein_f61228_s20
#eval deterministic_braid_knot_protein_f61228_tier_ground  -- tier of the ground (pre-transformation)
#eval deterministic_braid_knot_protein_f61228_tier  -- the Grammar's tuple-tier verdict

theorem deterministic_braid_knot_protein_f61228_protocol_depth :
    deterministic_braid_knot_protein_f61228_protocol.depth = 16 := by rfl

end Imscribing