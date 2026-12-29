-- IGProtocol scaffold: ⊢ → ⊙ → ≻ → ⋈ → ∈ → ⊤ → ⋈ → ⋈ → ⊥ → ⋈ → ∋ → ⊞ → ⋈ → ∈ → ⊤ → ⊥ → ∋ → ⊡ → ⋈ → ⊙ → ⊣
-- Class: holonomic_protein_folding
-- Fingerprint: sig=(11,4,5,1)
--   self_ref=False | frobenius_order=3
--   dialetheia_complete=True | period=21
-- Expected tier: O₂dag
-- ∈/∋ pairs: [(4, 10), (13, 16)]

import Imscribing.IGMorphism
import Imscribing.IGFunctor

namespace Imscribing
open Primitives Frobenius IGProtocol
open Dimensionality Topology Relational Polarity Grammar
     Fidelity KineticChar Granularity Criticality Protection Stoichiometry Chirality

-- ── Token → IG field mapping ──────────────────────────────────────────────
--   [0] ⊢     dim    := 𐑼               𐑼 → 𐑼  | initial object — ground of distinction
--   [1] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [2] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [3] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [4] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [5] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [6] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [7] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [8] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [9] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [10] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [11] ⊞    stoi   := 𐑳               𐑳 → 𐑳  | engage paradox — B-state, both arms
--   [12] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [13] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [14] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [15] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [16] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [17] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [18] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [19] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [20] ⊣     top    := 𐑡               𐑡 → 𐑡  | terminal object — connectivity boundary

-- ── Stage Imscriptions (per-node cumulative) ────────────────
private def holonomic_protein_folding_initial : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_s0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_s1 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_s2 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_s3 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_s4 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_s5 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_s6 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_s7 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_s8 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def holonomic_protein_folding_s9 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def holonomic_protein_folding_s10 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def holonomic_protein_folding_s11 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := awe }
private def holonomic_protein_folding_s12 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := awe }
private def holonomic_protein_folding_s13 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := awe }
private def holonomic_protein_folding_s14 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := awe }
private def holonomic_protein_folding_s15 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := awe }
private def holonomic_protein_folding_s16 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def holonomic_protein_folding_s17 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def holonomic_protein_folding_s18 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def holonomic_protein_folding_s19 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def holonomic_protein_folding_s20 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }

-- ── Label Imscriptions (per-node delta) ─────────────────────
private def holonomic_protein_folding_l0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l1 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l2 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l3 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l4 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l5 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l6 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l7 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l8 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def holonomic_protein_folding_l9 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l10 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l11 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := up, prot := awe }
private def holonomic_protein_folding_l12 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l13 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l14 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l15 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def holonomic_protein_folding_l16 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l17 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def holonomic_protein_folding_l18 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l19 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l20 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }

-- ── Main IGProtocol term ────────────────────────────────────
noncomputable def holonomic_protein_folding_protocol : IGProtocol holonomic_protein_folding_initial holonomic_protein_folding_s20 :=
  .withGram Grammar.measure <|
  (.seq (.arrow holonomic_protein_folding_l0 holonomic_protein_folding_initial holonomic_protein_folding_s0) (.seq (.arrow holonomic_protein_folding_l1 holonomic_protein_folding_s0 holonomic_protein_folding_s1) (.seq (.arrow holonomic_protein_folding_l2 holonomic_protein_folding_s1 holonomic_protein_folding_s2) (.seq (.arrow holonomic_protein_folding_l3 holonomic_protein_folding_s2 holonomic_protein_folding_s3) (.seq (.arrow holonomic_protein_folding_l4 holonomic_protein_folding_s3 holonomic_protein_folding_s4) (.seq (.prod (.seq (.arrow holonomic_protein_folding_l5 holonomic_protein_folding_s4 holonomic_protein_folding_s5) (.seq (.arrow holonomic_protein_folding_l6 holonomic_protein_folding_s5 holonomic_protein_folding_s6) (.arrow holonomic_protein_folding_l7 holonomic_protein_folding_s6 holonomic_protein_folding_s7))) (.seq (.arrow holonomic_protein_folding_l8 holonomic_protein_folding_s4 holonomic_protein_folding_s8) (.arrow holonomic_protein_folding_l9 holonomic_protein_folding_s8 holonomic_protein_folding_s9))) (.seq (.arrow holonomic_protein_folding_l10 (tensorProduct holonomic_protein_folding_s7 holonomic_protein_folding_s9) holonomic_protein_folding_s10) (.seq (.arrow holonomic_protein_folding_l11 holonomic_protein_folding_s10 holonomic_protein_folding_s11) (.seq (.arrow holonomic_protein_folding_l12 holonomic_protein_folding_s11 holonomic_protein_folding_s12) (.seq (.arrow holonomic_protein_folding_l13 holonomic_protein_folding_s12 holonomic_protein_folding_s13) (.seq (.prod (.arrow holonomic_protein_folding_l14 holonomic_protein_folding_s13 holonomic_protein_folding_s14) (.arrow holonomic_protein_folding_l15 holonomic_protein_folding_s13 holonomic_protein_folding_s15)) (.seq (.arrow holonomic_protein_folding_l16 (tensorProduct holonomic_protein_folding_s14 holonomic_protein_folding_s15) holonomic_protein_folding_s16) (.seq (.arrow holonomic_protein_folding_l17 holonomic_protein_folding_s16 holonomic_protein_folding_s17) (.seq (.arrow holonomic_protein_folding_l18 holonomic_protein_folding_s17 holonomic_protein_folding_s18) (.seq (.arrow holonomic_protein_folding_l19 holonomic_protein_folding_s18 holonomic_protein_folding_s19) (.arrow holonomic_protein_folding_l20 holonomic_protein_folding_s19 holonomic_protein_folding_s20))))))))))))))))

-- ── Evaluation arm sub-defs ───────────────────────────────────

-- truth arm
noncomputable def holonomic_protein_folding_true_arm : IGProtocol holonomic_protein_folding_initial holonomic_protein_folding_s20 :=
  (holonomic_protein_folding_protocol).restrictToEVALT

-- false arm
noncomputable def holonomic_protein_folding_false_arm : IGProtocol holonomic_protein_folding_initial holonomic_protein_folding_s20 :=
  (holonomic_protein_folding_protocol).restrictToEVALF

-- ── Verification theorems ─────────────────────────────────────

-- Tier: apply the Grammar to the object (self-application). assess_tier verdict on the imscribed tuple: .O₂dag.
def holonomic_protein_folding_tier_ground : OuroboricityTier := TierFunctor.obj holonomic_protein_folding_initial
def holonomic_protein_folding_tier : OuroboricityTier := TierFunctor.obj holonomic_protein_folding_s20
#eval holonomic_protein_folding_tier_ground  -- tier of the ground (pre-transformation)
#eval holonomic_protein_folding_tier  -- the Grammar's tuple-tier verdict

theorem holonomic_protein_folding_protocol_depth :
    holonomic_protein_folding_protocol.depth = 18 := by rfl

end Imscribing