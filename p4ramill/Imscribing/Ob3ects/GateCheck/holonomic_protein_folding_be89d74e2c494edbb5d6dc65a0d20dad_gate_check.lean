-- IGProtocol scaffold: ⊢ → ⋈ → ≻ → ∈ → ⊤ → ⋈ → ≻ → ⊤ → ∈ → ⊤ → ⊞ → ⊥ → ⋈ → ∋ → ⊤ → ⊡ → ⊤ → ⊥ → ⋈ → ≺ → ⊥ → ∋ → ⊙ → ⋈ → ⊣ → ⊡
-- Class: holonomic_protein_folding
-- Fingerprint: sig=(11,4,9,2)
--   self_ref=False | frobenius_order=1
--   dialetheia_complete=True | period=26
-- Expected tier: O₂dag
-- ∈/∋ pairs: [(8, 13), (3, 21)]

import Imscribing.IGMorphism
import Imscribing.IGFunctor

namespace Imscribing
open Primitives Frobenius IGProtocol
open Dimensionality Topology Relational Polarity Grammar
     Fidelity KineticChar Granularity Criticality Protection Stoichiometry Chirality

-- ── Token → IG field mapping ──────────────────────────────────────────────
--   [0] ⊢     dim    := 𐑼               𐑼 → 𐑼  | initial object — ground of distinction
--   [1] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [2] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [3] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [4] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [5] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [6] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [7] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [8] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [9] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [10] ⊞    stoi   := 𐑳               𐑳 → 𐑳  | engage paradox — B-state, both arms
--   [11] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [12] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [13] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [14] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [15] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [16] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [17] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [18] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [19] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [20] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [21] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [22] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [23] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [24] ⊣     top    := 𐑡               𐑡 → 𐑡  | terminal object — connectivity boundary
--   [25] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number

-- ── Stage Imscriptions (per-node cumulative) ────────────────
private def holonomic_protein_folding_initial : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_s0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_s1 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_s2 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_s3 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_s4 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_s5 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_s6 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_s7 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_s8 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_s9 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_s10 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := fee, stoi := up, prot := awe }
private def holonomic_protein_folding_s11 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := up, prot := awe }
private def holonomic_protein_folding_s12 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := up, prot := awe }
private def holonomic_protein_folding_s13 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := hung, prot := awe }
private def holonomic_protein_folding_s14 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := hung, prot := awe }
private def holonomic_protein_folding_s15 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := hung, prot := ah }
private def holonomic_protein_folding_s16 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := hung, prot := ah }
private def holonomic_protein_folding_s17 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := hung, prot := ah }
private def holonomic_protein_folding_s18 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := hung, prot := ah }
private def holonomic_protein_folding_s19 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := hung, prot := ah }
private def holonomic_protein_folding_s20 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := hung, prot := ah }
private def holonomic_protein_folding_s21 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := hung, prot := ah }
private def holonomic_protein_folding_s22 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def holonomic_protein_folding_s23 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def holonomic_protein_folding_s24 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def holonomic_protein_folding_s25 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }

-- ── Label Imscriptions (per-node delta) ─────────────────────
private def holonomic_protein_folding_l0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l1 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l2 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l3 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l4 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l5 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l6 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l7 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l8 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l9 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l10 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := up, prot := awe }
private def holonomic_protein_folding_l11 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def holonomic_protein_folding_l12 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l13 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l14 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l15 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def holonomic_protein_folding_l16 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l17 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def holonomic_protein_folding_l18 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l19 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l20 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def holonomic_protein_folding_l21 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l22 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l23 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l24 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_protein_folding_l25 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }

-- ── Main IGProtocol term ────────────────────────────────────
noncomputable def holonomic_protein_folding_protocol : IGProtocol holonomic_protein_folding_initial holonomic_protein_folding_s25 :=
  .withGram Grammar.measure <|
  (.seq (.arrow holonomic_protein_folding_l0 holonomic_protein_folding_initial holonomic_protein_folding_s0) (.seq (.arrow holonomic_protein_folding_l1 holonomic_protein_folding_s0 holonomic_protein_folding_s1) (.seq (.arrow holonomic_protein_folding_l2 holonomic_protein_folding_s1 holonomic_protein_folding_s2) (.seq (.arrow holonomic_protein_folding_l3 holonomic_protein_folding_s2 holonomic_protein_folding_s3) (.seq (.prod (.seq (.arrow holonomic_protein_folding_l4 holonomic_protein_folding_s3 holonomic_protein_folding_s4) (.seq (.arrow holonomic_protein_folding_l5 holonomic_protein_folding_s4 holonomic_protein_folding_s5) (.seq (.arrow holonomic_protein_folding_l6 holonomic_protein_folding_s5 holonomic_protein_folding_s6) (.seq (.arrow holonomic_protein_folding_l7 holonomic_protein_folding_s6 holonomic_protein_folding_s7) (.seq (.arrow holonomic_protein_folding_l8 holonomic_protein_folding_s7 holonomic_protein_folding_s8) (.seq (.prod (.seq (.arrow holonomic_protein_folding_l9 holonomic_protein_folding_s8 holonomic_protein_folding_s9) (.arrow holonomic_protein_folding_l10 holonomic_protein_folding_s9 holonomic_protein_folding_s10)) (.seq (.arrow holonomic_protein_folding_l11 holonomic_protein_folding_s8 holonomic_protein_folding_s11) (.arrow holonomic_protein_folding_l12 holonomic_protein_folding_s11 holonomic_protein_folding_s12))) (.seq (.arrow holonomic_protein_folding_l13 (tensorProduct holonomic_protein_folding_s10 holonomic_protein_folding_s12) holonomic_protein_folding_s13) (.seq (.arrow holonomic_protein_folding_l14 holonomic_protein_folding_s13 holonomic_protein_folding_s14) (.seq (.arrow holonomic_protein_folding_l15 holonomic_protein_folding_s14 holonomic_protein_folding_s15) (.arrow holonomic_protein_folding_l16 holonomic_protein_folding_s15 holonomic_protein_folding_s16)))))))))) (.seq (.arrow holonomic_protein_folding_l17 holonomic_protein_folding_s3 holonomic_protein_folding_s17) (.seq (.arrow holonomic_protein_folding_l18 holonomic_protein_folding_s17 holonomic_protein_folding_s18) (.seq (.arrow holonomic_protein_folding_l19 holonomic_protein_folding_s18 holonomic_protein_folding_s19) (.arrow holonomic_protein_folding_l20 holonomic_protein_folding_s19 holonomic_protein_folding_s20))))) (.seq (.arrow holonomic_protein_folding_l21 (tensorProduct holonomic_protein_folding_s16 holonomic_protein_folding_s20) holonomic_protein_folding_s21) (.seq (.arrow holonomic_protein_folding_l22 holonomic_protein_folding_s21 holonomic_protein_folding_s22) (.seq (.arrow holonomic_protein_folding_l23 holonomic_protein_folding_s22 holonomic_protein_folding_s23) (.seq (.arrow holonomic_protein_folding_l24 holonomic_protein_folding_s23 holonomic_protein_folding_s24) (.arrow holonomic_protein_folding_l25 holonomic_protein_folding_s24 holonomic_protein_folding_s25))))))))))

-- ── Evaluation arm sub-defs ───────────────────────────────────

-- truth arm
noncomputable def holonomic_protein_folding_true_arm : IGProtocol holonomic_protein_folding_initial holonomic_protein_folding_s25 :=
  (holonomic_protein_folding_protocol).restrictToEVALT

-- false arm
noncomputable def holonomic_protein_folding_false_arm : IGProtocol holonomic_protein_folding_initial holonomic_protein_folding_s25 :=
  (holonomic_protein_folding_protocol).restrictToEVALF

-- ── Verification theorems ─────────────────────────────────────

-- Tier: apply the Grammar to the object (self-application). assess_tier verdict on the imscribed tuple: .O₂dag.
def holonomic_protein_folding_tier_ground : OuroboricityTier := TierFunctor.obj holonomic_protein_folding_initial
def holonomic_protein_folding_tier : OuroboricityTier := TierFunctor.obj holonomic_protein_folding_s25
#eval holonomic_protein_folding_tier_ground  -- tier of the ground (pre-transformation)
#eval holonomic_protein_folding_tier  -- the Grammar's tuple-tier verdict

-- Frobenius (split → fuse): μ∘δ = id on the ground imscription
theorem holonomic_protein_folding_frobenius :
    igFrobeniusAlg.mul holonomic_protein_folding_initial holonomic_protein_folding_initial = holonomic_protein_folding_initial :=
  igFrobAlg_self_fusion holonomic_protein_folding_initial

theorem holonomic_protein_folding_protocol_depth :
    holonomic_protein_folding_protocol.depth = 20 := by rfl

end Imscribing