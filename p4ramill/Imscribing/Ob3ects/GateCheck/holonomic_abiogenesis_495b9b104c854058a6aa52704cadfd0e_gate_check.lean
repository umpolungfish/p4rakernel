-- IGProtocol scaffold: ⊢ → ⊙ → ∈ → ⊤ → ≻ → ⋈ → ⋈ → ⊤ → ⊡ → ⊡ → ⊤ → ⊞ → ⋈ → ⊙ → ⊥ → ≺ → ⊥ → ∋ → ⋈ → ⊣
-- Class: holonomic_abiogenesis
-- Fingerprint: sig=(10,2,6,2)
--   self_ref=False | frobenius_order=1
--   dialetheia_complete=True | period=20
-- Expected tier: O₂dag
-- ∈/∋ pairs: [(2, 17)]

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
--   [4] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [5] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [6] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [7] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [8] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [9] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [10] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [11] ⊞    stoi   := 𐑳               𐑳 → 𐑳  | engage paradox — B-state, both arms
--   [12] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [13] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [14] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [15] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [16] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [17] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [18] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [19] ⊣     top    := 𐑡               𐑡 → 𐑡  | terminal object — connectivity boundary

-- ── Stage Imscriptions (per-node cumulative) ────────────────
private def holonomic_abiogenesis_initial : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_s0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_s1 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_s2 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_s3 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_s4 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_s5 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_s6 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_s7 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_s8 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := ah }
private def holonomic_abiogenesis_s9 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := ah }
private def holonomic_abiogenesis_s10 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := ah }
private def holonomic_abiogenesis_s11 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := up, prot := ah }
private def holonomic_abiogenesis_s12 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := up, prot := ah }
private def holonomic_abiogenesis_s13 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := up, prot := ah }
private def holonomic_abiogenesis_s14 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }
private def holonomic_abiogenesis_s15 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }
private def holonomic_abiogenesis_s16 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }
private def holonomic_abiogenesis_s17 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def holonomic_abiogenesis_s18 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def holonomic_abiogenesis_s19 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }

-- ── Label Imscriptions (per-node delta) ─────────────────────
private def holonomic_abiogenesis_l0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_l1 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_l2 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_l3 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_l4 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_l5 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_l6 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_l7 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_l8 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def holonomic_abiogenesis_l9 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def holonomic_abiogenesis_l10 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_l11 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := up, prot := awe }
private def holonomic_abiogenesis_l12 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_l13 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_l14 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def holonomic_abiogenesis_l15 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_l16 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def holonomic_abiogenesis_l17 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_l18 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def holonomic_abiogenesis_l19 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }

-- ── Main IGProtocol term ────────────────────────────────────
noncomputable def holonomic_abiogenesis_protocol : IGProtocol holonomic_abiogenesis_initial holonomic_abiogenesis_s19 :=
  .withGram Grammar.measure <|
  (.seq (.arrow holonomic_abiogenesis_l0 holonomic_abiogenesis_initial holonomic_abiogenesis_s0) (.seq (.arrow holonomic_abiogenesis_l1 holonomic_abiogenesis_s0 holonomic_abiogenesis_s1) (.seq (.arrow holonomic_abiogenesis_l2 holonomic_abiogenesis_s1 holonomic_abiogenesis_s2) (.seq (.prod (.seq (.arrow holonomic_abiogenesis_l3 holonomic_abiogenesis_s2 holonomic_abiogenesis_s3) (.seq (.arrow holonomic_abiogenesis_l4 holonomic_abiogenesis_s3 holonomic_abiogenesis_s4) (.seq (.arrow holonomic_abiogenesis_l5 holonomic_abiogenesis_s4 holonomic_abiogenesis_s5) (.seq (.arrow holonomic_abiogenesis_l6 holonomic_abiogenesis_s5 holonomic_abiogenesis_s6) (.seq (.arrow holonomic_abiogenesis_l7 holonomic_abiogenesis_s6 holonomic_abiogenesis_s7) (.seq (.arrow holonomic_abiogenesis_l8 holonomic_abiogenesis_s7 holonomic_abiogenesis_s8) (.seq (.arrow holonomic_abiogenesis_l9 holonomic_abiogenesis_s8 holonomic_abiogenesis_s9) (.seq (.arrow holonomic_abiogenesis_l10 holonomic_abiogenesis_s9 holonomic_abiogenesis_s10) (.seq (.arrow holonomic_abiogenesis_l11 holonomic_abiogenesis_s10 holonomic_abiogenesis_s11) (.seq (.arrow holonomic_abiogenesis_l12 holonomic_abiogenesis_s11 holonomic_abiogenesis_s12) (.arrow holonomic_abiogenesis_l13 holonomic_abiogenesis_s12 holonomic_abiogenesis_s13))))))))))) (.seq (.arrow holonomic_abiogenesis_l14 holonomic_abiogenesis_s2 holonomic_abiogenesis_s14) (.seq (.arrow holonomic_abiogenesis_l15 holonomic_abiogenesis_s14 holonomic_abiogenesis_s15) (.arrow holonomic_abiogenesis_l16 holonomic_abiogenesis_s15 holonomic_abiogenesis_s16)))) (.seq (.arrow holonomic_abiogenesis_l17 (tensorProduct holonomic_abiogenesis_s13 holonomic_abiogenesis_s16) holonomic_abiogenesis_s17) (.seq (.arrow holonomic_abiogenesis_l18 holonomic_abiogenesis_s17 holonomic_abiogenesis_s18) (.arrow holonomic_abiogenesis_l19 holonomic_abiogenesis_s18 holonomic_abiogenesis_s19)))))))

-- ── Evaluation arm sub-defs ───────────────────────────────────

-- truth arm
noncomputable def holonomic_abiogenesis_true_arm : IGProtocol holonomic_abiogenesis_initial holonomic_abiogenesis_s19 :=
  (holonomic_abiogenesis_protocol).restrictToEVALT

-- false arm
noncomputable def holonomic_abiogenesis_false_arm : IGProtocol holonomic_abiogenesis_initial holonomic_abiogenesis_s19 :=
  (holonomic_abiogenesis_protocol).restrictToEVALF

-- ── Verification theorems ─────────────────────────────────────

-- Tier: apply the Grammar to the object (self-application). assess_tier verdict on the imscribed tuple: .O₂dag.
def holonomic_abiogenesis_tier_ground : OuroboricityTier := TierFunctor.obj holonomic_abiogenesis_initial
def holonomic_abiogenesis_tier : OuroboricityTier := TierFunctor.obj holonomic_abiogenesis_s19
#eval holonomic_abiogenesis_tier_ground  -- tier of the ground (pre-transformation)
#eval holonomic_abiogenesis_tier  -- the Grammar's tuple-tier verdict

-- Frobenius (split → fuse): μ∘δ = id on the ground imscription
theorem holonomic_abiogenesis_frobenius :
    igFrobeniusAlg.mul holonomic_abiogenesis_initial holonomic_abiogenesis_initial = holonomic_abiogenesis_initial :=
  igFrobAlg_self_fusion holonomic_abiogenesis_initial

theorem holonomic_abiogenesis_protocol_depth :
    holonomic_abiogenesis_protocol.depth = 17 := by rfl

end Imscribing