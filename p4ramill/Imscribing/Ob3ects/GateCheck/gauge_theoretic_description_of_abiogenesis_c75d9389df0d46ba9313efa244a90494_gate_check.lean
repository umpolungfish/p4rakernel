-- IGProtocol scaffold: ⊢ → ⋈ → ≻ → ∈ → ⊤ → ⋈ → ⊥ → ≺ → ∋ → ⊞ → ⋈ → ∈ → ⊤ → ≻ → ⊥ → ≺ → ∋ → ⊙ → ⋈ → ∈ → ⊤ → ⊥ → ⊞ → ∋ → ⊡ → ⋈ → ∈ → ⊤ → ⋈ → ⊥ → ≺ → ∋ → ⊞ → ⋈ → ⊙ → ⊣
-- Class: gauge_theoretic_description_of_abiogenesis
-- Fingerprint: sig=(16,8,11,1)
--   self_ref=False | frobenius_order=3
--   dialetheia_complete=True | period=36
-- Expected tier: O₂dag
-- ∈/∋ pairs: [(3, 8), (11, 16), (19, 23), (26, 31)]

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
--   [6] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [7] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [8] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [9] ⊞    stoi   := 𐑳               𐑳 → 𐑳  | engage paradox — B-state, both arms
--   [10] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [11] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [12] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [13] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [14] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [15] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [16] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [17] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [18] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [19] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [20] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [21] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [22] ⊞    stoi   := 𐑳               𐑳 → 𐑳  | engage paradox — B-state, both arms
--   [23] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [24] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [25] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [26] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [27] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [28] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [29] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [30] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [31] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [32] ⊞    stoi   := 𐑳               𐑳 → 𐑳  | engage paradox — B-state, both arms
--   [33] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [34] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [35] ⊣     top    := 𐑡               𐑡 → 𐑡  | terminal object — connectivity boundary

-- ── Stage Imscriptions (per-node cumulative) ────────────────
private def gauge_theoretic_description_of_0d06ba_initial : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s1 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s2 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s3 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s4 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s5 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s6 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s7 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s8 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s9 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := up, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s10 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := up, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s11 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := up, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s12 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := up, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s13 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := up, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s14 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := up, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s15 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := up, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s16 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s17 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s18 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s19 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s20 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s21 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s22 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s23 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_s24 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def gauge_theoretic_description_of_0d06ba_s25 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def gauge_theoretic_description_of_0d06ba_s26 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def gauge_theoretic_description_of_0d06ba_s27 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def gauge_theoretic_description_of_0d06ba_s28 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def gauge_theoretic_description_of_0d06ba_s29 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def gauge_theoretic_description_of_0d06ba_s30 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def gauge_theoretic_description_of_0d06ba_s31 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def gauge_theoretic_description_of_0d06ba_s32 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }
private def gauge_theoretic_description_of_0d06ba_s33 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }
private def gauge_theoretic_description_of_0d06ba_s34 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }
private def gauge_theoretic_description_of_0d06ba_s35 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }

-- ── Label Imscriptions (per-node delta) ─────────────────────
private def gauge_theoretic_description_of_0d06ba_l0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l1 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l2 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l3 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l4 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l5 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l6 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l7 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l8 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l9 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := up, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l10 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l11 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l12 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l13 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l14 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l15 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l16 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l17 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l18 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l19 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l20 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l21 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l22 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := up, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l23 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l24 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def gauge_theoretic_description_of_0d06ba_l25 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l26 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l27 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l28 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l29 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l30 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l31 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l32 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := up, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l33 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l34 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def gauge_theoretic_description_of_0d06ba_l35 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }

-- ── Main IGProtocol term ────────────────────────────────────
noncomputable def gauge_theoretic_description_of_0d06ba_protocol : IGProtocol gauge_theoretic_description_of_0d06ba_initial gauge_theoretic_description_of_0d06ba_s35 :=
  .withGram Grammar.measure <|
  (.seq (.arrow gauge_theoretic_description_of_0d06ba_l0 gauge_theoretic_description_of_0d06ba_initial gauge_theoretic_description_of_0d06ba_s0) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l1 gauge_theoretic_description_of_0d06ba_s0 gauge_theoretic_description_of_0d06ba_s1) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l2 gauge_theoretic_description_of_0d06ba_s1 gauge_theoretic_description_of_0d06ba_s2) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l3 gauge_theoretic_description_of_0d06ba_s2 gauge_theoretic_description_of_0d06ba_s3) (.seq (.prod (.seq (.arrow gauge_theoretic_description_of_0d06ba_l4 gauge_theoretic_description_of_0d06ba_s3 gauge_theoretic_description_of_0d06ba_s4) (.arrow gauge_theoretic_description_of_0d06ba_l5 gauge_theoretic_description_of_0d06ba_s4 gauge_theoretic_description_of_0d06ba_s5)) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l6 gauge_theoretic_description_of_0d06ba_s3 gauge_theoretic_description_of_0d06ba_s6) (.arrow gauge_theoretic_description_of_0d06ba_l7 gauge_theoretic_description_of_0d06ba_s6 gauge_theoretic_description_of_0d06ba_s7))) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l8 (tensorProduct gauge_theoretic_description_of_0d06ba_s5 gauge_theoretic_description_of_0d06ba_s7) gauge_theoretic_description_of_0d06ba_s8) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l9 gauge_theoretic_description_of_0d06ba_s8 gauge_theoretic_description_of_0d06ba_s9) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l10 gauge_theoretic_description_of_0d06ba_s9 gauge_theoretic_description_of_0d06ba_s10) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l11 gauge_theoretic_description_of_0d06ba_s10 gauge_theoretic_description_of_0d06ba_s11) (.seq (.prod (.seq (.arrow gauge_theoretic_description_of_0d06ba_l12 gauge_theoretic_description_of_0d06ba_s11 gauge_theoretic_description_of_0d06ba_s12) (.arrow gauge_theoretic_description_of_0d06ba_l13 gauge_theoretic_description_of_0d06ba_s12 gauge_theoretic_description_of_0d06ba_s13)) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l14 gauge_theoretic_description_of_0d06ba_s11 gauge_theoretic_description_of_0d06ba_s14) (.arrow gauge_theoretic_description_of_0d06ba_l15 gauge_theoretic_description_of_0d06ba_s14 gauge_theoretic_description_of_0d06ba_s15))) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l16 (tensorProduct gauge_theoretic_description_of_0d06ba_s13 gauge_theoretic_description_of_0d06ba_s15) gauge_theoretic_description_of_0d06ba_s16) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l17 gauge_theoretic_description_of_0d06ba_s16 gauge_theoretic_description_of_0d06ba_s17) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l18 gauge_theoretic_description_of_0d06ba_s17 gauge_theoretic_description_of_0d06ba_s18) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l19 gauge_theoretic_description_of_0d06ba_s18 gauge_theoretic_description_of_0d06ba_s19) (.seq (.prod (.arrow gauge_theoretic_description_of_0d06ba_l20 gauge_theoretic_description_of_0d06ba_s19 gauge_theoretic_description_of_0d06ba_s20) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l21 gauge_theoretic_description_of_0d06ba_s19 gauge_theoretic_description_of_0d06ba_s21) (.arrow gauge_theoretic_description_of_0d06ba_l22 gauge_theoretic_description_of_0d06ba_s21 gauge_theoretic_description_of_0d06ba_s22))) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l23 (tensorProduct gauge_theoretic_description_of_0d06ba_s20 gauge_theoretic_description_of_0d06ba_s22) gauge_theoretic_description_of_0d06ba_s23) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l24 gauge_theoretic_description_of_0d06ba_s23 gauge_theoretic_description_of_0d06ba_s24) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l25 gauge_theoretic_description_of_0d06ba_s24 gauge_theoretic_description_of_0d06ba_s25) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l26 gauge_theoretic_description_of_0d06ba_s25 gauge_theoretic_description_of_0d06ba_s26) (.seq (.prod (.seq (.arrow gauge_theoretic_description_of_0d06ba_l27 gauge_theoretic_description_of_0d06ba_s26 gauge_theoretic_description_of_0d06ba_s27) (.arrow gauge_theoretic_description_of_0d06ba_l28 gauge_theoretic_description_of_0d06ba_s27 gauge_theoretic_description_of_0d06ba_s28)) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l29 gauge_theoretic_description_of_0d06ba_s26 gauge_theoretic_description_of_0d06ba_s29) (.arrow gauge_theoretic_description_of_0d06ba_l30 gauge_theoretic_description_of_0d06ba_s29 gauge_theoretic_description_of_0d06ba_s30))) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l31 (tensorProduct gauge_theoretic_description_of_0d06ba_s28 gauge_theoretic_description_of_0d06ba_s30) gauge_theoretic_description_of_0d06ba_s31) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l32 gauge_theoretic_description_of_0d06ba_s31 gauge_theoretic_description_of_0d06ba_s32) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l33 gauge_theoretic_description_of_0d06ba_s32 gauge_theoretic_description_of_0d06ba_s33) (.seq (.arrow gauge_theoretic_description_of_0d06ba_l34 gauge_theoretic_description_of_0d06ba_s33 gauge_theoretic_description_of_0d06ba_s34) (.arrow gauge_theoretic_description_of_0d06ba_l35 gauge_theoretic_description_of_0d06ba_s34 gauge_theoretic_description_of_0d06ba_s35)))))))))))))))))))))))))

-- ── Evaluation arm sub-defs ───────────────────────────────────

-- truth arm
noncomputable def gauge_theoretic_description_of_0d06ba_true_arm : IGProtocol gauge_theoretic_description_of_0d06ba_initial gauge_theoretic_description_of_0d06ba_s35 :=
  (gauge_theoretic_description_of_0d06ba_protocol).restrictToEVALT

-- false arm
noncomputable def gauge_theoretic_description_of_0d06ba_false_arm : IGProtocol gauge_theoretic_description_of_0d06ba_initial gauge_theoretic_description_of_0d06ba_s35 :=
  (gauge_theoretic_description_of_0d06ba_protocol).restrictToEVALF

-- ── Verification theorems ─────────────────────────────────────

-- Tier: apply the Grammar to the object (self-application). assess_tier verdict on the imscribed tuple: .O₂dag.
def gauge_theoretic_description_of_0d06ba_tier_ground : OuroboricityTier := TierFunctor.obj gauge_theoretic_description_of_0d06ba_initial
def gauge_theoretic_description_of_0d06ba_tier : OuroboricityTier := TierFunctor.obj gauge_theoretic_description_of_0d06ba_s35
#eval gauge_theoretic_description_of_0d06ba_tier_ground  -- tier of the ground (pre-transformation)
#eval gauge_theoretic_description_of_0d06ba_tier  -- the Grammar's tuple-tier verdict

theorem gauge_theoretic_description_of_0d06ba_protocol_depth :
    gauge_theoretic_description_of_0d06ba_protocol.depth = 29 := by rfl

end Imscribing