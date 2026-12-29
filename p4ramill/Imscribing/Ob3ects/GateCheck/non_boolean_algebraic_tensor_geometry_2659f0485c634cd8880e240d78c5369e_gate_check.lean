-- IGProtocol scaffold: ⊢ → ⋈ → ⋈ → ⋈ → ≻ → ∈ → ⊤ → ⊥ → ∋ → ⋈ → ≻ → ∈ → ⊤ → ⊥ → ⊞ → ∋ → ⊙ → ⋈ → ≺ → ⊡ → ⋈ → ≻ → ∈ → ⊤ → ⊥ → ∋ → ⋈ → ⊙ → ∈ → ⊤ → ⊥ → ⊞ → ∋ → ⋈ → ≻ → ∈ → ⊤ → ⊥ → ∋ → ⊡ → ⋈ → ≺ → ⊡ → ⊣
-- Class: non_boolean_algebraic_tensor_geometry
-- Fingerprint: sig=(19,10,12,3)
--   self_ref=False | frobenius_order=3
--   dialetheia_complete=True | period=44
-- Expected tier: O₂dag
-- ∈/∋ pairs: [(5, 8), (11, 15), (22, 25), (28, 32), (35, 38)]

import Imscribing.IGMorphism
import Imscribing.IGFunctor

namespace Imscribing
open Primitives Frobenius IGProtocol
open Dimensionality Topology Relational Polarity Grammar
     Fidelity KineticChar Granularity Criticality Protection Stoichiometry Chirality

-- ── Token → IG field mapping ──────────────────────────────────────────────
--   [0] ⊢     dim    := 𐑼               𐑼 → 𐑼  | initial object — ground of distinction
--   [1] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [2] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [3] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [4] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [5] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [6] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [7] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [8] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [9] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [10] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [11] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [12] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [13] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [14] ⊞    stoi   := 𐑳               𐑳 → 𐑳  | engage paradox — B-state, both arms
--   [15] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [16] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [17] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [18] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [19] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [20] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [21] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [22] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [23] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [24] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [25] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [26] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [27] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [28] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [29] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [30] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [31] ⊞    stoi   := 𐑳               𐑳 → 𐑳  | engage paradox — B-state, both arms
--   [32] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [33] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [34] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [35] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [36] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [37] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [38] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [39] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [40] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [41] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [42] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [43] ⊣     top    := 𐑡               𐑡 → 𐑡  | terminal object — connectivity boundary

-- ── Stage Imscriptions (per-node cumulative) ────────────────
private def non_boolean_algebraic_tensor_geometry_initial : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_s0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_s1 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_s2 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_s3 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_s4 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_s5 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_s6 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_s7 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_s8 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_s9 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_s10 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_s11 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_s12 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_s13 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_s14 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := up, prot := awe }
private def non_boolean_algebraic_tensor_geometry_s15 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := monad, chir := sure, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_s16 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_s17 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_s18 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_s19 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s20 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s21 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s22 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s23 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s24 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s25 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s26 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s27 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s28 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s29 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s30 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s31 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s32 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s33 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s34 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s35 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s36 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s37 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s38 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s39 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s40 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s41 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s42 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_s43 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }

-- ── Label Imscriptions (per-node delta) ─────────────────────
private def non_boolean_algebraic_tensor_geometry_l0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l1 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l2 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l3 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l4 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l5 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l6 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l7 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l8 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l9 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l10 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l11 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l12 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l13 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l14 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := up, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l15 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l16 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l17 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l18 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l19 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_l20 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l21 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l22 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l23 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l24 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l25 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l26 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l27 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l28 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l29 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l30 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l31 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := up, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l32 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l33 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l34 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l35 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l36 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l37 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l38 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l39 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_l40 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l41 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def non_boolean_algebraic_tensor_geometry_l42 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def non_boolean_algebraic_tensor_geometry_l43 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }

-- ── Main IGProtocol term ────────────────────────────────────
noncomputable def non_boolean_algebraic_tensor_geometry_protocol : IGProtocol non_boolean_algebraic_tensor_geometry_initial non_boolean_algebraic_tensor_geometry_s43 :=
  .withGram Grammar.measure <|
  (.seq (.arrow non_boolean_algebraic_tensor_geometry_l0 non_boolean_algebraic_tensor_geometry_initial non_boolean_algebraic_tensor_geometry_s0) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l1 non_boolean_algebraic_tensor_geometry_s0 non_boolean_algebraic_tensor_geometry_s1) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l2 non_boolean_algebraic_tensor_geometry_s1 non_boolean_algebraic_tensor_geometry_s2) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l3 non_boolean_algebraic_tensor_geometry_s2 non_boolean_algebraic_tensor_geometry_s3) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l4 non_boolean_algebraic_tensor_geometry_s3 non_boolean_algebraic_tensor_geometry_s4) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l5 non_boolean_algebraic_tensor_geometry_s4 non_boolean_algebraic_tensor_geometry_s5) (.seq (.prod (.arrow non_boolean_algebraic_tensor_geometry_l6 non_boolean_algebraic_tensor_geometry_s5 non_boolean_algebraic_tensor_geometry_s6) (.arrow non_boolean_algebraic_tensor_geometry_l7 non_boolean_algebraic_tensor_geometry_s5 non_boolean_algebraic_tensor_geometry_s7)) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l8 (tensorProduct non_boolean_algebraic_tensor_geometry_s6 non_boolean_algebraic_tensor_geometry_s7) non_boolean_algebraic_tensor_geometry_s8) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l9 non_boolean_algebraic_tensor_geometry_s8 non_boolean_algebraic_tensor_geometry_s9) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l10 non_boolean_algebraic_tensor_geometry_s9 non_boolean_algebraic_tensor_geometry_s10) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l11 non_boolean_algebraic_tensor_geometry_s10 non_boolean_algebraic_tensor_geometry_s11) (.seq (.prod (.arrow non_boolean_algebraic_tensor_geometry_l12 non_boolean_algebraic_tensor_geometry_s11 non_boolean_algebraic_tensor_geometry_s12) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l13 non_boolean_algebraic_tensor_geometry_s11 non_boolean_algebraic_tensor_geometry_s13) (.arrow non_boolean_algebraic_tensor_geometry_l14 non_boolean_algebraic_tensor_geometry_s13 non_boolean_algebraic_tensor_geometry_s14))) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l15 (tensorProduct non_boolean_algebraic_tensor_geometry_s12 non_boolean_algebraic_tensor_geometry_s14) non_boolean_algebraic_tensor_geometry_s15) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l16 non_boolean_algebraic_tensor_geometry_s15 non_boolean_algebraic_tensor_geometry_s16) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l17 non_boolean_algebraic_tensor_geometry_s16 non_boolean_algebraic_tensor_geometry_s17) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l18 non_boolean_algebraic_tensor_geometry_s17 non_boolean_algebraic_tensor_geometry_s18) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l19 non_boolean_algebraic_tensor_geometry_s18 non_boolean_algebraic_tensor_geometry_s19) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l20 non_boolean_algebraic_tensor_geometry_s19 non_boolean_algebraic_tensor_geometry_s20) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l21 non_boolean_algebraic_tensor_geometry_s20 non_boolean_algebraic_tensor_geometry_s21) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l22 non_boolean_algebraic_tensor_geometry_s21 non_boolean_algebraic_tensor_geometry_s22) (.seq (.prod (.arrow non_boolean_algebraic_tensor_geometry_l23 non_boolean_algebraic_tensor_geometry_s22 non_boolean_algebraic_tensor_geometry_s23) (.arrow non_boolean_algebraic_tensor_geometry_l24 non_boolean_algebraic_tensor_geometry_s22 non_boolean_algebraic_tensor_geometry_s24)) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l25 (tensorProduct non_boolean_algebraic_tensor_geometry_s23 non_boolean_algebraic_tensor_geometry_s24) non_boolean_algebraic_tensor_geometry_s25) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l26 non_boolean_algebraic_tensor_geometry_s25 non_boolean_algebraic_tensor_geometry_s26) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l27 non_boolean_algebraic_tensor_geometry_s26 non_boolean_algebraic_tensor_geometry_s27) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l28 non_boolean_algebraic_tensor_geometry_s27 non_boolean_algebraic_tensor_geometry_s28) (.seq (.prod (.arrow non_boolean_algebraic_tensor_geometry_l29 non_boolean_algebraic_tensor_geometry_s28 non_boolean_algebraic_tensor_geometry_s29) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l30 non_boolean_algebraic_tensor_geometry_s28 non_boolean_algebraic_tensor_geometry_s30) (.arrow non_boolean_algebraic_tensor_geometry_l31 non_boolean_algebraic_tensor_geometry_s30 non_boolean_algebraic_tensor_geometry_s31))) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l32 (tensorProduct non_boolean_algebraic_tensor_geometry_s29 non_boolean_algebraic_tensor_geometry_s31) non_boolean_algebraic_tensor_geometry_s32) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l33 non_boolean_algebraic_tensor_geometry_s32 non_boolean_algebraic_tensor_geometry_s33) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l34 non_boolean_algebraic_tensor_geometry_s33 non_boolean_algebraic_tensor_geometry_s34) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l35 non_boolean_algebraic_tensor_geometry_s34 non_boolean_algebraic_tensor_geometry_s35) (.seq (.prod (.arrow non_boolean_algebraic_tensor_geometry_l36 non_boolean_algebraic_tensor_geometry_s35 non_boolean_algebraic_tensor_geometry_s36) (.arrow non_boolean_algebraic_tensor_geometry_l37 non_boolean_algebraic_tensor_geometry_s35 non_boolean_algebraic_tensor_geometry_s37)) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l38 (tensorProduct non_boolean_algebraic_tensor_geometry_s36 non_boolean_algebraic_tensor_geometry_s37) non_boolean_algebraic_tensor_geometry_s38) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l39 non_boolean_algebraic_tensor_geometry_s38 non_boolean_algebraic_tensor_geometry_s39) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l40 non_boolean_algebraic_tensor_geometry_s39 non_boolean_algebraic_tensor_geometry_s40) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l41 non_boolean_algebraic_tensor_geometry_s40 non_boolean_algebraic_tensor_geometry_s41) (.seq (.arrow non_boolean_algebraic_tensor_geometry_l42 non_boolean_algebraic_tensor_geometry_s41 non_boolean_algebraic_tensor_geometry_s42) (.arrow non_boolean_algebraic_tensor_geometry_l43 non_boolean_algebraic_tensor_geometry_s42 non_boolean_algebraic_tensor_geometry_s43)))))))))))))))))))))))))))))))))))))

-- ── Evaluation arm sub-defs ───────────────────────────────────

-- truth arm
noncomputable def non_boolean_algebraic_tensor_geometry_true_arm : IGProtocol non_boolean_algebraic_tensor_geometry_initial non_boolean_algebraic_tensor_geometry_s43 :=
  (non_boolean_algebraic_tensor_geometry_protocol).restrictToEVALT

-- false arm
noncomputable def non_boolean_algebraic_tensor_geometry_false_arm : IGProtocol non_boolean_algebraic_tensor_geometry_initial non_boolean_algebraic_tensor_geometry_s43 :=
  (non_boolean_algebraic_tensor_geometry_protocol).restrictToEVALF

-- ── Verification theorems ─────────────────────────────────────

-- Tier: apply the Grammar to the object (self-application). assess_tier verdict on the imscribed tuple: .O₂dag.
def non_boolean_algebraic_tensor_geometry_tier_ground : OuroboricityTier := TierFunctor.obj non_boolean_algebraic_tensor_geometry_initial
def non_boolean_algebraic_tensor_geometry_tier : OuroboricityTier := TierFunctor.obj non_boolean_algebraic_tensor_geometry_s43
#eval non_boolean_algebraic_tensor_geometry_tier_ground  -- tier of the ground (pre-transformation)
#eval non_boolean_algebraic_tensor_geometry_tier  -- the Grammar's tuple-tier verdict

theorem non_boolean_algebraic_tensor_geometry_protocol_depth :
    non_boolean_algebraic_tensor_geometry_protocol.depth = 39 := by rfl

end Imscribing