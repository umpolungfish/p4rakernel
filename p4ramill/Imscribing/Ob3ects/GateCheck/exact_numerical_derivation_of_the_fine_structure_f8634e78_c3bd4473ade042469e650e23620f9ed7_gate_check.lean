-- IGProtocol scaffold: ⊢ → ⊙ → ⋈ → ⋈ → ∈ → ⊤ → ≻ → ⋈ → ⊡ → ⊥ → ≺ → ∋ → ⋈ → ∈ → ⊤ → ≻ → ⋈ → ⊡ → ⊥ → ≺ → ∋ → ⋈ → ∈ → ⊤ → ≻ → ⋈ → ⊡ → ⊥ → ≺ → ∋ → ⋈ → ∈ → ⊤ → ≻ → ⋈ → ⊡ → ⊥ → ≺ → ⊞ → ∋ → ⋈ → ∈ → ⊤ → ≻ → ⋈ → ⊡ → ⊥ → ≺ → ∋ → ⋈ → ⊙ → ⊣
-- Class: exact numerical derivation of the fine-structure constant using exclusively the grammar and prima logica
-- Fingerprint: sig=(26,10,11,5)
--   self_ref=False | frobenius_order=3
--   dialetheia_complete=True | period=52
-- Expected tier: O₂dag
-- ∈/∋ pairs: [(4, 11), (13, 20), (22, 29), (31, 39), (41, 48)]

import Imscribing.IGMorphism
import Imscribing.IGFunctor

namespace Imscribing
open Primitives Frobenius IGProtocol
open Dimensionality Topology Relational Polarity Grammar
     Fidelity KineticChar Granularity Criticality Protection Stoichiometry Chirality

-- ── Token → IG field mapping ──────────────────────────────────────────────
--   [0] ⊢     dim    := 𐑼               𐑼 → 𐑼  | initial object — ground of distinction
--   [1] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [2] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [3] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [4] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [5] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [6] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [7] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [8] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [9] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [10] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [11] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [12] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [13] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [14] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [15] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [16] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [17] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [18] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [19] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [20] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [21] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [22] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [23] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [24] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [25] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [26] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [27] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [28] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [29] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [30] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [31] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [32] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [33] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [34] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [35] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [36] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [37] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [38] ⊞    stoi   := 𐑳               𐑳 → 𐑳  | engage paradox — B-state, both arms
--   [39] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [40] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [41] ∈    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [42] ⊤     crit   := ⊙               ⊙ → ⊙  | evaluate-true — criticality gate open
--   [43] ≻      rel    := 𐑾               𐑾 → 𐑾  | forward morphism — bidirectional arrow
--   [44] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [45] ⊡      prot   := 𐑭               𐑭 → 𐑭  | irreversible fixation — winding number
--   [46] ⊥     chir   := 𐑖               𐑖 → 𐑖  | evaluate-false — chirality check
--   [47] ≺      pol    := 𐑗               𐑗 → 𐑗  | reverse morphism — parity flip
--   [48] ∋     stoi   := 𐑙               𐑙 → 𐑙  | fuse μ — assembly mode
--   [49] ⋈     fid    := 𐑱               𐑱 → 𐑱  | composition — regime coherence
--   [50] ⊙   gram   := 𐑠               𐑠 → 𐑠  | identity — self-imscription
--   [51] ⊣     top    := 𐑡               𐑡 → 𐑡  | terminal object — connectivity boundary

-- ── Stage Imscriptions (per-node cumulative) ────────────────
private def exact_numerical_derivation_of_the_fine_8a5252_initial : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_s0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_s1 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_s2 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_s3 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_s4 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_s5 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_s6 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_s7 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_s8 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := fee, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s9 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s10 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s11 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s12 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s13 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s14 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s15 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s16 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s17 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s18 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s19 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s20 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s21 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s22 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s23 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s24 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s25 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s26 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s27 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s28 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s29 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s30 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s31 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s32 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s33 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s34 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s35 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s36 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s37 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s38 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := up, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s39 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s40 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s41 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s42 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s43 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s44 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s45 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s46 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s47 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s48 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s49 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s50 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_s51 : Imscription :=
  { dim := array, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := thigh, gram := measure, crit := monad, chir := sure, stoi := hung, prot := ah }

-- ── Label Imscriptions (per-node delta) ─────────────────────
private def exact_numerical_derivation_of_the_fine_8a5252_l0 : Imscription :=
  { dim := array, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l1 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l2 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l3 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l4 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l5 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l6 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l7 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l8 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_l9 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l10 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l11 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l12 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l13 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l14 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l15 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l16 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l17 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_l18 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l19 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l20 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l21 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l22 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l23 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l24 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l25 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l26 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_l27 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l28 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l29 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l30 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l31 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l32 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l33 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l34 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l35 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_l36 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l37 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l38 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := up, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l39 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l40 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l41 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := thigh, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l42 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := monad, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l43 : Imscription :=
  { dim := dead, top := judge, rel := ian, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l44 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l45 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := ah }
private def exact_numerical_derivation_of_the_fine_8a5252_l46 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := sure, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l47 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l48 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l49 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l50 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := measure, crit := woe, chir := fee, stoi := hung, prot := awe }
private def exact_numerical_derivation_of_the_fine_8a5252_l51 : Imscription :=
  { dim := dead, top := judge, rel := ado, pol := church, fid := age, kin := yea, gran := bib, gram := vow, crit := woe, chir := fee, stoi := hung, prot := awe }

-- ── Main IGProtocol term ────────────────────────────────────
noncomputable def exact_numerical_derivation_of_the_fine_8a5252_protocol : IGProtocol exact_numerical_derivation_of_the_fine_8a5252_initial exact_numerical_derivation_of_the_fine_8a5252_s51 :=
  .withGram Grammar.measure <|
  (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l0 exact_numerical_derivation_of_the_fine_8a5252_initial exact_numerical_derivation_of_the_fine_8a5252_s0) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l1 exact_numerical_derivation_of_the_fine_8a5252_s0 exact_numerical_derivation_of_the_fine_8a5252_s1) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l2 exact_numerical_derivation_of_the_fine_8a5252_s1 exact_numerical_derivation_of_the_fine_8a5252_s2) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l3 exact_numerical_derivation_of_the_fine_8a5252_s2 exact_numerical_derivation_of_the_fine_8a5252_s3) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l4 exact_numerical_derivation_of_the_fine_8a5252_s3 exact_numerical_derivation_of_the_fine_8a5252_s4) (.seq (.prod (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l5 exact_numerical_derivation_of_the_fine_8a5252_s4 exact_numerical_derivation_of_the_fine_8a5252_s5) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l6 exact_numerical_derivation_of_the_fine_8a5252_s5 exact_numerical_derivation_of_the_fine_8a5252_s6) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l7 exact_numerical_derivation_of_the_fine_8a5252_s6 exact_numerical_derivation_of_the_fine_8a5252_s7) (.arrow exact_numerical_derivation_of_the_fine_8a5252_l8 exact_numerical_derivation_of_the_fine_8a5252_s7 exact_numerical_derivation_of_the_fine_8a5252_s8)))) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l9 exact_numerical_derivation_of_the_fine_8a5252_s4 exact_numerical_derivation_of_the_fine_8a5252_s9) (.arrow exact_numerical_derivation_of_the_fine_8a5252_l10 exact_numerical_derivation_of_the_fine_8a5252_s9 exact_numerical_derivation_of_the_fine_8a5252_s10))) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l11 (tensorProduct exact_numerical_derivation_of_the_fine_8a5252_s8 exact_numerical_derivation_of_the_fine_8a5252_s10) exact_numerical_derivation_of_the_fine_8a5252_s11) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l12 exact_numerical_derivation_of_the_fine_8a5252_s11 exact_numerical_derivation_of_the_fine_8a5252_s12) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l13 exact_numerical_derivation_of_the_fine_8a5252_s12 exact_numerical_derivation_of_the_fine_8a5252_s13) (.seq (.prod (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l14 exact_numerical_derivation_of_the_fine_8a5252_s13 exact_numerical_derivation_of_the_fine_8a5252_s14) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l15 exact_numerical_derivation_of_the_fine_8a5252_s14 exact_numerical_derivation_of_the_fine_8a5252_s15) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l16 exact_numerical_derivation_of_the_fine_8a5252_s15 exact_numerical_derivation_of_the_fine_8a5252_s16) (.arrow exact_numerical_derivation_of_the_fine_8a5252_l17 exact_numerical_derivation_of_the_fine_8a5252_s16 exact_numerical_derivation_of_the_fine_8a5252_s17)))) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l18 exact_numerical_derivation_of_the_fine_8a5252_s13 exact_numerical_derivation_of_the_fine_8a5252_s18) (.arrow exact_numerical_derivation_of_the_fine_8a5252_l19 exact_numerical_derivation_of_the_fine_8a5252_s18 exact_numerical_derivation_of_the_fine_8a5252_s19))) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l20 (tensorProduct exact_numerical_derivation_of_the_fine_8a5252_s17 exact_numerical_derivation_of_the_fine_8a5252_s19) exact_numerical_derivation_of_the_fine_8a5252_s20) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l21 exact_numerical_derivation_of_the_fine_8a5252_s20 exact_numerical_derivation_of_the_fine_8a5252_s21) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l22 exact_numerical_derivation_of_the_fine_8a5252_s21 exact_numerical_derivation_of_the_fine_8a5252_s22) (.seq (.prod (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l23 exact_numerical_derivation_of_the_fine_8a5252_s22 exact_numerical_derivation_of_the_fine_8a5252_s23) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l24 exact_numerical_derivation_of_the_fine_8a5252_s23 exact_numerical_derivation_of_the_fine_8a5252_s24) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l25 exact_numerical_derivation_of_the_fine_8a5252_s24 exact_numerical_derivation_of_the_fine_8a5252_s25) (.arrow exact_numerical_derivation_of_the_fine_8a5252_l26 exact_numerical_derivation_of_the_fine_8a5252_s25 exact_numerical_derivation_of_the_fine_8a5252_s26)))) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l27 exact_numerical_derivation_of_the_fine_8a5252_s22 exact_numerical_derivation_of_the_fine_8a5252_s27) (.arrow exact_numerical_derivation_of_the_fine_8a5252_l28 exact_numerical_derivation_of_the_fine_8a5252_s27 exact_numerical_derivation_of_the_fine_8a5252_s28))) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l29 (tensorProduct exact_numerical_derivation_of_the_fine_8a5252_s26 exact_numerical_derivation_of_the_fine_8a5252_s28) exact_numerical_derivation_of_the_fine_8a5252_s29) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l30 exact_numerical_derivation_of_the_fine_8a5252_s29 exact_numerical_derivation_of_the_fine_8a5252_s30) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l31 exact_numerical_derivation_of_the_fine_8a5252_s30 exact_numerical_derivation_of_the_fine_8a5252_s31) (.seq (.prod (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l32 exact_numerical_derivation_of_the_fine_8a5252_s31 exact_numerical_derivation_of_the_fine_8a5252_s32) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l33 exact_numerical_derivation_of_the_fine_8a5252_s32 exact_numerical_derivation_of_the_fine_8a5252_s33) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l34 exact_numerical_derivation_of_the_fine_8a5252_s33 exact_numerical_derivation_of_the_fine_8a5252_s34) (.arrow exact_numerical_derivation_of_the_fine_8a5252_l35 exact_numerical_derivation_of_the_fine_8a5252_s34 exact_numerical_derivation_of_the_fine_8a5252_s35)))) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l36 exact_numerical_derivation_of_the_fine_8a5252_s31 exact_numerical_derivation_of_the_fine_8a5252_s36) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l37 exact_numerical_derivation_of_the_fine_8a5252_s36 exact_numerical_derivation_of_the_fine_8a5252_s37) (.arrow exact_numerical_derivation_of_the_fine_8a5252_l38 exact_numerical_derivation_of_the_fine_8a5252_s37 exact_numerical_derivation_of_the_fine_8a5252_s38)))) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l39 (tensorProduct exact_numerical_derivation_of_the_fine_8a5252_s35 exact_numerical_derivation_of_the_fine_8a5252_s38) exact_numerical_derivation_of_the_fine_8a5252_s39) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l40 exact_numerical_derivation_of_the_fine_8a5252_s39 exact_numerical_derivation_of_the_fine_8a5252_s40) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l41 exact_numerical_derivation_of_the_fine_8a5252_s40 exact_numerical_derivation_of_the_fine_8a5252_s41) (.seq (.prod (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l42 exact_numerical_derivation_of_the_fine_8a5252_s41 exact_numerical_derivation_of_the_fine_8a5252_s42) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l43 exact_numerical_derivation_of_the_fine_8a5252_s42 exact_numerical_derivation_of_the_fine_8a5252_s43) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l44 exact_numerical_derivation_of_the_fine_8a5252_s43 exact_numerical_derivation_of_the_fine_8a5252_s44) (.arrow exact_numerical_derivation_of_the_fine_8a5252_l45 exact_numerical_derivation_of_the_fine_8a5252_s44 exact_numerical_derivation_of_the_fine_8a5252_s45)))) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l46 exact_numerical_derivation_of_the_fine_8a5252_s41 exact_numerical_derivation_of_the_fine_8a5252_s46) (.arrow exact_numerical_derivation_of_the_fine_8a5252_l47 exact_numerical_derivation_of_the_fine_8a5252_s46 exact_numerical_derivation_of_the_fine_8a5252_s47))) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l48 (tensorProduct exact_numerical_derivation_of_the_fine_8a5252_s45 exact_numerical_derivation_of_the_fine_8a5252_s47) exact_numerical_derivation_of_the_fine_8a5252_s48) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l49 exact_numerical_derivation_of_the_fine_8a5252_s48 exact_numerical_derivation_of_the_fine_8a5252_s49) (.seq (.arrow exact_numerical_derivation_of_the_fine_8a5252_l50 exact_numerical_derivation_of_the_fine_8a5252_s49 exact_numerical_derivation_of_the_fine_8a5252_s50) (.arrow exact_numerical_derivation_of_the_fine_8a5252_l51 exact_numerical_derivation_of_the_fine_8a5252_s50 exact_numerical_derivation_of_the_fine_8a5252_s51))))))))))))))))))))))))))

-- ── Evaluation arm sub-defs ───────────────────────────────────

-- truth arm
noncomputable def exact_numerical_derivation_of_the_fine_8a5252_true_arm : IGProtocol exact_numerical_derivation_of_the_fine_8a5252_initial exact_numerical_derivation_of_the_fine_8a5252_s51 :=
  (exact_numerical_derivation_of_the_fine_8a5252_protocol).restrictToEVALT

-- false arm
noncomputable def exact_numerical_derivation_of_the_fine_8a5252_false_arm : IGProtocol exact_numerical_derivation_of_the_fine_8a5252_initial exact_numerical_derivation_of_the_fine_8a5252_s51 :=
  (exact_numerical_derivation_of_the_fine_8a5252_protocol).restrictToEVALF

-- ── Verification theorems ─────────────────────────────────────

-- Tier: apply the Grammar to the object (self-application). assess_tier verdict on the imscribed tuple: .O₂dag.
def exact_numerical_derivation_of_the_fine_8a5252_tier_ground : OuroboricityTier := TierFunctor.obj exact_numerical_derivation_of_the_fine_8a5252_initial
def exact_numerical_derivation_of_the_fine_8a5252_tier : OuroboricityTier := TierFunctor.obj exact_numerical_derivation_of_the_fine_8a5252_s51
#eval exact_numerical_derivation_of_the_fine_8a5252_tier_ground  -- tier of the ground (pre-transformation)
#eval exact_numerical_derivation_of_the_fine_8a5252_tier  -- the Grammar's tuple-tier verdict

theorem exact_numerical_derivation_of_the_fine_8a5252_protocol_depth :
    exact_numerical_derivation_of_the_fine_8a5252_protocol.depth = 41 := by rfl

end Imscribing