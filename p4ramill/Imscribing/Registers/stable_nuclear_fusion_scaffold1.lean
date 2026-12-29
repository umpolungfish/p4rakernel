-- IGProtocol scaffold: VINIT → AFWD → CLINK → FSPLIT → EVALT → AFWD → FFUSE → CLINK → FSPLIT → EVALF → AREV → FFUSE → ENGAGR → AFWD → IMSCRIB → IFIX → TANCH
-- Class: stable nuclear fusion
-- Fingerprint: sig=(9,4,3,1)
--   self_ref=False | frobenius_order=3
--   dialetheia_complete=True | period=17
-- Expected tier: O₂
-- FSPLIT/FFUSE pairs: [(3, 6), (8, 11)]

import Imscribing.IGMorphism
import Imscribing.IGFunctor
import Imscribing.IGScaffold

namespace Imscribing
open Primitives Frobenius IGProtocol
open Dimensionality Topology Relational Polarity Grammar
     Fidelity KineticChar Granularity Criticality Protection Stoichiometry Chirality

-- ── Token → IG field mapping ──────────────────────────────────────────────
--   [0] VINIT     dim    := 𐑼               𐑼 → 𐑾  | initial object — ground of distinction
--   [1] AFWD      rel    := 𐑾               𐑼 → 𐑱  | forward morphism — bidirectional arrow
--   [2] CLINK     fid    := 𐑱               𐑾 → 𐑚  | composition — regime coherence
--   [3] FSPLIT    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [4] EVALT     crit   := ⊙               𐑚 → 𐑙  | evaluate-true — criticality gate open
--   [5] AFWD      rel    := 𐑾               𐑚 → 𐑙  | forward morphism — bidirectional arrow
--   [6] FFUSE     stoi   := 𐑙               𐑙 → 𐑱  | fuse μ — assembly mode
--   [7] CLINK     fid    := 𐑱               𐑙 → 𐑚  | composition — regime coherence
--   [8] FSPLIT    gran   := 𐑚               𐑚 → 𐑚  | split δ — range decomposition
--   [9] EVALF     chir   := 𐑖               𐑚 → 𐑙  | evaluate-false — chirality check
--   [10] AREV      pol    := 𐑗               𐑚 → 𐑙  | reverse morphism — parity flip
--   [11] FFUSE     stoi   := 𐑙               𐑙 → 𐑳  | fuse μ — assembly mode
--   [12] ENGAGR    stoi   := 𐑳               𐑙 → 𐑾  | engage paradox — B-state, both arms
--   [13] AFWD      rel    := 𐑾               𐑳 → 𐑠  | forward morphism — bidirectional arrow
--   [14] IMSCRIB   gram   := 𐑠               𐑾 → 𐑭  | identity — self-imscription
--   [15] IFIX      prot   := 𐑭               𐑠 → 𐑡  | irreversible fixation — winding number
--   [16] TANCH     top    := 𐑡               𐑭 → 𐑼  | terminal object — connectivity boundary

-- ── Main IGProtocol term ────────────────────────────────────────────────────

noncomputable def stable_nuclear_fusion_protocol : IGProtocol 𐑼 𐑡 :=
  .withGram .measure <|
  (.arrow 𐑼 𐑼 𐑾) ▷  -- [0] VINIT | dim := 𐑼 | initial object
  (.arrow 𐑾 𐑼 𐑱) ▷  -- [1] AFWD | rel := 𐑾 | forward morphism
  (.arrow 𐑱 𐑾 𐑚) ▷  -- [2] CLINK | fid := 𐑱 | composition
  -- FSPLIT [3] (gran := 𐑚) / FFUSE [6] (stoi := 𐑙)
  mkFSplit
    (.seq
      (.arrow ⊙ 𐑚 𐑙)  -- [4] EVALT | crit := ⊙ | evaluate-true
      (.arrow 𐑾 𐑚 𐑙))  -- [5] AFWD | rel := 𐑾 | forward morphism
    (.refl 𐑙)           -- F-branch: empty arc (direct to FFUSE.F)
    (.arrow 𐑙 𐑙 𐑱) ▷  -- [6] FFUSE | stoi := 𐑙 | reconnect
  (.arrow 𐑱 𐑙 𐑚) ▷  -- [7] CLINK | fid := 𐑱 | sustained burn phase
  -- FSPLIT [8] (gran := 𐑚) / FFUSE [11] (stoi := 𐑙)
  mkFSplit
    (.refl 𐑙)           -- T-branch: empty arc (direct to FFUSE.T)
    (.seq
      (.arrow 𐑖 𐑚 𐑙)  -- [9] EVALF | chir := 𐑖 | evaluate-false
      (.arrow 𐑗 𐑚 𐑙))  -- [10] AREV | pol := 𐑗 | reverse morphism
    (.arrow 𐑙 𐑙 𐑳) ▷  -- [11] FFUSE | stoi := 𐑙 | reconnect
  (.arrow 𐑳 𐑙 𐑾) ▷  -- [12] ENGAGR | stoi := 𐑳 | marginal stability state
  (.arrow 𐑾 𐑳 𐑠) ▷  -- [13] AFWD | rel := 𐑾 | energy extraction
  (.arrow 𐑠 𐑾 𐑭) ▷  -- [14] IMSCRIB | gram := 𐑠 | self-imscription
  (.arrow 𐑭 𐑠 𐑡) ▷  -- [15] IFIX | prot := 𐑭 | irreversible fixation
  (.arrow 𐑡 𐑭 𐑼)    -- [16] TANCH | top := 𐑡 | terminal object
-- ── Evaluation arm sub-defs ─────────────────────────────────────────────────

-- truth arm
noncomputable def stable_nuclear_fusion_true_arm : IGProtocol 𐑼 𐑡 :=
  (stable_nuclear_fusion_protocol).restrictToEVALT

-- false arm
noncomputable def stable_nuclear_fusion_false_arm : IGProtocol 𐑼 𐑡 :=
  (stable_nuclear_fusion_protocol).restrictToEVALF

-- ── Verification theorems ───────────────────────────────────────────────────

theorem stable_nuclear_fusion_tier : TierFunctor.obj 𐑼 = .O₂ := by decide

end Imscribing
