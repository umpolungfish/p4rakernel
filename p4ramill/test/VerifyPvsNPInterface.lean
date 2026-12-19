import Imscribing.Millennium.PvsNP_Resolution

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

open Imscribing.Millennium.ComplexityUroboraeus
open Imscribing.Millennium.PvsNPResolution
open Millennium.PvsNP
open Millennium.PvsNP.PvsNP_Struct
open Millennium.PvsNP_Witness

-- Exact interface of the P vs NP structural closure.
-- NOTE: unlike the Yang-Mills and Stark master theorems, this closure still
-- carries domain-specific axioms; they are printed by scripts/verify_pvsnp.sh.

-- 1. Chiral doublet obstruction
#check (chiral_doublet_strictly_off_diagonal :
  uChi 6 = -4 ∧ uChi 5 = 0 ∧ uChi 10 = 0 ∧
  decodeFin16 6 ≠ decodeFin16 10 ∧ decodeFin16 6 ≠ decodeFin16 5)
#check (meta_threshold_invariants :
  parityBit5 6 = 0 ∧ parityBit5 9 = 0 ∧
  uChi 6 = -4 ∧ uChi 9 = 4 ∧ uChi 5 = 0 ∧ uChi 10 = 0)

-- 2. Epistemic obstruction at state 6
#check epistemic_state_6_blocks_diagonal
#check state_6_violates_poly_section

-- 3. Structural separation inputs
#check P_class_ne_NP_class
#check P_NP_different_tiers
#check P_ne_NP_structural_corollary

-- 4. Master closure
#check p_vs_np_master_closure
