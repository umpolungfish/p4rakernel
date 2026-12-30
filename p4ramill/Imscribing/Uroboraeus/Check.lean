/-
  Imscribing.Uroboraeus.Check
  Comprehensive inspection, typecheck, and axiom-audit harness for
  the CLINK L9 Gaussian Moat Resolution formalization.

  Architectural Map:
    PART I:   12-Axis Imscription Grammar, 49 Primal Atoms, Crystal Address Space (17,280,000)
    PART II:  IMASM Opcode Alphabet & Structural `protocol` Closure (Verdict T)
    PART III: Prima Logica Sixteen3 Trilattice, Frobenius μ ∘ δ = id, Re-Entry, and Wind
    PART IV:  Gaussian Integers ℤ[i], Algebraic Irreducibility, and Euclid's Lemma
    PART V:   Gaussian Moat Formulations, K = 1, 2 Finite Moats, Concrete Prime Chains
    PART VI:  Hodge Bridge Constructive State-Machine Compiler & Bidirectional Equivalence
    PART VII: Generalized Edge Register (EuclideanEdge vs. HodgeEdge Separation)
    PART VIII: Local CRT Moat Patterns vs. Global 2D Column Percolation
-/

import Imscribing.Uroboraeus.GaussianMoatResolution

open ImscribingMoat
open ImscribingMoat.GInt
open ImscribingMoat.Sixteen3

-- ============================================================================
-- SECTION 1: GRAMMAR, CRYSTAL BIJECTION, AND CLINK L9
-- ============================================================================

-- Check crystal address computation and bijective round-trip
#check (theGrammar : Imscription)
#check (clinkL8 : Imscription)
#check (clinkL9 : Imscription)

-- Verify combinatorics of the Arithmetic Ouroboros (3³ · 4⁵ · 5⁴ = 17,280,000)
#check (crystal_total_size : 3 ^ 3 * 4 ^ 5 * 5 ^ 4 = 17280000)
#check (primal_atom_count : 4 + 5 + 4 + 5 + 3 + 5 + 3 + 4 + 5 + 4 + 3 + 4 = 49)

-- Self-tensor identity (formal re-entry)
#check (tensorProduct_theGrammar_self : tensorProduct theGrammar theGrammar = theGrammar)
#check (tensorProduct_clinkL9_self : tensorProduct clinkL9 clinkL9 = clinkL9)

-- Address calculation and lossless decode
#check (crystalAddr_clinkL9 : crystalAddr clinkL9 = 8738897)
#check (crystalDecode_clinkL9 : crystalDecode 8738897 = some clinkL9)
#check (crystalAddr_lt : ∀ x : Imscription, crystalAddr x < 17280000)
#check (crystal_roundtrip : ∀ x : Imscription, crystalDecode (crystalAddr x) = some x)

-- ============================================================================
-- SECTION 2: IMASM OPCODES & STRUCTURAL PROTOCOL CLOSURE
-- ============================================================================

-- All 12 primal atom type programs in CLINK L9 achieve structural verdict T
#check (l9AtomPrograms : List (String × List Opcode))
#check (l9_atoms_protocol_close_T : l9AtomPrograms.all (fun entry => protocolClosesT entry.2) = true)

-- ============================================================================
-- SECTION 3: PRIMA LOGICA SIXTEEN_3 TRILATTICE
-- ============================================================================

-- Exact Frobenius round-trip: μ ∘ δ = id
#check (Sixteen3.mu_delta_id : ∀ x : Sixteen3, mu (delta x) = x)

-- Non-commutative re-entry and idempotent stabilization
#check (Sixteen3.inc_noncomm : inc onlyN onlyT ≠ inc onlyT onlyN)
#check (Sixteen3.inc_diag_idem : ∀ x : Sixteen3, inc (inc x x) (inc x x) = inc x x)
#check (Sixteen3.inc_diag_nonempty : ∀ x : Sixteen3, inc x x ≠ unmarked)

-- Monotonic informational walk: extensive, monotone, complete in 4 steps
#check (Sixteen3.wind_extensive : ∀ x : Sixteen3, le_i x (wind x) = true)
#check (Sixteen3.wind_monotone : ∀ x y : Sixteen3, le_i x y = true → le_i (wind x) (wind y) = true)
#check (Sixteen3.wind_four_complete : ∀ x : Sixteen3, wind (wind (wind (wind x))) = complete)
#check (Sixteen3.wind_fixed_iff : ∀ x : Sixteen3, wind x = x ↔ x = complete)
#check (Sixteen3.heldClosure_fixed_iff : ∀ x : Sixteen3, heldClosure x = x ↔ x.hasB = true)

-- ============================================================================
-- SECTION 4: GAUSSIAN ARITHMETIC & PRIMALITY IN ℤ[i]
-- ============================================================================

-- Algebraic norm multiplicativity and unit characterization
#check (GInt.normSq_mul : ∀ a b : GInt, normSq (a * b) = normSq a * normSq b)
#check (GInt.isUnit_iff_normSq_eq_one : ∀ u : GInt, IsUnit u ↔ normSq u = 1)

-- Euclid's lemma in ℕ (self-contained, 0 axioms)
#check (natPrime_dvd_mul : ∀ {p u v : Nat}, NatPrime p → p ∣ u * v → p ∣ u ∨ p ∣ v)

-- Primality transfer: NatPrime (normSq p) → IsGaussianPrime p
#check (isGaussianPrime_of_NatPrime_normSq : ∀ p : GInt, NatPrime (normSq p) → IsGaussianPrime p)

-- Inert primes p ≡ 3 (mod 4) remain prime in ℤ[i]
#check (isGaussianPrime_of_inert_three_mod_four :
  ∀ p : GInt, NatPrime (p.re.natAbs + p.im.natAbs) →
    (p.re.natAbs + p.im.natAbs) % 4 = 3 →
    (p.re = 0 ∨ p.im = 0) → IsGaussianPrime p)

-- D4 symmetry preservation of primality
#check (isGaussianPrime_neg : ∀ {p : GInt}, IsGaussianPrime p → IsGaussianPrime (-p))
#check (isGaussianPrime_conj : ∀ {p : GInt}, IsGaussianPrime p → IsGaussianPrime (conj p))
#check (isGaussianPrime_mul_i : ∀ {p : GInt}, IsGaussianPrime p → IsGaussianPrime (iUnit * p))
#check (isGaussianPrime_canonGInt : ∀ {z : GInt}, IsGaussianPrime z → IsGaussianPrime (canonGInt z))

-- ============================================================================
-- SECTION 5: FINITE MOAT PROOFS (K = 1, 2) & GROUND CHAINS
-- ============================================================================

-- Ground 11-step prime chain (1, 1) to (11, 4) with distSq ≤ 2
#check (concrete_prime_chain_1_1_to_11_4 :
  IsPrimeChain 2 ⟨1, 1⟩
    [⟨2, 1⟩, ⟨3, 2⟩, ⟨4, 1⟩, ⟨5, 2⟩, ⟨6, 1⟩, ⟨7, 2⟩, ⟨8, 3⟩, ⟨9, 4⟩, ⟨10, 3⟩, ⟨11, 4⟩]
    ⟨11, 4⟩)

-- Finite moat barriers at K = 1, 2: no escape possible from 1 + i
#check moat2_invariant
#check (no_escape_from_1_1_step2 : ¬ ∃ f : Nat → GInt, f 0 = ⟨1, 1⟩ ∧ BoundedStepWalk 2 f ∧ Escapes f)
#check (no_escape_from_1_1_step1 : ¬ ∃ f : Nat → GInt, f 0 = ⟨1, 1⟩ ∧ BoundedStepWalk 1 f ∧ Escapes f)

-- ============================================================================
-- SECTION 6: HODGE BRIDGE & CONSTRUCTIVE STATE-MACHINE COMPILER
-- ============================================================================

-- Compiling HodgeBridgeData K into an unbounded prime walk (zero axioms)
#check (hodge_bridge_implies_moat_resolution :
  ∀ {K : Nat}, HodgeBridgeData K → GaussianMoatResolution)

-- Prop-level bridge reduction
#check (hodge_bridge_prop_implies_moat_resolution :
  ∀ (K : Nat) (InZone : GInt → Prop) (anchor : GInt),
    IsGaussianPrime anchor → InZone anchor →
    (∀ p : GInt, IsGaussianPrime p → InZone p →
      ∃ seg q, IsPrimeChain K p seg q ∧ IsGaussianPrime q ∧ InZone q ∧ normSq p < normSq q) →
    GaussianMoatResolution)

-- Contrapositive duality: classical no-go empties the Euclidean Hodge bridge
#check (classical_no_go_forces_no_hodge_bridge :
  GaussianMoatConjecture → ∀ K : Nat, ¬ Nonempty (HodgeBridgeData K))

-- Exact bidirectional equivalence: GaussianMoatResolution ↔ ∃ K, Nonempty (HodgeBridgeData K)
#check (moat_resolution_iff_hodge_bridge :
  GaussianMoatResolution ↔ ∃ K : Nat, Nonempty (HodgeBridgeData K))

-- ============================================================================
-- SECTION 7: GENERALIZED EDGE REGISTER & HODGE ESCAPE (K = 2)
-- ============================================================================

-- Generalized edge compilation
#check (edge_bridge_implies_resolution :
  ∀ {Edge : GInt → GInt → Prop}, EdgeBridgeData Edge → EdgeResolution Edge)
#check (edge_resolution_iff_bridge :
  ∀ Edge : GInt → GInt → Prop, EdgeResolution Edge ↔ Nonempty (EdgeBridgeData Edge))
#check (gaussianMoat_iff_euclideanEdge :
  GaussianMoatResolution ↔ ∃ K : Nat, EdgeResolution (EuclideanEdge K))

-- Constructive infinitude of inert primes p ≡ 3 (mod 4)
#check (next_inert_prime_gt : ∀ N : Nat, ∃ p : Nat, N < p ∧ NatPrime p ∧ p % 4 = 3)

-- Resolution of the K = 2 moat under the extended Hodge-bridge register
#check (hodge_step_2_has_bridge : Nonempty (EdgeBridgeData (HodgeEdge 2 InertHodgeStep)))
#check (hodge_step_2_resolves : EdgeResolution (HodgeEdge 2 InertHodgeStep))

-- ============================================================================
-- SECTION 8: LOCAL CRT MOAT PATTERNS VS. GLOBAL 2D PERCOLATION
-- ============================================================================

-- Local CRT Moat Theorem: any finite pattern of prime offsets can be made composite
#check crt_kills_finite_pattern

-- Global 2D obstruction gap: finite prime sets never block any vertical line
#check finite_primes_never_cover_column

-- Unbounded sequence of coprime points on every vertical line
#check uncovered_column_unbounded

-- ============================================================================
-- SECTION 9: AXIOM AUDIT (NO SORRY, NO CUSTOM AXIOMS)
-- ============================================================================

#print axioms Sixteen3.mu_delta_id
#print axioms Sixteen3.wind_four_complete
#print axioms l9_atoms_protocol_close_T
#print axioms crystal_roundtrip
#print axioms isGaussianPrime_of_NatPrime_normSq
#print axioms isGaussianPrime_of_inert_three_mod_four
#print axioms concrete_prime_chain_1_1_to_11_4
#print axioms no_escape_from_1_1_step2
#print axioms hodge_bridge_implies_moat_resolution
#print axioms classical_no_go_forces_no_hodge_bridge
#print axioms moat_resolution_iff_hodge_bridge
#print axioms edge_bridge_implies_resolution
#print axioms edge_resolution_iff_bridge
#print axioms next_inert_prime_gt
#print axioms hodge_step_2_has_bridge
#print axioms hodge_step_2_resolves
#print axioms crt_kills_finite_pattern
#print axioms finite_primes_never_cover_column
#print axioms uncovered_column_unbounded
