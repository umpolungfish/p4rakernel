import Mathlib

/-!
# Fine-structure derivation from Grammar and Prima Logica

Standalone Mathlib development of the structural, spectral, geometric,
phenomenological, and append-only derivation chain recorded in
`ig-docs/finederive.md`.
-/

namespace Imscribing.Derivations.FineStructure

/-! ## Prima Logica split, fuse, and re-entry -/

structure Sixteen3 where
  hasN : Bool
  hasT : Bool
  hasF : Bool
  hasB : Bool
  deriving DecidableEq, Repr

namespace Sixteen3

def delta (x : Sixteen3) : Sixteen3 × Sixteen3 × Sixteen3 :=
  (⟨x.hasN, false, false, false⟩,
   ⟨false, x.hasT, false, x.hasB⟩,
   ⟨false, false, x.hasF, x.hasB⟩)

def mu (parts : Sixteen3 × Sixteen3 × Sixteen3) : Sixteen3 :=
  ⟨parts.1.hasN, parts.2.1.hasT, parts.2.2.hasF,
   parts.2.1.hasB && parts.2.2.hasB⟩

theorem mu_delta_id (x : Sixteen3) : mu (delta x) = x := by
  cases x with
  | mk n t f b => cases b <;> rfl

def inc (a b : Sixteen3) : Sixteen3 := ⟨b.hasN, a.hasT, b.hasF, true⟩

theorem inc_diag_idempotent (x : Sixteen3) :
    inc (inc x x) (inc x x) = inc x x := by
  cases x
  rfl

def toFin (x : Sixteen3) : Fin 16 :=
  ⟨(if x.hasN then 1 else 0) + (if x.hasT then 2 else 0) +
    (if x.hasF then 4 else 0) + (if x.hasB then 8 else 0), by
      cases x.hasN <;> cases x.hasT <;> cases x.hasF <;> cases x.hasB <;> decide⟩

def ofFin (n : Fin 16) : Sixteen3 :=
  ⟨n.val % 2 == 1, (n.val / 2) % 2 == 1,
    (n.val / 4) % 2 == 1, (n.val / 8) % 2 == 1⟩

theorem ofFin_toFin (x : Sixteen3) : ofFin (toFin x) = x := by
  cases x with
  | mk n t f b => cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem toFin_ofFin (n : Fin 16) : toFin (ofFin n) = n := by
  fin_cases n <;> decide

end Sixteen3

/-! ## Twelve-slot Grammar imscription and probe coupling -/

structure Imscription where
  dim         : Fin 4
  boundary    : Fin 5
  functor     : Fin 4
  parity      : Fin 5
  fidelity    : Fin 3
  kinetics    : Fin 5
  granularity : Fin 3
  composition : Fin 4
  criticality : Fin 5
  chirality   : Fin 4
  stoich      : Fin 3
  winding     : Fin 4
  deriving DecidableEq, Repr

def finMin {n : Nat} (a b : Fin n) : Fin n :=
  if a.val ≤ b.val then a else b

def finMax {n : Nat} (a b : Fin n) : Fin n :=
  if a.val ≤ b.val then b else a

def tensorProduct (a b : Imscription) : Imscription :=
  { dim := finMax a.dim b.dim
    boundary := finMax a.boundary b.boundary
    functor := finMax a.functor b.functor
    parity := finMin a.parity b.parity
    fidelity := finMin a.fidelity b.fidelity
    kinetics := finMax a.kinetics b.kinetics
    granularity := finMax a.granularity b.granularity
    composition := finMax a.composition b.composition
    criticality := finMax a.criticality b.criticality
    chirality := finMax a.chirality b.chirality
    stoich := finMax a.stoich b.stoich
    winding := finMax a.winding b.winding }

def theGrammar : Imscription :=
  { dim := ⟨2, by decide⟩
    boundary := ⟨1, by decide⟩
    functor := ⟨1, by decide⟩
    parity := ⟨4, by decide⟩
    fidelity := ⟨2, by decide⟩
    kinetics := ⟨2, by decide⟩
    granularity := ⟨1, by decide⟩
    composition := ⟨2, by decide⟩
    criticality := ⟨3, by decide⟩
    chirality := ⟨3, by decide⟩
    stoich := ⟨0, by decide⟩
    winding := ⟨2, by decide⟩ }

theorem grammar_self_reentry : tensorProduct theGrammar theGrammar = theGrammar := by
  rfl

def μ_A (a b : Imscription) : Imscription := tensorProduct a b

theorem imscription_frobenius_reentry : μ_A theGrammar theGrammar = theGrammar := by
  exact grammar_self_reentry

private theorem finMin_top {n : Nat} (p : Fin (n + 1)) :
    finMin ⟨n, Nat.lt_succ_self n⟩ p = p := by
  unfold finMin
  by_cases h : n ≤ p.val
  · rw [if_pos h]
    exact Fin.ext (Nat.le_antisymm h (Nat.lt_succ_iff.mp p.isLt))
  · rw [if_neg h]

private theorem finMax_bot {n : Nat} (p : Fin (n + 1)) :
    finMax ⟨0, Nat.zero_lt_succ n⟩ p = p := by
  unfold finMax
  rw [if_pos (Nat.zero_le p.val)]

private theorem finMax_top {n : Nat} (p : Fin (n + 1)) :
    finMax ⟨n, Nat.lt_succ_self n⟩ p = ⟨n, Nat.lt_succ_self n⟩ := by
  unfold finMax
  by_cases h : n ≤ p.val
  · rw [if_pos h]
    exact Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp p.isLt) h)
  · rw [if_neg h]

theorem theGrammar_probe_coupling (P : Imscription) :
    (tensorProduct theGrammar P).chirality = theGrammar.chirality ∧
    (tensorProduct theGrammar P).parity = P.parity ∧
    (tensorProduct theGrammar P).fidelity = P.fidelity ∧
    (tensorProduct theGrammar P).stoich = P.stoich := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact finMax_top P.chirality
  · exact finMin_top P.parity
  · exact finMin_top P.fidelity
  · exact finMax_bot P.stoich

/-! ## Self-contained Grammar tensor and dual-frame scale -/

structure GrammarCoordinates where
  dim         : Nat
  boundary    : Nat
  functor     : Nat
  parity      : Nat
  fidelity    : Nat
  kinetics    : Nat
  granularity : Nat
  composition : Nat
  criticality : Nat
  chirality   : Nat
  stoich      : Nat
  winding     : Nat
  deriving DecidableEq, Repr

def grammarTensor (a b : GrammarCoordinates) : GrammarCoordinates :=
  ⟨max a.dim b.dim, max a.boundary b.boundary, max a.functor b.functor,
   min a.parity b.parity, min a.fidelity b.fidelity, max a.kinetics b.kinetics,
   max a.granularity b.granularity, max a.composition b.composition,
   max a.criticality b.criticality, max a.chirality b.chirality,
   max a.stoich b.stoich, max a.winding b.winding⟩

def grammarCoordinates : GrammarCoordinates :=
  ⟨2, 1, 1, 4, 2, 2, 1, 2, 3, 3, 0, 2⟩

theorem grammar_tensor_reentry :
    grammarTensor grammarCoordinates grammarCoordinates = grammarCoordinates := by
  rfl

theorem grammar_frobenius_reentry :
    grammarTensor grammarCoordinates grammarCoordinates = grammarCoordinates :=
  grammar_tensor_reentry

abbrev Zeta7 := Fin 6 → ℤ

def zeta7One : Zeta7 := fun i => if i = 0 then 1 else 0

def sic49DualFrameTerms (b : Fin 49) (Pi : Fin 49 → Zeta7) : Zeta7 :=
  Finset.univ.sum fun a : Fin 49 =>
    (if a = b then (8 : ℤ) else 1) • (8 • Pi a - zeta7One)

theorem sic_49_dual_frame_identity (b : Fin 49) (Pi : Fin 49 → Zeta7)
    (hsum : Finset.univ.sum Pi = (7 : ℤ) • zeta7One) :
    sic49DualFrameTerms b Pi = (56 : ℤ) • Pi b := by
  classical
  have hterm (a : Fin 49) :
      (if a = b then (8 : ℤ) else 1) • (8 • Pi a - zeta7One) =
        (8 • Pi a - zeta7One) +
          (if a = b then (7 : ℤ) • (8 • Pi a - zeta7One) else 0) := by
    by_cases hab : a = b
    · subst a
      simp only [↓reduceIte]
      module
    · simp [hab]
  have hbase : (∑ a : Fin 49, (8 • Pi a - zeta7One)) =
      (7 : ℤ) • zeta7One := by
    change (∑ a ∈ Finset.univ, (8 • Pi a - zeta7One)) = _
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum]
    have hone : Finset.univ.sum (fun _a : Fin 49 => zeta7One) = (49 : ℤ) • zeta7One := by simp
    rw [hone, hsum]
    module
  have hsingle : (∑ a : Fin 49,
      if a = b then (7 : ℤ) • (8 • Pi a - zeta7One) else 0) =
      (7 : ℤ) • (8 • Pi b - zeta7One) := by
    simp
  unfold sic49DualFrameTerms
  calc
    Finset.univ.sum (fun a : Fin 49 =>
        (if a = b then (8 : ℤ) else 1) • (8 • Pi a - zeta7One)) =
        Finset.univ.sum (fun a : Fin 49 => 8 • Pi a - zeta7One) +
          Finset.univ.sum (fun a : Fin 49 =>
            (if a = b then (7 : ℤ) • (8 • Pi a - zeta7One) else 0)) := by
      calc
        Finset.univ.sum (fun a : Fin 49 =>
            (if a = b then (8 : ℤ) else 1) • (8 • Pi a - zeta7One)) =
            Finset.univ.sum (fun a : Fin 49 =>
              (8 • Pi a - zeta7One) +
                (if a = b then (7 : ℤ) • (8 • Pi a - zeta7One) else 0)) := by
          apply Finset.sum_congr rfl
          intro a ha
          exact hterm a
        _ = _ := by simp_rw [Finset.sum_add_distrib]
    _ = (7 : ℤ) • zeta7One + (7 : ℤ) • (8 • Pi b - zeta7One) := by rw [hbase, hsingle]
    _ = (56 : ℤ) • Pi b := by module

theorem sic_49_dual_frame_scale : 7 * 8 = 56 ∧ 3 * 56 = 168 := by decide

/-! ## Structural counts and the bare inverse coupling -/

def axisArities : List Nat := [4, 5, 4, 5, 3, 5, 3, 4, 5, 4, 3, 4]

theorem grammar_partition_counts :
    axisArities.length = 12 ∧
    axisArities.foldl (· + ·) 0 = 49 ∧
    axisArities.foldl (· * ·) 1 = 17280000 := by
  decide

def dimFrame : Nat := 7
def numAxes : Nat := axisArities.length
def numAtoms : Nat := axisArities.foldl (· + ·) 0
def totalTuples : Nat := axisArities.foldl (· * ·) 1
def dualCoeff : Nat := dimFrame + 1
def reconCoeff : Nat := dimFrame * dualCoeff
def cardFour : Nat := 4
def cardOrders : Nat := 3
def cardSixteen3 : Nat := 16
def bareAlphaInv : Nat := 137

theorem grammar_structural_counts :
    numAxes = 12 ∧ numAtoms = dimFrame * dimFrame ∧ dualCoeff = 8 ∧
    reconCoeff = 56 ∧ totalTuples = 17280000 := by
  decide

def sym2Card (n : Nat) : Nat := n * (n + 1) / 2

theorem bare_alpha_inv_triad :
    (numAxes * numAxes - dimFrame = bareAlphaInv) ∧
    (cardOrders * (dimFrame * dimFrame - 1) - dimFrame = bareAlphaInv) ∧
    (sym2Card cardSixteen3 + 1 = bareAlphaInv) ∧
    (numAtoms + reconCoeff + 2 * cardSixteen3 = bareAlphaInv) := by
  decide

/-- The three-order adjoint dimension equals the tangent endomorphism dimension
exactly at the nontrivial frame dimension seven. -/
theorem dim_selection_unique (d : Nat) (hd : 1 < d)
    (h : 3 * (d * d - 1) = (2 * (d - 1)) * (2 * (d - 1))) : d = 7 := by
  set k := d - 1
  have hk_pos : 0 < k := by dsimp [k]; omega
  have hd_eq : d = k + 1 := by dsimp [k]; omega
  have hsq : (k + 1) * (k + 1) - 1 = k * (k + 2) := by
    have hmul : (k + 1) * (k + 1) = k * (k + 2) + 1 := by nlinarith
    rw [hmul, Nat.add_sub_cancel]
  have hrew := h
  rw [hd_eq, hsq] at hrew
  have hred : 3 * (k * (k + 2)) = 4 * (k * k) := by
    nlinarith [hrew]
  have hk6 : k = 6 := by nlinarith [hred, hk_pos]
  omega

private theorem one_le_pow2 (t : Nat) : 1 ≤ 2 ^ t := by
  induction t with
  | zero => decide
  | succ t ih =>
      rw [Nat.pow_succ, Nat.mul_two]
      exact Nat.le_trans ih (Nat.le_add_right (2 ^ t) (2 ^ t))

theorem unique_k_d_b_from_axioms (k d b : Nat)
    (hk : 0 < k) (hd : 1 < d)
    (h1 : k * (d * d - 1) = (2 * (d - 1)) * (2 * (d - 1)))
    (h2 : d * (d - 1) = 2 * k * d)
    (h3 : (2 * (d - 1)) * (2 * (d - 1)) - d =
      2 ^ b * (2 ^ b + 1) / 2 + 1) :
    k = 3 ∧ d = 7 ∧ b = 4 := by
  have hd0 : 0 < d := Nat.lt_trans Nat.zero_lt_one hd
  have h2' : d * (d - 1) = d * (2 * k) := by
    rw [Nat.mul_comm d (2 * k)]
    exact h2
  have hd_sub : d - 1 = 2 * k := Nat.eq_of_mul_eq_mul_left hd0 h2'
  have hd_eq : d = 2 * k + 1 := by
    calc
      d = (d - 1) + 1 := (Nat.sub_add_cancel (Nat.le_of_lt hd)).symm
      _ = 2 * k + 1 := by rw [hd_sub]
  set m := 2 * k
  have hsq : d * d - 1 = m * (m + 2) := by
    have ha : (m + 1) * (m + 1) = m * (m + 2) + 1 := by
      calc
        (m + 1) * (m + 1) = (m + 1) * m + (m + 1) * 1 := Nat.mul_add (m + 1) m 1
        _ = (m * m + 1 * m) + (m + 1) := by rw [Nat.add_mul, Nat.mul_one]
        _ = (m * m + m) + (m + 1) := by rw [Nat.one_mul]
        _ = ((m * m + m) + m) + 1 := (Nat.add_assoc (m * m + m) m 1).symm
        _ = (m * m + (m + m)) + 1 := by rw [Nat.add_assoc (m * m) m m]
        _ = (m * m + m * 2) + 1 := by rw [← Nat.mul_two]
        _ = m * (m + 2) + 1 := by rw [← Nat.mul_add]
    calc
      d * d - 1 = (m + 1) * (m + 1) - 1 := by rw [hd_eq]
      _ = m * (m + 2) := by rw [ha, Nat.add_sub_cancel]
  rw [hsq, hd_sub] at h1
  have h2m : m + 2 = 2 * (k + 1) := by
    calc
      m + 2 = 2 * k + 2 * 1 := rfl
      _ = 2 * (k + 1) := (Nat.mul_add 2 k 1).symm
  have hlhs : k * (m * (m + 2)) = (4 * (k * k)) * (k + 1) := by
    calc
      k * (m * (m + 2)) = k * ((2 * k) * (2 * (k + 1))) := by rw [h2m]
      _ = k * (2 * (k * (2 * (k + 1)))) := by rw [Nat.mul_assoc 2 k _]
      _ = k * (2 * ((k * 2) * (k + 1))) := by rw [← Nat.mul_assoc k 2 (k + 1)]
      _ = k * (2 * ((2 * k) * (k + 1))) := by rw [Nat.mul_comm k 2]
      _ = k * ((2 * (2 * k)) * (k + 1)) := by rw [← Nat.mul_assoc 2 (2 * k) (k + 1)]
      _ = (k * (2 * (2 * k))) * (k + 1) := (Nat.mul_assoc k _ (k + 1)).symm
      _ = (k * ((2 * 2) * k)) * (k + 1) := by rw [← Nat.mul_assoc 2 2 k]
      _ = ((k * 4) * k) * (k + 1) := by rw [show (2 * 2 : Nat) = 4 from rfl, ← Nat.mul_assoc k 4 k]
      _ = (4 * (k * k)) * (k + 1) := by rw [Nat.mul_comm k 4, Nat.mul_assoc 4 k k]
  have hrhs : (2 * m) * (2 * m) = (4 * (k * k)) * 4 := by
    calc
      (2 * (2 * k)) * (2 * (2 * k)) = (4 * k) * (4 * k) := by rw [← Nat.mul_assoc 2 2 k]
      _ = 4 * (k * (4 * k)) := Nat.mul_assoc 4 k (4 * k)
      _ = 4 * ((k * 4) * k) := by rw [← Nat.mul_assoc k 4 k]
      _ = 4 * ((4 * k) * k) := by rw [Nat.mul_comm k 4]
      _ = 4 * (4 * (k * k)) := by rw [Nat.mul_assoc 4 k k]
      _ = (4 * (k * k)) * 4 := Nat.mul_comm 4 (4 * (k * k))
  rw [hlhs, hrhs] at h1
  have hpos : 0 < 4 * (k * k) := Nat.mul_pos (by decide) (Nat.mul_pos hk hk)
  have hk1 : k + 1 = 4 := Nat.eq_of_mul_eq_mul_left hpos h1
  have hk3 : k = 3 := Nat.add_right_cancel hk1
  have hd7 : d = 7 := by
    rw [hd_eq]
    dsimp [m]
    rw [hk3]
  rw [hd7] at h3
  have hb4 : b = 4 := by
    match b with
    | 0 => exact absurd h3 (by decide)
    | 1 => exact absurd h3 (by decide)
    | 2 => exact absurd h3 (by decide)
    | 3 => exact absurd h3 (by decide)
    | 4 => rfl
    | t + 5 =>
        have hpow : 32 ≤ 2 ^ (t + 5) := by
          rw [Nat.pow_add]
          have h1 : 1 * 2 ^ 5 ≤ 2 ^ t * 2 ^ 5 := Nat.mul_le_mul_right (2 ^ 5) (one_le_pow2 t)
          simpa using h1
        have hprod : 32 * 33 ≤ 2 ^ (t + 5) * (2 ^ (t + 5) + 1) :=
          Nat.mul_le_mul hpow (Nat.add_le_add_right hpow 1)
        have hdiv' : 32 * 33 / 2 ≤
            2 ^ (t + 5) * (2 ^ (t + 5) + 1) / 2 := Nat.div_le_div_right hprod
        have hdiv : 529 ≤ 2 ^ (t + 5) * (2 ^ (t + 5) + 1) / 2 + 1 := by
          norm_num at hdiv'
          omega
        rw [← h3] at hdiv
        exact absurd hdiv (by decide)
  exact ⟨hk3, hd7, hb4⟩

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem exterior_tower_at_seven :
    binom 8 0 = 1 ∧ binom 8 1 = 8 ∧ binom 8 2 = 28 ∧
    binom 8 3 = 56 ∧ 8 = 2 * 4 ∧ 28 = 4 * 7 ∧
    56 = 7 * 8 ∧ 3 * binom 8 3 = 168 := by
  decide

/-! ## Re-entry fixed-point enclosure and Wyler prefactor -/

theorem reentry_fixed_point_bracket :
    (200 * 1370360109 * 360109 < 314159265 * 314159265) ∧
    (314159266 * 314159266 < 200 * 1370360111 * 360111) := by
  decide

theorem wyler_rational_prefactor :
    (8 ^ 4 * (2 ^ 4 * 120)) * (3 ^ 7) = (2 ^ 19 * 5) * (9 ^ 4) := by
  decide

/-! ## Forced basis and deterministic observable compiler -/

structure ForcedBasis where
  k : Nat
  d : Nat
  b : Nat
  deriving DecidableEq, Repr

def derivedAxes (B : ForcedBasis) : Nat := 2 * (B.d - 1)
def derivedFrob (B : ForcedBasis) : Nat := B.d - 1
def derivedAmplify (B : ForcedBasis) : Nat := B.d + 1
def derivedRecon (B : ForcedBasis) : Nat := B.d * (B.d + 1)
def derivedStates (B : ForcedBasis) : Nat := 2 ^ B.b
def derivedBareAlpha (B : ForcedBasis) : Nat := derivedAxes B ^ 2 - B.d
def derivedFano (B : ForcedBasis) : Nat := B.k * derivedRecon B

inductive SectorOutput where
  | bareInverseCoupling (value : Nat)
  | rationalBranching (numerator denominator : Nat)
  | inverseSqrtChannel (orders radicand : Nat)
  | spectralVolumeFactor (orders sphereDim amplification fano : Nat)
  | weakMixing (numerator denominator states : Nat)
  deriving DecidableEq, Repr

inductive SectorQuery where
  | fineStructureBare
  | higgsOverElectron
  | vevOverElectron
  | higgsOverVev
  | strongCouplingMZ
  | protonOverElectron
  | weakMixingMZ
  deriving DecidableEq, Repr

def compileSector (B : ForcedBasis) : SectorQuery → SectorOutput
  | .fineStructureBare => .bareInverseCoupling (derivedBareAlpha B)
  | .higgsOverElectron => .rationalBranching B.b (B.d * derivedFrob B)
  | .vevOverElectron => .rationalBranching B.k (derivedStates B)
  | .higgsOverVev => .rationalBranching (2 * derivedStates B) (B.d * B.k ^ 2)
  | .strongCouplingMZ => .inverseSqrtChannel B.k (derivedAmplify B)
  | .protonOverElectron =>
      .spectralVolumeFactor (B.k * 2) (B.k + 2) (derivedAmplify B) (derivedFano B)
  | .weakMixingMZ => .weakMixing B.k (derivedAxes B + 1) (derivedStates B)

theorem compiler_outputs_at_forced_basis :
    let B : ForcedBasis := ⟨3, 7, 4⟩
    compileSector B .fineStructureBare = .bareInverseCoupling 137 ∧
    compileSector B .higgsOverElectron = .rationalBranching 4 42 ∧
    compileSector B .vevOverElectron = .rationalBranching 3 16 ∧
    compileSector B .higgsOverVev = .rationalBranching 32 63 ∧
    compileSector B .strongCouplingMZ = .inverseSqrtChannel 3 8 ∧
    compileSector B .protonOverElectron = .spectralVolumeFactor 6 5 8 168 ∧
    compileSector B .weakMixingMZ = .weakMixing 3 13 16 := by
  decide

theorem exterior_and_fano_values :
    Nat.choose 8 0 = 1 ∧ Nat.choose 8 1 = 8 ∧ Nat.choose 8 2 = 28 ∧
    Nat.choose 8 3 = 56 ∧ 3 * Nat.choose 8 3 = 168 ∧
    7 * 6 * 4 = 168 ∧ 7 * 6 = 2 * 21 := by
  decide

/-! ## Exact continuum definitions and analytic identities -/

noncomputable def alphaInvReentry : ℝ :=
  (137 + Real.sqrt (137 ^ 2 + 2 * Real.pi ^ 2)) / 2

theorem alphaInvReentry_fixed_point :
    alphaInvReentry = 137 + (Real.pi ^ 2 / 2) / alphaInvReentry := by
  have hpos : 0 < alphaInvReentry := by
    unfold alphaInvReentry
    positivity
  unfold alphaInvReentry
  field_simp
  have hsq : Real.sqrt (137 ^ 2 + 2 * Real.pi ^ 2) ^ 2 =
      137 ^ 2 + 2 * Real.pi ^ 2 := by
    apply Real.sq_sqrt
    positivity
  nlinarith [hsq]

noncomputable def alphaInvWyler : ℝ :=
  (8 * Real.pi ^ 4 / 9) * ((2 ^ 4 * 120 : ℝ) / Real.pi ^ 5) ^ ((1 : ℝ) / 4)

theorem alphaInvWyler_pow_four :
    alphaInvWyler ^ 4 = ((2 ^ 19 * 5 : ℝ) / 3 ^ 7) * Real.pi ^ 11 := by
  unfold alphaInvWyler
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [mul_pow]
  have hroot :
      (((2 ^ 4 * 120 : ℝ) / Real.pi ^ 5) ^ ((1 : ℝ) / 4)) ^ 4 =
        (2 ^ 4 * 120 : ℝ) / Real.pi ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hroot]
  field_simp [hpi.ne']
  ring

noncomputable def alphaInvDressed (x : ℝ) : ℝ :=
  137 + Real.pi ^ 2 / (2 * x) - Real.pi / (14 * x ^ 2) + 1 / (3 * x ^ 3)

noncomputable def alphaInvSpectralL3 (x : ℝ) : ℝ :=
  137 + Real.pi ^ 2 / (2 * x) - Real.pi / (14 * x ^ 2) + Real.pi / (30 * x ^ 3)

noncomputable def higgsFromElectron (alphaInv electronMass : ℝ) : ℝ :=
  (2 / 21 : ℝ) * alphaInv ^ 3 * electronMass

noncomputable def vevFromElectron (alphaInv electronMass : ℝ) : ℝ :=
  (3 / 16 : ℝ) * alphaInv ^ 3 * (1 - 1 / (2 * Real.pi * alphaInv)) * electronMass

noncomputable def higgsVevRatio (alphaInv : ℝ) : ℝ :=
  (32 / 63 : ℝ) * (1 + 1 / (2 * Real.pi * alphaInv))

noncomputable def higgsQuartic (alphaInv : ℝ) : ℝ :=
  (512 / 3969 : ℝ) * (1 + 1 / (2 * Real.pi * alphaInv)) ^ 2

noncomputable def alphaStrongMZ : ℝ := 1 / (3 * Real.sqrt 8)

noncomputable def weakMixingMZ (alphaInv : ℝ) : ℝ :=
  3 / 13 + 1 / (16 * alphaInv)

noncomputable def muDressed (alphaInv : ℝ) : ℝ :=
  6 * Real.pi ^ 5 *
    (1 + 1 / (alphaInv ^ 2 * Real.sqrt 8) - 1 / (168 * alphaInv ^ 3))

def rEllTree : ℚ :=
  (15 / 2 - 14 * (3 / 13) + (44 / 3) * (3 / 13) ^ 2) /
    (1 / 2 - 2 * (3 / 13) + 4 * (3 / 13) ^ 2)

theorem derived_sector_exact_ratios :
    (4 : ℚ) / 42 = 2 / 21 ∧
    (3 : ℚ) / 16 = 3 / 16 ∧
    (2 : ℚ) / 21 / (3 / 16) = 32 / 63 ∧
    (1 / 2 : ℚ) * (32 / 63) ^ 2 = 512 / 3969 ∧
    rEllTree = 1707 / 85 := by
  norm_num [rEllTree]

theorem strong_coupling_exact_forms :
    alphaStrongMZ = 1 / (3 * Real.sqrt 8) ∧
    alphaStrongMZ = 1 / Real.sqrt 72 := by
  constructor
  · rfl
  · unfold alphaStrongMZ
    have hs : Real.sqrt 72 = 3 * Real.sqrt 8 := by
      rw [show (72 : ℝ) = 9 * 8 by norm_num, Real.sqrt_mul (by norm_num)]
      norm_num
    rw [hs]

theorem horn_dressing_coefficients :
    (4 * Real.pi ^ 2) / 8 = Real.pi ^ 2 / 2 ∧
    (2 * Real.pi ^ 2) / 4 = Real.pi ^ 2 / 2 ∧
    (2 * Real.pi) / (4 * 7) = Real.pi / 14 := by
  constructor
  · ring
  constructor <;> ring

/-! ## Cross-multiplied numerical certificates for the derived sectors -/

def piLo8 : Nat := 314159265
def piHi8 : Nat := 314159266
def piLo12 : Nat := 3141592653589
def piHi12 : Nat := 3141592653590
def meNum : Nat := 51099895069
def kLo6 : Nat := 137035999
def kHi6 : Nat := 137036000
def vevNum : Nat := 24621965
def qLo9 : Nat := 2828427124
def qHi9 : Nat := 2828427125
def alphaLo9 : Nat := 137035999040
def alphaHi9 : Nat := 137035999200
def muLo9 : Nat := 1836152673394
def muHi9 : Nat := 1836152673458
def sqrt72Lo8 : Nat := 848528137
def sqrt72Hi8 : Nat := 848528138
def sqrt12Lo8 : Nat := 346410161
def sqrt12Hi8 : Nat := 346410162
def sqrt288Lo8 : Nat := 1697056274
def sqrt288Hi8 : Nat := 1697056275

def sumNineQ2 : Nat → Nat
  | 3 => 3 * (4 + 1 + 1)
  | 4 => 3 * (4 + 1 + 1 + 4)
  | 5 => 3 * (4 + 1 + 1 + 4 + 1)
  | 6 => 3 * (4 + 1 + 1 + 4 + 1 + 4)
  | _ => 0

theorem all_derived_value_certificates :
    (200 * 1370360109 * 360109 < piLo8 ^ 2 ∧
      piHi8 ^ 2 < 200 * 1370360111 * 360111) ∧
    (1400 * 1370359990 ^ 2 * 359990 + 10 ^ 15 * piLo8 <
      7 * piLo8 ^ 2 * 1370359990 ∧
      7 * piHi8 ^ 2 * 1370359991 <
      1400 * 1370359991 ^ 2 * 359991 + 10 ^ 15 * piHi8) ∧
    (12509 * 21 * 10 ^ 12 ≤ 2 * 137 ^ 3 * meNum ∧
      2 * 137 ^ 3 * meNum ≤ 12531 * 21 * 10 ^ 12) ∧
    (12509 * 21 * 10 ^ 24 ≤ 2 * 137 * kLo6 ^ 2 * meNum ∧
      2 * 137 * kHi6 ^ 2 * meNum ≤ 12531 * 21 * 10 ^ 24) ∧
    (12509 * 21 * 10 ^ 30 ≤ 2 * kLo6 ^ 3 * meNum ∧
      2 * kHi6 ^ 3 * meNum ≤ 12531 * 21 * 10 ^ 30) ∧
    (12520 * 63 * 10 ^ 3 * (2 * piHi8 * kHi6) ≤
      32 * (2 * piHi8 * kHi6 + 10 ^ 14) * vevNum ∧
      32 * (2 * piLo8 * kLo6 + 10 ^ 14) * vevNum ≤
      12522 * 63 * 10 ^ 3 * (2 * piLo8 * kLo6)) ∧
    (sumNineQ2 3 = 9 * 2 ∧ sumNineQ2 4 = 3 * 10 ∧
      sumNineQ2 5 = 3 * 11 ∧ sumNineQ2 6 = 9 * 5) ∧
    (72 * 1171 ^ 2 ≤ 10 ^ 8 ∧ 10 ^ 8 ≤ 72 * 1189 ^ 2) ∧
    (sqrt72Lo8 ^ 2 < 72 * 10 ^ 16 ∧ 72 * 10 ^ 16 < sqrt72Hi8 ^ 2) ∧
    (2083 * 85 * sqrt72Hi8 * piHi8 <
      100 * 1707 * (sqrt72Hi8 * piHi8 + 10 ^ 16) ∧
      100 * 1707 * (sqrt72Lo8 * piLo8 + 10 ^ 16) <
      2084 * 85 * sqrt72Lo8 * piLo8) ∧
    (23118 * 208 * kHi6 ≤ 3 * 16 * 10 ^ 5 * kHi6 + 13 * 10 ^ 11 ∧
      3 * 16 * 10 ^ 5 * kLo6 + 13 * 10 ^ 11 ≤ 23126 * 208 * kLo6) ∧
    (sqrt12Lo8 ^ 2 < 12 * 10 ^ 16 ∧ 12 * 10 ^ 16 < sqrt12Hi8 ^ 2) ∧
    (sqrt288Lo8 ^ 2 < 288 * 10 ^ 16 ∧ 288 * 10 ^ 16 < sqrt288Hi8 ^ 2) ∧
    (172016 * 6 * 10 ^ 18 ≤ 11 * muLo9 * meNum ∧
      11 * muHi9 * meNum ≤ 172017 * 6 * 10 ^ 18) := by
  decide

theorem dressed_proton_electron_window :
    (muLo9 * 168 * 10 ^ 51 * alphaHi9 ^ 2 * qHi9 * alphaLo9 ^ 3 +
        6 * piLo12 ^ 5 * 10 ^ 27 * alphaHi9 ^ 2 * qHi9 ≤
      6 * piLo12 ^ 5 * (168 * alphaHi9 ^ 2 * qHi9 * alphaLo9 ^ 3 +
        168 * 10 ^ 27 * alphaLo9 ^ 3)) ∧
    (6 * piHi12 ^ 5 * (168 * alphaLo9 ^ 2 * qLo9 * alphaHi9 ^ 3 +
        168 * 10 ^ 27 * alphaHi9 ^ 3) ≤
      muHi9 * 168 * 10 ^ 51 * alphaLo9 ^ 2 * qLo9 * alphaHi9 ^ 3 +
        6 * piHi12 ^ 5 * 10 ^ 27 * alphaLo9 ^ 2 * qLo9) := by
  decide

def loopStepHDLo (xLo xHi : Nat) : Nat :=
  137 * 10 ^ 12 + piLo12 ^ 2 / (2 * xHi) +
    (piLo12 * 10 ^ 36) / (30 * xHi ^ 3) -
    (piHi12 * 10 ^ 24 + 14 * xLo ^ 2 - 1) / (14 * xLo ^ 2)

def loopStepHDHi (xLo xHi : Nat) : Nat :=
  137 * 10 ^ 12 + (piHi12 ^ 2 + 2 * xLo - 1) / (2 * xLo) +
    (piHi12 * 10 ^ 36 + 30 * xLo ^ 3 - 1) / (30 * xLo ^ 3) -
    (piLo12 * 10 ^ 24) / (14 * xHi ^ 2)

def runHD : Nat → Nat × Nat → Nat × Nat
  | 0, b => b
  | n + 1, b =>
      let next := runHD n b
      (loopStepHDLo next.1 next.2, loopStepHDHi next.1 next.2)

def boxHDLo : Nat := 137035999082000
def boxHDHi : Nat := 137035999083000

theorem spectral_l3_codata_certificates :
    let b4 := runHD 4 (137 * 10 ^ 12, 137 * 10 ^ 12)
    (boxHDLo ≤ b4.1 ∧ b4.2 ≤ boxHDHi) ∧
    (boxHDLo ≤ loopStepHDLo boxHDLo boxHDHi ∧
      loopStepHDHi boxHDLo boxHDHi ≤ boxHDHi) ∧
    (loopStepHDHi boxHDLo boxHDHi - loopStepHDLo boxHDLo boxHDHi ≤ 10) ∧
    (137035999063000 ≤ boxHDLo ∧ boxHDHi ≤ 137035999105000) ∧
    (alphaLo9 * 1000 ≤ boxHDLo ∧ boxHDHi ≤ alphaHi9 * 1000) := by
  decide

theorem alphaInvReentry_real_bounds :
    (1370360109 : ℝ) / 10 ^ 7 < alphaInvReentry ∧
    alphaInvReentry < (1370360111 : ℝ) / 10 ^ 7 := by
  have hlo := Real.pi_gt_d6
  have hhi := Real.pi_lt_d6
  unfold alphaInvReentry
  constructor
  · have h1 : ((1370720218 : ℝ) / 10 ^ 7) ^ 2 <
        137 ^ 2 + 2 * Real.pi ^ 2 := by nlinarith
    linarith [Real.lt_sqrt_of_sq_lt h1]
  · have h1 : 137 ^ 2 + 2 * Real.pi ^ 2 <
        ((1370720222 : ℝ) / 10 ^ 7) ^ 2 := by nlinarith
    linarith [(Real.sqrt_lt' (by norm_num)).mpr h1]

theorem alphaInvWyler_real_bounds :
    (13703600 : ℝ) / 10 ^ 5 < alphaInvWyler ∧
    alphaInvWyler < (13703613 : ℝ) / 10 ^ 5 := by
  have hlo := Real.pi_gt_d6
  have hhi := Real.pi_lt_d6
  have hw_pos : 0 < alphaInvWyler := by
    unfold alphaInvWyler
    positivity
  have h11_lo : (3.141592 : ℝ) ^ 11 < Real.pi ^ 11 :=
    pow_lt_pow_left₀ hlo (by norm_num) (by norm_num)
  have h11_hi : Real.pi ^ 11 < (3.141593 : ℝ) ^ 11 :=
    pow_lt_pow_left₀ hhi Real.pi_pos.le (by norm_num)
  constructor
  · have hlt : ((13703600 : ℝ) / 10 ^ 5) ^ 4 < alphaInvWyler ^ 4 := by
      rw [alphaInvWyler_pow_four]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 4 hw_pos.le hlt
  · have hlt : alphaInvWyler ^ 4 < ((13703613 : ℝ) / 10 ^ 5) ^ 4 := by
      rw [alphaInvWyler_pow_four]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hlt

/-! ## Append-only Prima Logica walk and coupled winding record -/

namespace Sixteen3

def void : Sixteen3 := ⟨false, false, false, false⟩
def total : Sixteen3 := ⟨true, true, true, true⟩

def joinI (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN || y.hasN, x.hasT || y.hasT, x.hasF || y.hasF, x.hasB || y.hasB⟩

def leI (x y : Sixteen3) : Bool :=
  (!x.hasN || y.hasN) && (!x.hasT || y.hasT) &&
    (!x.hasF || y.hasF) && (!x.hasB || y.hasB)

def wind (x : Sixteen3) : Sixteen3 :=
  if x.hasN = false then joinI x ⟨true, false, false, false⟩
  else if x.hasT = false then joinI x ⟨false, true, false, false⟩
  else if x.hasF = false then joinI x ⟨false, false, true, false⟩
  else if x.hasB = false then joinI x ⟨false, false, false, true⟩
  else x

theorem wind_information_monotone (x : Sixteen3) : leI x (wind x) = true := by
  cases x with
  | mk n t f b => cases n <;> cases t <;> cases f <;> cases b <;> decide

theorem wind_four_to_total (x : Sixteen3) :
    wind (wind (wind (wind x))) = total := by
  cases x with
  | mk n t f b => cases n <;> cases t <;> cases f <;> cases b <;> rfl

end Sixteen3

inductive WindingPhase | p00 | p10 | p01 | p11 deriving DecidableEq, Repr

def nextPhase : WindingPhase → WindingPhase
  | .p00 => .p10
  | .p10 => .p01
  | .p01 => .p11
  | .p11 => .p00

def completesWinding : WindingPhase → Bool
  | .p00 | .p10 | .p01 => false
  | .p11 => true

structure WindingState where
  phase : WindingPhase
  completed : Nat
  deriving DecidableEq, Repr

def windingStep (w : WindingState) : WindingState :=
  ⟨nextPhase w.phase, w.completed + if completesWinding w.phase then 1 else 0⟩

inductive Prefix {α : Type} : List α → List α → Prop where
  | nil (ys : List α) : Prefix [] ys
  | cons (x : α) {xs ys : List α} : Prefix xs ys → Prefix (x :: xs) (x :: ys)

theorem prefix_append_one {α : Type} (xs : List α) (a : α) :
    Prefix xs (xs ++ [a]) := by
  induction xs with
  | nil => exact Prefix.nil _
  | cons x xs ih => exact Prefix.cons x ih

structure AppendFrame where
  phase : WindingPhase
  source : Sixteen3
  split : Sixteen3 × Sixteen3 × Sixteen3
  deriving DecidableEq, Repr

def appendFrame (phase : WindingPhase) (x : Sixteen3) : AppendFrame :=
  ⟨phase, x, Sixteen3.delta x⟩

theorem append_frame_reassembles (phase : WindingPhase) (x : Sixteen3) :
    Sixteen3.mu (appendFrame phase x).split = x := Sixteen3.mu_delta_id x

structure AppendProcessState where
  carrier : Sixteen3
  winding : WindingState
  history : List AppendFrame
  deriving DecidableEq, Repr

def appendAdvance (p : AppendProcessState) : AppendProcessState :=
  ⟨Sixteen3.wind p.carrier, windingStep p.winding,
    p.history ++ [appendFrame p.winding.phase p.carrier]⟩

def appendRun : Nat → AppendProcessState → AppendProcessState
  | 0, p => p
  | n + 1, p => appendAdvance (appendRun n p)

def appendStart : AppendProcessState :=
  ⟨Sixteen3.void, ⟨.p00, 0⟩, []⟩

theorem append_run_four_values :
    (appendRun 4 appendStart).carrier = Sixteen3.total ∧
    (appendRun 4 appendStart).winding = ⟨.p00, 1⟩ ∧
    (appendRun 4 appendStart).history.length = 4 := by
  decide

/-! ## Exact Machin enclosure and finite Picard certificates -/

def D5 : Nat := 14549535 * 5 ^ 21
def D239 : Nat := 315 * 239 ^ 9

def sumPos5 : Nat :=
  D5 / (1 * 5 ^ 1) + D5 / (5 * 5 ^ 5) + D5 / (9 * 5 ^ 9) +
    D5 / (13 * 5 ^ 13) + D5 / (17 * 5 ^ 17)
def sumNeg5 : Nat :=
  D5 / (3 * 5 ^ 3) + D5 / (7 * 5 ^ 7) + D5 / (11 * 5 ^ 11) +
    D5 / (15 * 5 ^ 15) + D5 / (19 * 5 ^ 19)
def rem5 : Nat := D5 / (21 * 5 ^ 21)
def sumPos239 : Nat := D239 / (1 * 239 ^ 1) + D239 / (5 * 239 ^ 5)
def sumNeg239 : Nat := D239 / (3 * 239 ^ 3) + D239 / (7 * 239 ^ 7)
def rem239 : Nat := D239 / (9 * 239 ^ 9)

theorem machin_pi_12digit_bounds :
    (piLo12 * D5 * D239 + 10 ^ 12 *
      (16 * sumNeg5 * D239 + 4 * (sumPos239 + rem239) * D5) <
      10 ^ 12 * (16 * sumPos5 * D239 + 4 * sumNeg239 * D5)) ∧
    (10 ^ 12 * (16 * (sumPos5 + rem5) * D239 + 4 * sumNeg239 * D5) <
      piHi12 * D5 * D239 + 10 ^ 12 *
        (16 * sumNeg5 * D239 + 4 * sumPos239 * D5)) := by
  decide

theorem machin_pi_div_four :
    4 * Real.arctan (1 / 5 : ℝ) - Real.arctan (1 / 239 : ℝ) = Real.pi / 4 := by
  have h1 : Real.arctan (1 / 5 : ℝ) + Real.arctan (1 / 5 : ℝ) =
      Real.arctan (5 / 12 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]
    norm_num
  have h2 : Real.arctan (5 / 12 : ℝ) + Real.arctan (5 / 12 : ℝ) =
      Real.arctan (120 / 119 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]
    norm_num
  have h4 : 4 * Real.arctan (1 / 5 : ℝ) = Real.arctan (120 / 119 : ℝ) := by
    linarith
  have hsub : Real.arctan (120 / 119 : ℝ) - Real.arctan (1 / 239 : ℝ) = Real.arctan 1 := by
    rw [sub_eq_add_neg, ← Real.arctan_neg, Real.arctan_add (by norm_num)]
    norm_num
  rw [h4, hsub, Real.arctan_one]

def loopStepLo (xLo xHi : Nat) : Nat :=
  137 * 10 ^ 12 + piLo12 ^ 2 / (2 * xHi) + 10 ^ 48 / (3 * xHi ^ 3) -
    (piHi12 * 10 ^ 24 + 14 * xLo ^ 2 - 1) / (14 * xLo ^ 2)

def loopStepHi (xLo xHi : Nat) : Nat :=
  137 * 10 ^ 12 + (piHi12 ^ 2 + 2 * xLo - 1) / (2 * xLo) +
    (10 ^ 48 + 3 * xLo ^ 3 - 1) / (3 * xLo ^ 3) -
    (piLo12 * 10 ^ 24) / (14 * xHi ^ 2)

def loopRun : Nat → Nat × Nat → Nat × Nat
  | 0, box => box
  | n + 1, box =>
      let prev := loopRun n box
      (loopStepLo prev.1 prev.2, loopStepHi prev.1 prev.2)

def loopBoxLo : Nat := 137035999171000
def loopBoxHi : Nat := 137035999172000

theorem append_coupled_four_step_certificate :
    let x4 := loopRun 4 (137 * 10 ^ 12, 137 * 10 ^ 12)
    (loopBoxLo ≤ x4.1 ∧ x4.2 ≤ loopBoxHi) ∧
    (loopBoxLo ≤ loopStepLo loopBoxLo loopBoxHi ∧
      loopStepHi loopBoxLo loopBoxHi ≤ loopBoxHi) ∧
    loopStepHi loopBoxLo loopBoxHi - loopStepLo loopBoxLo loopBoxHi ≤ 10 ∧
    (137035999156000 ≤ loopBoxLo ∧ loopBoxHi ≤ 137035999198000) := by
  decide

/-! ## Horn torus, embedded Bloch sphere, and spinor identities -/

def onHornTorusMeridian (r R z : ℤ) : Prop :=
  (R - r) * (R - r) + z * z = r * r

def onBlochSphereMeridian (r R z : ℤ) : Prop :=
  R * R + z * z = r * r

def onBlochSphere3D (r x y z : ℤ) : Prop :=
  x * x + y * y + z * z = r * r

theorem belnap_states_on_bloch_sphere (r : ℤ) :
    onBlochSphere3D r 0 0 r ∧ onBlochSphere3D r 0 0 (-r) ∧
    onBlochSphere3D r r 0 0 ∧ onBlochSphere3D r (-r) 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold onBlochSphere3D <;> ring

theorem pinch_point_on_horn_torus (r : ℤ) :
    onHornTorusMeridian r 0 0 := by
  unfold onHornTorusMeridian
  ring

theorem horn_sphere_intersection (r R z : ℤ) (hr : r ≠ 0)
    (hT : onHornTorusMeridian r R z)
    (hS : onBlochSphereMeridian r R z) :
    2 * R = r ∧ 4 * (z * z) = 3 * (r * r) := by
  change (R - r) * (R - r) + z * z = r * r at hT
  change R * R + z * z = r * r at hS
  have hprod : r * (r - 2 * R) = 0 := by nlinarith [hT, hS]
  have hlin : r - 2 * R = 0 := (mul_eq_zero.mp hprod).resolve_left hr
  constructor <;> nlinarith [hlin, hS]

noncomputable def hornSurfaceArea (r : ℝ) : ℝ := 4 * Real.pi ^ 2 * r ^ 2
noncomputable def hornEnclosedVolume (r : ℝ) : ℝ := 2 * Real.pi ^ 2 * r ^ 3
noncomputable def blochEquatorCircumference (r : ℝ) : ℝ := 2 * Real.pi * r

theorem horn_geometric_dressing_values :
    hornSurfaceArea 1 / 8 = Real.pi ^ 2 / 2 ∧
    hornEnclosedVolume 1 / 4 = Real.pi ^ 2 / 2 ∧
    blochEquatorCircumference 1 / (4 * 7) = Real.pi / 14 := by
  unfold hornSurfaceArea hornEnclosedVolume blochEquatorCircumference
  constructor
  · ring
  constructor <;> ring

theorem horn_weierstrass_spinor_identity (r t : ℤ) :
    let D := 1 + t * t
    let Rnum := 2 * r
    let znum := 2 * r * t
    ((Rnum - r * D) * (Rnum - r * D) + znum * znum = (r * D) * (r * D)) ∧
    (Rnum * Rnum + znum * znum = 4 * (r * r) * D) ∧
    Rnum * t = znum := by
  dsimp
  refine ⟨by ring, ?_⟩
  exact ⟨by ring, by ring⟩

theorem lichnerowicz_algebraic_coefficients :
    (6 * (-1 : ℤ) + 4 = -2) ∧
    (180 - 30 * 2 = 2 * 60) ∧
    (60 * (-4 : ℤ) + 180 + 30 * (-2) + 16 * (5 - 1 + 2) = -24) := by
  decide

/-! ## Rank-escalation program and Higgs-channel evaluation -/

inductive EscalationOpcode where
  | VINIT | TANCH | AFWD | AREV | CLINK | IMSCRIB
  | FSPLIT | FFUSE | EVALT | EVALF | EVALI | IFIX
  deriving DecidableEq, Repr

open EscalationOpcode in
def rankEscalationProgram : List EscalationOpcode :=
  [VINIT, FSPLIT, EVALT, AFWD, CLINK, IMSCRIB, IFIX,
   CLINK, IFIX, CLINK, IFIX, AREV, EVALF, FFUSE, EVALI, TANCH]

def countEscalationOpcode (op : EscalationOpcode) (program : List EscalationOpcode) : Nat :=
  (program.filter (· == op)).length

theorem rank_escalation_counts :
    rankEscalationProgram.length = 16 ∧
    countEscalationOpcode .CLINK rankEscalationProgram = 3 ∧
    countEscalationOpcode .IFIX rankEscalationProgram = 3 ∧
    countEscalationOpcode .FSPLIT rankEscalationProgram = 1 ∧
    countEscalationOpcode .FFUSE rankEscalationProgram = 1 ∧
    countEscalationOpcode .EVALT rankEscalationProgram = 1 ∧
    countEscalationOpcode .AREV rankEscalationProgram = 1 ∧
    countEscalationOpcode .EVALF rankEscalationProgram = 1 ∧
    countEscalationOpcode .IMSCRIB rankEscalationProgram = 1 := by
  decide

theorem higgs_prefactor_and_quartic_values :
    (4 : ℚ) / 42 = 2 / 21 ∧
    (2 : ℚ) / 21 / (3 / 16) = 32 / 63 ∧
    (1 / 2 : ℚ) * (32 / 63) ^ 2 = 512 / 3969 ∧
    (2 * 16 ^ 2 : ℚ) / (49 * 3 ^ 4) = 512 / 3969 := by
  norm_num

theorem higgs_regime_windows :
    (12509 * 21 * 10 ^ 12 ≤ 2 * 137 ^ 3 * meNum ∧
      2 * 137 ^ 3 * meNum ≤ 12531 * 21 * 10 ^ 12) ∧
    (12509 * 21 * 10 ^ 24 ≤ 2 * 137 * kLo6 ^ 2 * meNum ∧
      2 * 137 * kHi6 ^ 2 * meNum ≤ 12531 * 21 * 10 ^ 24) ∧
    (12509 * 21 * 10 ^ 30 ≤ 2 * kLo6 ^ 3 * meNum ∧
      2 * kHi6 ^ 3 * meNum ≤ 12531 * 21 * 10 ^ 30) := by
  decide

/-! ## Direct horn-torus and spectral-volume integral derivations -/

open Real intervalIntegral

noncomputable def hornAreaIntegral (r : ℝ) : ℝ :=
  ∫ _u in (0 : ℝ)..(2 * Real.pi),
    ∫ v in (-Real.pi)..Real.pi, r ^ 2 * (1 + Real.cos v)

theorem hornAreaIntegral_eq (r : ℝ) :
    hornAreaIntegral r = 4 * Real.pi ^ 2 * r ^ 2 := by
  unfold hornAreaIntegral
  have hconst : IntervalIntegrable (fun _ : ℝ => (1 : ℝ))
      MeasureTheory.volume (-Real.pi) Real.pi :=
    _root_.intervalIntegrable_const
  have hcos : IntervalIntegrable Real.cos MeasureTheory.volume (-Real.pi) Real.pi :=
    Real.continuous_cos.intervalIntegrable _ _
  have hinner :
      ∫ v in (-Real.pi)..Real.pi, r ^ 2 * (1 + Real.cos v) = 2 * Real.pi * r ^ 2 := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hconst hcos]
    rw [intervalIntegral.integral_const, integral_cos]
    simp only [smul_eq_mul, mul_one, Real.sin_pi, Real.sin_neg]
    ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

noncomputable def hornVolumeIntegral (r : ℝ) : ℝ :=
  ∫ _u in (0 : ℝ)..(2 * Real.pi),
    ∫ ρ in (0 : ℝ)..r,
      ∫ φ in (-Real.pi)..Real.pi, ρ * (r + ρ * Real.cos φ)

theorem hornVolumeIntegral_eq (r : ℝ) :
    hornVolumeIntegral r = 2 * Real.pi ^ 2 * r ^ 3 := by
  unfold hornVolumeIntegral
  have hphi : ∀ ρ : ℝ,
      ∫ φ in (-Real.pi)..Real.pi, ρ * (r + ρ * Real.cos φ) =
        2 * Real.pi * r * ρ := by
    intro ρ
    have hc : IntervalIntegrable (fun _ : ℝ => (r : ℝ))
        MeasureTheory.volume (-Real.pi) Real.pi := _root_.intervalIntegrable_const
    have hcos : IntervalIntegrable (fun φ : ℝ => ρ * Real.cos φ)
        MeasureTheory.volume (-Real.pi) Real.pi :=
      (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hc hcos]
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_cos]
    simp only [smul_eq_mul, Real.sin_pi, Real.sin_neg]
    ring
  simp_rw [hphi]
  have hrho : ∫ ρ in (0 : ℝ)..r, 2 * Real.pi * r * ρ = Real.pi * r ^ 3 := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  simp_rw [hrho]
  rw [intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

noncomputable def volBallEven : ℕ → ℝ
  | 0 => 1
  | k + 1 => (2 * Real.pi / (2 * k + 2)) * volBallEven k

noncomputable def volSphereOdd (k : ℕ) : ℝ := (2 * k : ℝ) * volBallEven k

theorem volBallEven_closed (k : ℕ) :
    volBallEven k = Real.pi ^ k / (Nat.factorial k : ℝ) := by
  induction k with
  | zero => simp [volBallEven]
  | succ k ih =>
      simp only [volBallEven, ih, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_succ, pow_succ]
      have hfac : (Nat.factorial k : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hfac, hk]

theorem horn_and_spectral_volume_values :
    volBallEven 2 = Real.pi ^ 2 / 2 ∧
    volSphereOdd 3 = Real.pi ^ 3 ∧
    volSphereOdd 5 = Real.pi ^ 5 / 12 ∧
    volBallEven 5 = Real.pi ^ 5 / 120 ∧
    3 * hornVolumeIntegral 1 * volSphereOdd 3 = 6 * Real.pi ^ 5 := by
  have h2 := volBallEven_closed 2
  have h3 := volBallEven_closed 3
  have h5 := volBallEven_closed 5
  have h3' : volBallEven 3 = Real.pi ^ 3 / 6 := by simpa using h3
  have h5' : volBallEven 5 = Real.pi ^ 5 / 120 := by simpa using h5
  have hvol := hornVolumeIntegral_eq 1
  constructor
  · simpa using h2
  constructor
  · unfold volSphereOdd
    rw [h3']
    ring
  constructor
  · unfold volSphereOdd
    rw [h5']
    ring
  constructor
  · exact h5'
  · rw [hvol]
    unfold volSphereOdd
    rw [h3']
    norm_num
    ring

noncomputable def hornF (v : ℝ) : ℝ := 1 + Real.cos v
noncomputable def hornScalarCurv (v : ℝ) : ℝ := 2 * Real.cos v / hornF v

theorem horn_a0_regularized (v0 : ℝ) :
    (1 / (4 * Real.pi)) *
      (∫ _u in (0 : ℝ)..(2 * Real.pi), ∫ v in (-v0)..v0, (2 : ℝ) * hornF v) =
    2 * (v0 + Real.sin v0) := by
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) MeasureTheory.volume (-v0) v0 :=
    _root_.intervalIntegrable_const
  have hcos : IntervalIntegrable Real.cos MeasureTheory.volume (-v0) v0 :=
    Real.continuous_cos.intervalIntegrable _ _
  have hinner : ∫ v in (-v0)..v0, (2 : ℝ) * hornF v = 4 * (v0 + Real.sin v0) := by
    unfold hornF
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hc hcos]
    rw [intervalIntegral.integral_const, integral_cos, Real.sin_neg]
    simp only [smul_eq_mul, mul_one]
    ring
  simp_rw [hinner, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

theorem horn_a2_regularized (v0 : ℝ) (hv0 : 0 ≤ v0) (hvpi : v0 < Real.pi) :
    -(1 / (48 * Real.pi)) *
      (∫ _u in (0 : ℝ)..(2 * Real.pi),
        ∫ v in (-v0)..v0, (2 : ℝ) * hornScalarCurv v * hornF v) =
    -(1 / 3 : ℝ) * Real.sin v0 := by
  have hcongr : ∀ v ∈ Set.uIcc (-v0) v0,
      (2 : ℝ) * hornScalarCurv v * hornF v = 4 * Real.cos v := by
    intro v hv
    rw [Set.uIcc_of_le (by linarith)] at hv
    have hav : |v| ≤ v0 := abs_le.mpr ⟨hv.1, hv.2⟩
    have hcos : 0 < Real.cos (v / 2) := by
      apply Real.cos_pos_of_mem_Ioo
      have hh := abs_lt.mp (lt_of_le_of_lt hav hvpi)
      constructor <;> linarith
    have hf : 0 < hornF v := by
      unfold hornF
      have h2 := Real.cos_two_mul (v / 2)
      rw [show 2 * (v / 2) = v by ring] at h2
      nlinarith [Real.sin_sq_add_cos_sq (v / 2)]
    unfold hornScalarCurv
    field_simp [hf.ne']
    ring
  have hinner : ∫ v in (-v0)..v0, (2 : ℝ) * hornScalarCurv v * hornF v =
      8 * Real.sin v0 := by
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
      integral_cos, Real.sin_neg]
    ring
  simp_rw [hinner, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

theorem horn_R_sq_integral (v0 : ℝ) (hv0 : 0 ≤ v0) (hvpi : v0 < Real.pi) :
    (∫ _u in (0 : ℝ)..(2 * Real.pi),
      ∫ v in (-v0)..v0, hornScalarCurv v ^ 2 * hornF v) =
    16 * Real.pi * (Real.tan (v0 / 2) + Real.sin v0 - v0) := by
  have hcosPos : ∀ v ∈ Set.uIcc (-v0) v0, 0 < Real.cos (v / 2) := by
    intro v hv
    rw [Set.uIcc_of_le (by linarith)] at hv
    apply Real.cos_pos_of_mem_Ioo
    constructor <;> linarith [hv.1, hv.2]
  have hfPos : ∀ v ∈ Set.uIcc (-v0) v0, 0 < hornF v := by
    intro v hv
    have hc := hcosPos v hv
    unfold hornF
    have h2 := Real.cos_two_mul (v / 2)
    rw [show 2 * (v / 2) = v by ring] at h2
    nlinarith [Real.sin_sq_add_cos_sq (v / 2)]
  have hderiv : ∀ v ∈ Set.uIcc (-v0) v0,
      HasDerivAt (fun t => Real.tan (t / 2) + Real.sin t - t)
        (Real.cos v ^ 2 / hornF v) v := by
    intro v hv
    have hc := (hcosPos v hv).ne'
    have hf := (hfPos v hv).ne'
    have htan : HasDerivAt (fun t => Real.tan (t / 2)) (1 / hornF v) v := by
      have hcomp := (Real.hasDerivAt_tan hc).comp v ((hasDerivAt_id v).div_const 2)
      refine hcomp.congr_deriv ?_
      unfold hornF
      have h2 := Real.cos_two_mul (v / 2)
      rw [show 2 * (v / 2) = v by ring] at h2
      have hf2 : 1 + Real.cos v = 2 * Real.cos (v / 2) ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq (v / 2)]
      rw [hf2]
      field_simp [hc]
    have htot := (htan.add (Real.hasDerivAt_sin v)).sub (hasDerivAt_id v)
    refine htot.congr_deriv ?_
    field_simp [hf]
    unfold hornF
    ring
  have hint : IntervalIntegrable (fun v => Real.cos v ^ 2 / hornF v)
      MeasureTheory.volume (-v0) v0 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div (Real.continuous_cos.pow 2).continuousOn
    · unfold hornF
      exact (continuous_const.add Real.continuous_cos).continuousOn
    · intro v hv
      exact (hfPos v hv).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hcongr : ∀ v ∈ Set.uIcc (-v0) v0,
      hornScalarCurv v ^ 2 * hornF v = 4 * (Real.cos v ^ 2 / hornF v) := by
    intro v hv
    have hf := (hfPos v hv).ne'
    unfold hornScalarCurv
    field_simp [hf]
    ring
  have hinner : ∫ v in (-v0)..v0, hornScalarCurv v ^ 2 * hornF v =
      8 * (Real.tan (v0 / 2) + Real.sin v0 - v0) := by
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul, hftc]
    rw [show -v0 / 2 = -(v0 / 2) by ring, Real.tan_neg, Real.sin_neg]
    ring
  simp_rw [hinner, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-! ## CODATA-era values and loop-order residuals -/

def codata2014 : ℚ := 137035999139 / 10 ^ 9
def codata2018 : ℚ := 137035999084 / 10 ^ 9
def codata2022 : ℚ := 137035999177 / 10 ^ 9
def alphaBareValue : ℚ := 137
def alphaTwoLoopValue : ℚ := 137035999042 / 10 ^ 9
def alphaThreeLoopValue : ℚ := 137035999172 / 10 ^ 9
def alphaSpectralL3Value : ℚ := 137035999082630 / 10 ^ 12

theorem codata_and_loop_residual_values :
    codata2014 = 137035999139 / 10 ^ 9 ∧
    codata2018 = 137035999084 / 10 ^ 9 ∧
    codata2022 = 137035999177 / 10 ^ 9 ∧
    codata2014 < codata2022 ∧ codata2018 < codata2022 ∧
    alphaBareValue - codata2022 = -(35999177 : ℚ) / 10 ^ 9 ∧
    alphaTwoLoopValue - codata2022 = -(135 : ℚ) / 10 ^ 9 ∧
    alphaThreeLoopValue - codata2022 = -(5 : ℚ) / 10 ^ 9 ∧
    alphaSpectralL3Value - codata2022 = -(94370 : ℚ) / 10 ^ 12 := by
  norm_num [codata2014, codata2018, codata2022, alphaBareValue,
    alphaTwoLoopValue, alphaThreeLoopValue, alphaSpectralL3Value]

noncomputable def alphaInvProjection : ℝ := 137 / Real.cos (Real.pi / 137)

noncomputable def alphaInvOneLoop (alphaInv : ℝ) : ℝ :=
  137 + (Real.pi ^ 2 / 2) / alphaInv

noncomputable def alphaInvTwoLoop (alphaInv : ℝ) : ℝ :=
  alphaInvOneLoop alphaInv - Real.pi / (14 * alphaInv ^ 2)

noncomputable def alphaInvThreeLoop (alphaInv : ℝ) : ℝ :=
  alphaInvTwoLoop alphaInv + 1 / (3 * alphaInv ^ 3)

theorem electroweak_rg_integer_decomposition :
    2 ^ 7 = 128 ∧ 3 ^ 2 = 9 ∧ 2 ^ 7 + 3 ^ 2 = 137 := by
  decide

/-! ## Spectral-action L3 channel and internal CP6 curvature -/

theorem cp6_a4_over_a0_exact :
    (4 * 6 * 7 = 168) ∧
    (14 * 14 * 12 = 2352) ∧
    (32 * 6 * 7 = 1344) ∧
    (5 * 168^2 + 60 * 168 * (-42 : Int) + 180 * (-42 : Int)^2 -
      (7 * 1344 / 4 + 2 * 2352) = 168^2) ∧
    (168^2 * 5 = 392 * 360) := by
  decide

theorem pi_12digit_real_bounds :
    (3141592653589 : ℝ) / 10^12 < Real.pi ∧
    Real.pi < (3141592653590 : ℝ) / 10^12 := by
  constructor
  · exact lt_trans (by norm_num : (3141592653589 : ℝ) / 10^12 < 3.14159265358979323846)
      Real.pi_gt_d20
  · exact lt_trans Real.pi_lt_d20
      (by norm_num : (3.14159265358979323847 : ℝ) < 3141592653590 / 10^12)

noncomputable def loopMapHD (x : ℝ) : ℝ :=
  137 + Real.pi ^ 2 / (2 * x) - Real.pi / (14 * x ^ 2) + Real.pi / (30 * x ^ 3)

theorem loopMapHD_maps_unit_interval (x : ℝ) (hx : x ∈ Set.Icc (137 : ℝ) 138) :
    loopMapHD x ∈ Set.Icc (137 : ℝ) 138 := by
  have hx1 : (137 : ℝ) ≤ x := hx.1
  have hx2 : x ≤ 138 := hx.2
  have hpi1 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : Real.pi < 4 := Real.pi_lt_four
  have ht1lo : 9 / (2 * 138 : ℝ) ≤ Real.pi ^ 2 / (2 * x) := by
    have hs : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    gcongr
  have ht1hi : Real.pi ^ 2 / (2 * x) ≤ 16 / (2 * 137 : ℝ) := by
    have hs : Real.pi ^ 2 ≤ 16 := by nlinarith
    gcongr
  have ht2hi : Real.pi / (14 * x ^ 2) ≤ 4 / (14 * 137 ^ 2 : ℝ) := by gcongr
  have ht3lo : (0 : ℝ) ≤ Real.pi / (30 * x ^ 3) := by positivity
  have ht3hi : Real.pi / (30 * x ^ 3) ≤ 4 / (30 * 137 ^ 3 : ℝ) := by gcongr
  have ht2lo : 0 ≤ Real.pi / (14 * x ^ 2) := by positivity
  unfold loopMapHD
  constructor
  · nlinarith
  · have hdrop : 0 ≤ Real.pi / (14 * x ^ 2) := ht2lo
    nlinarith

theorem loopMapHD_has_fixed_point :
    ∃ x ∈ Set.Icc (137 : ℝ) 138, loopMapHD x = x := by
  have hcont : ContinuousOn loopMapHD (Set.Icc (137 : ℝ) 138) := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    unfold loopMapHD
    fun_prop (disch := positivity)
  have h137 := loopMapHD_maps_unit_interval 137 ⟨le_rfl, by norm_num⟩
  have h138 := loopMapHD_maps_unit_interval 138 ⟨by norm_num, le_rfl⟩
  let g : ℝ → ℝ := fun x => loopMapHD x - x
  have hgcont : ContinuousOn g (Set.Icc (137 : ℝ) 138) := hcont.sub continuousOn_id
  have hzero : (0 : ℝ) ∈ Set.Icc (g 138) (g 137) :=
    ⟨by dsimp [g]; linarith [h138.2], by dsimp [g]; linarith [h137.1]⟩
  obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc' (by norm_num : (137 : ℝ) ≤ 138)
    hgcont hzero
  exact ⟨x, hx, sub_eq_zero.mp hgx⟩

theorem loopMapHD_lipschitz (x y : ℝ)
    (hx : x ∈ Set.Icc (137 : ℝ) 138) (hy : y ∈ Set.Icc (137 : ℝ) 138) :
    |loopMapHD y - loopMapHD x| ≤ (1 / 1000 : ℝ) * |y - x| := by
  have hdiff : loopMapHD y - loopMapHD x =
      (x - y) * (Real.pi ^ 2 / (2 * y * x) -
        Real.pi * (y + x) / (14 * y ^ 2 * x ^ 2) +
        Real.pi * (y ^ 2 + y * x + x ^ 2) / (30 * y ^ 3 * x ^ 3)) := by
    unfold loopMapHD
    field_simp [show y ≠ 0 by linarith [hy.1], show x ≠ 0 by linarith [hx.1]]
    ring
  have hb1 : Real.pi ^ 2 / (2 * y * x) ≤ 16 / (2 * 137 * 137 : ℝ) := by
    have hp : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    have hy1 := hy.1
    have hx1 := hx.1
    gcongr
  have hb2 : Real.pi * (y + x) / (14 * y ^ 2 * x ^ 2) ≤
      4 * 276 / (14 * 137 ^ 2 * 137 ^ 2 : ℝ) := by
    have hx1 := hx.1
    have hy1 := hy.1
    have hsum : y + x ≤ 276 := by linarith [hx.2, hy.2]
    have hpi : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
    gcongr
  have hb3 : Real.pi * (y ^ 2 + y * x + x ^ 2) / (30 * y ^ 3 * x ^ 3) ≤
      4 * (3 * 138 ^ 2) / (30 * 137 ^ 3 * 137 ^ 3 : ℝ) := by
    have hx1 := hx.1
    have hy1 := hy.1
    have hsum : y ^ 2 + y * x + x ^ 2 ≤ 3 * 138 ^ 2 := by nlinarith [hx.2, hy.2]
    have hpi : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
    gcongr
  have hA0 : 0 ≤ Real.pi ^ 2 / (2 * y * x) := by
    have hx1 := hx.1
    have hy1 := hy.1
    positivity
  have hB0 : 0 ≤ Real.pi * (y + x) / (14 * y ^ 2 * x ^ 2) := by
    have hx1 := hx.1
    have hy1 := hy.1
    positivity
  have hC0 : 0 ≤ Real.pi * (y ^ 2 + y * x + x ^ 2) / (30 * y ^ 3 * x ^ 3) := by
    have hx1 := hx.1
    have hy1 := hy.1
    positivity
  have hsum : |Real.pi ^ 2 / (2 * y * x) -
      Real.pi * (y + x) / (14 * y ^ 2 * x ^ 2) +
      Real.pi * (y ^ 2 + y * x + x ^ 2) / (30 * y ^ 3 * x ^ 3)| ≤ (1 / 1000 : ℝ) := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [hdiff, abs_mul, abs_sub_comm x y, mul_comm]
  exact mul_le_mul_of_nonneg_right hsum (abs_nonneg (y - x))

theorem loopMapHD_exists_unique_fixed_point :
    ∃! x ∈ Set.Icc (137 : ℝ) 138, loopMapHD x = x := by
  obtain ⟨x, hx, hfix⟩ := loopMapHD_has_fixed_point
  refine ⟨x, ⟨hx, hfix⟩, ?_⟩
  rintro y ⟨hy, hfy⟩
  have hlip := loopMapHD_lipschitz x y hx hy
  rw [hfy, hfix] at hlip
  have hzero : |y - x| ≤ 0 := by nlinarith [hlip, abs_nonneg (y - x)]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hzero)

/-! ## Continuum limit inheritance and RG persistence interfaces -/

theorem os2_reflection_positivity_limit {F : Type*} (B : Nat → F → ℝ) (Blim : F → ℝ)
    (hrp : ∀ n x, 0 ≤ B n x)
    (hlim : ∀ x, Filter.Tendsto (fun n => B n x) Filter.atTop (nhds (Blim x))) :
    ∀ x, 0 ≤ Blim x := by
  intro x
  exact ge_of_tendsto (hlim x) (Filter.Eventually.of_forall (fun n => hrp n x))

theorem os1_covariance_limit {G F : Type*} (act : G → F → F)
    (S : Nat → F → ℝ) (Slim : F → ℝ) (eps : Nat → ℝ)
    (hcov : ∀ n g x, |S n (act g x) - S n x| ≤ eps n)
    (heps : Filter.Tendsto eps Filter.atTop (nhds 0))
    (hlim : ∀ x, Filter.Tendsto (fun n => S n x) Filter.atTop (nhds (Slim x))) :
    ∀ g x, Slim (act g x) = Slim x := by
  intro g x
  have hd : Filter.Tendsto (fun n => |S n (act g x) - S n x|) Filter.atTop
      (nhds |Slim (act g x) - Slim x|) := ((hlim (act g x)).sub (hlim x)).abs
  have hle : |Slim (act g x) - Slim x| ≤ 0 :=
    le_of_tendsto_of_tendsto' hd heps (fun n => hcov n g x)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

theorem os3_permutation_limit {X : Type*} (S : Nat → (Nat → X) → ℝ) (Slim : (Nat → X) → ℝ)
    (hsym : ∀ n σ f, S n (f ∘ σ) = S n f)
    (hlim : ∀ f, Filter.Tendsto (fun n => S n f) Filter.atTop (nhds (Slim f))) :
    ∀ σ f, Slim (f ∘ σ) = Slim f := by
  intro σ f
  exact tendsto_nhds_unique (hlim (f ∘ σ)) (by simpa [hsym] using hlim f)

theorem os4_exponential_clustering (S2c : ℝ → ℝ) (C m : ℝ) (hm : 0 < m)
    (hdecay : ∀ r : ℝ, 0 ≤ r → |S2c r| ≤ C * Real.exp (-m * r)) :
    Filter.Tendsto S2c Filter.atTop (nhds 0) := by
  have hexp : Filter.Tendsto (fun r : ℝ => C * Real.exp (-m * r)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun r : ℝ => Real.exp (-m * r)) Filter.atTop (nhds 0) := by
      have hn : Filter.Tendsto (fun r : ℝ => -m * r) Filter.atTop Filter.atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (show -m < 0 by linarith) Filter.tendsto_id
      exact Real.tendsto_exp_atBot.comp hn
    simpa using h0.const_mul C
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
    (Filter.eventually_atTop.mpr ⟨0, fun r hr => hdecay r hr⟩) hexp

def rgIter (step : Nat → Nat) : Nat → Nat → Nat
  | 0, y => y
  | n + 1, y => rgIter step n (step y)

private theorem rgIter_reaches_bound_aux (step : Nat → Nat) (yc : Nat)
    (hdrop : ∀ y, yc < y → step y < y) :
    ∀ n y0, y0 ≤ n → ∃ k, rgIter step k y0 ≤ yc := by
  intro n
  induction n with
  | zero =>
    intro y0 hy
    have hz : y0 = 0 := Nat.eq_zero_of_le_zero hy
    exact ⟨0, by simp [rgIter, hz]⟩
  | succ n ih =>
    intro y0 hy
    by_cases hsmall : y0 ≤ yc
    · exact ⟨0, hsmall⟩
    · have hgt : yc < y0 := Nat.lt_of_not_ge hsmall
      have hs : step y0 < y0 := hdrop y0 hgt
      have hsn : step y0 ≤ n := Nat.le_of_lt_succ (lt_of_lt_of_le hs hy)
      obtain ⟨k, hk⟩ := ih (step y0) hsn
      exact ⟨k + 1, hk⟩

theorem rg_reaches_strong_coupling (step : Nat → Nat) (yc : Nat)
    (hdrop : ∀ y, yc < y → step y < y) (y0 : Nat) :
    ∃ k, rgIter step k y0 ≤ yc :=
  rgIter_reaches_bound_aux step yc hdrop y0 y0 (Nat.le_refl y0)

theorem multiscale_gap_persistence_nat
    (deltaMin deltaEff deltaLat LScale CMax aInv : Nat)
    (hir : deltaMin ≤ deltaEff) (hinh : deltaEff ≤ deltaLat * LScale)
    (haf : LScale ≤ CMax * aInv) :
    deltaMin ≤ CMax * (deltaLat * aInv) := by
  have h1 : deltaLat * LScale ≤ deltaLat * (CMax * aInv) := Nat.mul_le_mul_left _ haf
  have h2 : deltaMin ≤ deltaLat * (CMax * aInv) := le_trans hir (le_trans hinh h1)
  rw [← Nat.mul_assoc, Nat.mul_comm deltaLat CMax, Nat.mul_assoc] at h2
  exact h2

/-! ## Named Higgs and electroweak precision values -/

theorem higgs_potential_tree_identity (mH v : ℤ) (hm : 0 ≤ mH) (hv : 0 ≤ v)
    (h : 3969 * (mH * mH) = 2 * 512 * (v * v)) : 63 * mH = 32 * v := by
  have hs : (63 * mH) * (63 * mH) = (32 * v) * (32 * v) := by
    nlinarith [h]
  nlinarith [sq_nonneg (63 * mH - 32 * v)]

def sin2ThetaTree : ℚ := 3 / 13
def sin2ThetaOneLoop : ℚ := sin2ThetaTree + (1 / 137 : ℚ) / 16
def rEllQCD : ℚ := 208541 / 10000
def rEllTopShift : ℚ := -(87 / 1000 : ℚ)
def rEllPrecision : ℚ := rEllQCD + rEllTopShift

theorem electroweak_precision_values :
    sin2ThetaTree = 3 / 13 ∧
    (23118 / 100000 : ℚ) ≤ sin2ThetaOneLoop ∧
    sin2ThetaOneLoop ≤ 23126 / 100000 ∧
    rEllQCD = 20.8541 ∧
    rEllTopShift = -0.087 ∧
    rEllPrecision = 20.7671 ∧
    (20742 / 1000 : ℚ) ≤ rEllPrecision ∧
    rEllPrecision ≤ 20792 / 1000 := by
  norm_num [sin2ThetaTree, sin2ThetaOneLoop, rEllQCD, rEllTopShift, rEllPrecision]

/-! ## Renormalized pinch coefficient and internal CP⁶ curvature -/

/-- The internal twelve-dimensional CP⁶ curvature data used by the product spectral action. -/
theorem cp6_internal_curvature_values :
    (4 * 6 * 7 = 168) ∧
    (14 * 14 * 12 = 2352) ∧
    (32 * 6 * 7 = 1344) ∧
    (168 / 12 = 14) ∧
    (168 ^ 2 / 360 = 392 / 5) := by
  norm_num

def pinchGaugeCoeff : ℚ := 1 / 3
def pinchHadronicCoeff : ℚ := -(1 / 168 : ℚ)

theorem pinch_coefficients_from_exterior_ranks :
    pinchGaugeCoeff = (1 : ℚ) / (3 * Nat.choose 8 0) ∧
    pinchHadronicCoeff = -(1 : ℚ) / (3 * Nat.choose 8 3) ∧
    Nat.choose 8 0 = 1 ∧ Nat.choose 8 3 = 56 := by
  constructor
  · norm_num [pinchGaugeCoeff, Nat.choose]
  · constructor
    · norm_num [pinchHadronicCoeff, Nat.choose]
    · norm_num [Nat.choose]

open Real Filter

theorem sin_sub_mul_cos_bounds (u : ℝ) (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi / 3) :
    0 ≤ Real.sin u - u * Real.cos u ∧
    Real.sin u - u * Real.cos u ≤ u ^ 3 / 2 := by
  let g1 : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
  let g2 : ℝ → ℝ := fun t => t ^ 3 / 2 - (Real.sin t - t * Real.cos t)
  have hg1_deriv : ∀ t, HasDerivAt g1 (t * Real.sin t) t := by
    intro t
    have hs := Real.hasDerivAt_sin t
    have hmul := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    convert hs.sub hmul using 1 <;> simp [id_eq] <;> ring
  have hg2_deriv : ∀ t, HasDerivAt g2 (t * (3 / 2 * t - Real.sin t)) t := by
    intro t
    have hp := (hasDerivAt_pow 3 t).div_const 2
    convert hp.sub (hg1_deriv t) using 1
    ring
  have hmono1 : MonotoneOn g1 (Set.Icc 0 (Real.pi / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 3))
    · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).continuousOn
    · exact (Real.differentiable_sin.sub (differentiable_id.mul Real.differentiable_cos)).differentiableOn
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hg1_deriv t).deriv]
      have hsin : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (by linarith [ht.2, Real.pi_pos])
      exact mul_nonneg ht.1.le hsin
  have hmono2 : MonotoneOn g2 (Set.Icc 0 (Real.pi / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 3))
    · exact ((continuous_pow 3).div_const 2 |>.sub
        (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos))).continuousOn
    · exact (((differentiable_pow 3).div_const 2).sub
        (Real.differentiable_sin.sub (differentiable_id.mul Real.differentiable_cos))).differentiableOn
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hg2_deriv t).deriv]
      have hle : Real.sin t ≤ t := Real.sin_le ht.1.le
      have hfactor : 0 ≤ (3 : ℝ) / 2 * t - Real.sin t := by
        nlinarith [hle, ht.1]
      exact mul_nonneg ht.1.le hfactor
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 (Real.pi / 3) := ⟨le_rfl, by positivity⟩
  have hu_mem : u ∈ Set.Icc 0 (Real.pi / 3) := ⟨hu0, hupi⟩
  have h1 := hmono1 h0_mem hu_mem hu0
  have h2 := hmono2 h0_mem hu_mem hu0
  dsimp [g1, g2] at h1 h2
  simp only [Real.sin_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at h1 h2
  exact ⟨h1, by linarith⟩

/-- `u / 2 ≤ sin u` for `u ∈ [0, π / 3]`. -/
theorem half_mul_le_sin (u : ℝ) (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi / 3) :
    u / 2 ≤ Real.sin u := by
  let h : ℝ → ℝ := fun t => Real.sin t - t / 2
  have hderiv : ∀ t, HasDerivAt h (Real.cos t - 1 / 2) t := by
    intro t
    exact (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).div_const 2)
  have hmono : MonotoneOn h (Set.Icc 0 (Real.pi / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 3))
    · exact (Real.continuous_sin.sub (continuous_id.div_const 2)).continuousOn
    · exact (Real.differentiable_sin.sub (differentiable_id.div_const 2)).differentiableOn
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t).deriv]
      have hcos : Real.cos (Real.pi / 3) ≤ Real.cos t :=
        Real.strictAntiOn_cos.antitoneOn
          ⟨ht.1.le, by linarith [ht.2, Real.pi_pos]⟩
          ⟨by positivity, by linarith [Real.pi_pos]⟩
          ht.2.le
      rw [Real.cos_pi_div_three] at hcos
      linarith
  have h1 := hmono ⟨le_rfl, by positivity⟩ ⟨hu0, hupi⟩ hu0
  dsimp [h] at h1
  simp only [Real.sin_zero, zero_div, sub_zero] at h1
  linarith

/-- Exact Laurent remainder bound around the horn-torus pinch point:
    for all `ε ∈ (0, π / 2)`,
    `|(tan((π - ε)/2) + sin(π - ε) - (π - ε)) - (2/ε - π)| ≤ (5/2) * ε`. -/
theorem horn_pinch_laurent_remainder (ε : ℝ) (hε0 : 0 < ε) (hεpi : ε < Real.pi / 2) :
    |(Real.tan ((Real.pi - ε) / 2) + Real.sin (Real.pi - ε) - (Real.pi - ε)) -
      (2 / ε - Real.pi)| ≤ (5 / 2 : ℝ) * ε := by
  set u := ε / 2
  have hu0 : 0 < u := by positivity
  have hupi : u ≤ Real.pi / 3 := by dsimp [u]; nlinarith [Real.pi_pos, hεpi]
  have hsin_ge : u / 2 ≤ Real.sin u := half_mul_le_sin u hu0.le hupi
  have hsin_pos : 0 < Real.sin u := by linarith
  have hnum := sin_sub_mul_cos_bounds u hu0.le hupi
  have hcot_eq : Real.tan ((Real.pi - ε) / 2) = Real.cos u / Real.sin u := by
    rw [show (Real.pi - ε) / 2 = Real.pi / 2 - u by ring]
    rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos]
    have hcos : 0 < Real.cos u :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hu0], by linarith [hupi, Real.pi_pos]⟩
    field_simp [hsin_pos.ne', hcos.ne']
  have hsin_pi : Real.sin (Real.pi - ε) = Real.sin ε := Real.sin_pi_sub ε
  have hcot_diff : 2 / ε - Real.tan ((Real.pi - ε) / 2) =
      (Real.sin u - u * Real.cos u) / (u * Real.sin u) := by
    rw [hcot_eq, show (2 : ℝ) / ε = 1 / u by unfold u; ring]
    field_simp [hu0.ne', hsin_pos.ne']
  have hcot_nonneg : 0 ≤ 2 / ε - Real.tan ((Real.pi - ε) / 2) := by
    rw [hcot_diff]
    exact div_nonneg hnum.1 (mul_nonneg hu0.le hsin_pos.le)
  have hcot_le : 2 / ε - Real.tan ((Real.pi - ε) / 2) ≤ u := by
    rw [hcot_diff, div_le_iff₀ (mul_pos hu0 hsin_pos)]
    have hmul : u * (u / 2) ≤ u * Real.sin u := mul_le_mul_of_nonneg_left hsin_ge hu0.le
    calc
      Real.sin u - u * Real.cos u ≤ u ^ 3 / 2 := hnum.2
      _ = u * (u * (u / 2)) := by ring
      _ ≤ u * (u * Real.sin u) := mul_le_mul_of_nonneg_left hmul hu0.le
  have hrew : (Real.tan ((Real.pi - ε) / 2) + Real.sin (Real.pi - ε) - (Real.pi - ε)) -
      (2 / ε - Real.pi) =
      (Real.sin ε + ε) - (2 / ε - Real.tan ((Real.pi - ε) / 2)) := by
    rw [hsin_pi]
    ring
  rw [hrew, abs_le]
  have hsinε_pos : 0 ≤ Real.sin ε :=
    Real.sin_nonneg_of_nonneg_of_le_pi hε0.le (by linarith)
  have hsinε_le : Real.sin ε ≤ ε := Real.sin_le hε0.le
  have hu : u = ε / 2 := rfl
  constructor
  · linarith [hu, hcot_le, hsinε_pos]
  · linarith [hcot_nonneg, hsinε_le]

/-- Hadamard finite-part theorem (`MS_pinch`): subtracting `2 / ε` from the normalized
    2D curvature integral converges to `-π` as `ε → 0⁺`. -/
theorem horn_pinch_hadamard_finite_part :
    Tendsto
      (fun ε : ℝ => (Real.tan ((Real.pi - ε) / 2) + Real.sin (Real.pi - ε) - (Real.pi - ε)) - 2 / ε)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-Real.pi)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  refine ⟨min (Real.pi / 2) (δ / 3), lt_min (by positivity) (by positivity), ?_⟩
  intro ε hε_mem hε_dist
  have hε0 : 0 < ε := hε_mem
  rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hε_dist
  have hεpi : ε < Real.pi / 2 := lt_of_lt_of_le hε_dist (min_le_left _ _)
  have hεδ : ε < δ / 3 := lt_of_lt_of_le hε_dist (min_le_right _ _)
  have hb := horn_pinch_laurent_remainder ε hε0 hεpi
  rw [Real.dist_eq, sub_neg_eq_add]
  have hrew : (Real.tan ((Real.pi - ε) / 2) + Real.sin (Real.pi - ε) - (Real.pi - ε) - 2 / ε) + Real.pi =
      (Real.tan ((Real.pi - ε) / 2) + Real.sin (Real.pi - ε) - (Real.pi - ε)) - (2 / ε - Real.pi) := by
    ring
  rw [hrew]
  linarith

theorem horn_R_sq_normalized_cut_formula (ε : ℝ)
    (hε0 : 0 < ε) (hεpi : ε < Real.pi / 2) :
    (∫ _u in (0 : ℝ)..(2 * Real.pi),
      ∫ v in (-(Real.pi - ε))..(Real.pi - ε),
        hornScalarCurv v ^ 2 * hornF v) / (16 * Real.pi) =
      Real.tan ((Real.pi - ε) / 2) + Real.sin (Real.pi - ε) - (Real.pi - ε) := by
  have h := horn_R_sq_integral (Real.pi - ε)
    (by linarith [hεpi, Real.pi_pos]) (by linarith [hε0])
  rw [h]
  field_simp [Real.pi_ne_zero]

noncomputable def hornBoundaryKg3 (ε : ℝ) : ℝ :=
  8 * Real.pi * (Real.cos (ε / 2) ^ 3 / Real.sin (ε / 2))

noncomputable def hornBoundaryRKg (ε : ℝ) : ℝ :=
  -8 * Real.pi * Real.cos ε * (Real.cos (ε / 2) / Real.sin (ε / 2))

noncomputable def hornBoundaryRn (ε : ℝ) : ℝ :=
  -8 * Real.pi * (Real.cos (ε / 2) / Real.sin (ε / 2))

theorem horn_boundary_integral_expressions (ε : ℝ) :
    hornBoundaryKg3 ε = 8 * Real.pi * (Real.cos (ε / 2) ^ 3 / Real.sin (ε / 2)) ∧
    hornBoundaryRKg ε = -8 * Real.pi * Real.cos ε * (Real.cos (ε / 2) / Real.sin (ε / 2)) ∧
    hornBoundaryRn ε = -8 * Real.pi * (Real.cos (ε / 2) / Real.sin (ε / 2)) := by
  exact ⟨rfl, rfl, rfl⟩

theorem sin_sub_cos_helper (u : ℝ) (hu0 : 0 ≤ u) (hupi : u ≤ Real.pi / 3) :
    0 ≤ Real.sin u - u * Real.cos u ∧
    Real.sin u - u * Real.cos u ≤ u ^ 3 / 2 ∧ u / 2 ≤ Real.sin u := by
  exact ⟨(sin_sub_mul_cos_bounds u hu0 hupi).1,
    (sin_sub_mul_cos_bounds u hu0 hupi).2, half_mul_le_sin u hu0 hupi⟩

theorem bdy_kg3_zero_pf :
    Tendsto (fun ε : ℝ => 8 * Real.pi * (Real.cos (ε / 2) ^ 3 / Real.sin (ε / 2)) - 16 * Real.pi / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  refine ⟨min (Real.pi / 2) (δ / (16 * Real.pi + 1)), lt_min (by positivity) (by positivity), ?_⟩
  intro ε hε_mem hε_dist
  have hε0 : 0 < ε := hε_mem
  rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hε_dist
  have hεpi : ε < Real.pi / 2 := lt_of_lt_of_le hε_dist (min_le_left _ _)
  have hεδ : ε < δ / (16 * Real.pi + 1) := lt_of_lt_of_le hε_dist (min_le_right _ _)
  set u := ε / 2
  have hu0 : 0 < u := by positivity
  have hupi : u ≤ Real.pi / 3 := by dsimp [u]; nlinarith [Real.pi_pos, hεpi]
  have hb := sin_sub_cos_helper u hu0.le hupi
  have hsin_pos : 0 < Real.sin u := by linarith [hb.2.2]
  have hcos_01 : 0 ≤ Real.cos u ∧ Real.cos u ≤ 1 :=
    ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩, Real.cos_le_one u⟩
  have h1mcos : 1 - Real.cos u ≤ u ^ 2 / 2 := by
    have hsin2 := Real.sin_le (show 0 ≤ u / 2 by positivity)
    have h2 : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
      have := Real.cos_two_mul (u / 2)
      rw [show 2 * (u / 2) = u by ring] at this
      linarith [Real.sin_sq_add_cos_sq (u / 2)]
    have hs0 : 0 ≤ Real.sin (u / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [hupi, Real.pi_pos])
    have hsle : Real.sin (u / 2) ≤ u / 2 := Real.sin_le (by positivity)
    have hdiff : 0 ≤ u / 2 - Real.sin (u / 2) := by linarith [hsle]
    have hsum : 0 ≤ u / 2 + Real.sin (u / 2) := by linarith [hs0]
    have hsquare : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
      nlinarith [mul_nonneg hdiff hsum]
    rw [h2]
    nlinarith [hsquare]
  have h1mcos3 : 0 ≤ 1 - Real.cos u ^ 3 ∧ 1 - Real.cos u ^ 3 ≤ 3 / 2 * u ^ 2 := by
    have hfac : 1 - Real.cos u ^ 3 = (1 - Real.cos u) * (1 + Real.cos u + Real.cos u ^ 2) := by ring
    rw [hfac]
    have h01 : 0 ≤ 1 - Real.cos u := by linarith [hcos_01.2]
    have h3 : 1 + Real.cos u + Real.cos u ^ 2 ≤ 3 := by nlinarith [hcos_01.1, hcos_01.2]
    constructor <;> nlinarith [sq_nonneg (Real.cos u)]
  have husin : 0 ≤ u - Real.sin u ∧ u - Real.sin u ≤ u ^ 3 / 2 := by
    constructor
    · linarith [Real.sin_le hu0.le]
    · have : u - Real.sin u = u * (1 - Real.cos u) - (Real.sin u - u * Real.cos u) := by ring
      nlinarith [hb.1, h1mcos]
  have hcore : |Real.cos u ^ 3 / Real.sin u - 1 / u| ≤ 4 * u := by
    rw [show Real.cos u ^ 3 / Real.sin u - 1 / u =
        ((u - Real.sin u) - u * (1 - Real.cos u ^ 3)) / (u * Real.sin u) by
      field_simp [hu0.ne', hsin_pos.ne']; ring]
    rw [abs_div, abs_of_pos (mul_pos hu0 hsin_pos), div_le_iff₀ (mul_pos hu0 hsin_pos)]
    have hnum : |(u - Real.sin u) - u * (1 - Real.cos u ^ 3)| ≤ 2 * u ^ 3 := by
      rw [abs_le]; constructor <;> nlinarith [husin.1, husin.2, h1mcos3.1, h1mcos3.2]
    have hden : u * (u / 2) ≤ u * Real.sin u := mul_le_mul_of_nonneg_left hb.2.2 hu0.le
    calc
      |(u - Real.sin u) - u * (1 - Real.cos u ^ 3)| ≤ 2 * u ^ 3 := hnum
      _ = 4 * u * (u * (u / 2)) := by ring
      _ ≤ 4 * u * (u * Real.sin u) := mul_le_mul_of_nonneg_left hden (by positivity)
  rw [Real.dist_eq, sub_zero]
  have hrew : 8 * Real.pi * (Real.cos u ^ 3 / Real.sin u) - 16 * Real.pi / ε =
      8 * Real.pi * (Real.cos u ^ 3 / Real.sin u - 1 / u) := by
    unfold u; field_simp [hu0.ne', Real.pi_ne_zero]; ring
  rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 8 * Real.pi)]
  have hbound : 8 * Real.pi * |Real.cos u ^ 3 / Real.sin u - 1 / u| ≤ 16 * Real.pi * ε := by
    nlinarith [hcore, Real.pi_pos, show 4 * u = 2 * ε by unfold u; ring]
  have hlt : 16 * Real.pi * ε < δ := by
    calc
      16 * Real.pi * ε < (16 * Real.pi + 1) * ε := by nlinarith
      _ < (16 * Real.pi + 1) * (δ / (16 * Real.pi + 1)) := mul_lt_mul_of_pos_left hεδ (by positivity)
      _ = δ := by field_simp [show (16 * Real.pi + 1 : ℝ) ≠ 0 by positivity]
  exact lt_of_le_of_lt hbound hlt

/-- Vanishing Hadamard `ε⁰` finite part of the `R k_g` boundary integral on `∂M(π - ε)`. -/
theorem bdy_R_kg_zero_pf :
    Tendsto (fun ε : ℝ => -8 * Real.pi * Real.cos ε *
      (Real.cos (ε / 2) / Real.sin (ε / 2)) + 16 * Real.pi / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  refine ⟨min (Real.pi / 2) (δ / (12 * Real.pi + 1)),
    lt_min (by positivity) (by positivity), ?_⟩
  intro ε hε_mem hε_dist
  have hε0 : 0 < ε := hε_mem
  rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hε_dist
  have hεpi : ε < Real.pi / 2 := lt_of_lt_of_le hε_dist (min_le_left _ _)
  have hεδ : ε < δ / (12 * Real.pi + 1) := lt_of_lt_of_le hε_dist (min_le_right _ _)
  set u := ε / 2
  have hu0 : 0 < u := by positivity
  have hupi : u ≤ Real.pi / 3 := by dsimp [u]; nlinarith [Real.pi_pos, hεpi]
  have hb := sin_sub_cos_helper u hu0.le hupi
  have hsin_pos : 0 < Real.sin u := by linarith [hb.2.2]
  have hcos_01 : 0 ≤ Real.cos u ∧ Real.cos u ≤ 1 :=
    ⟨Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith [Real.pi_pos]⟩,
      Real.cos_le_one u⟩
  have hcore : |1 / u - Real.cos u / Real.sin u| ≤ u := by
    rw [show 1 / u - Real.cos u / Real.sin u =
      (Real.sin u - u * Real.cos u) / (u * Real.sin u) by
        field_simp [hu0.ne', hsin_pos.ne']]
    rw [abs_of_nonneg (div_nonneg hb.1 (mul_pos hu0 hsin_pos).le),
      div_le_iff₀ (mul_pos hu0 hsin_pos)]
    have hden : u * (u / 2) ≤ u * Real.sin u :=
      mul_le_mul_of_nonneg_left hb.2.2 hu0.le
    calc
      Real.sin u - u * Real.cos u ≤ u ^ 3 / 2 := hb.2.1
      _ = u * (u * (u / 2)) := by ring
      _ ≤ u * (u * Real.sin u) := mul_le_mul_of_nonneg_left hden hu0.le
  have hsecond : |2 * Real.sin u * Real.cos u| ≤ 2 * u := by
    have hsin_nonneg : 0 ≤ Real.sin u := by linarith [hb.2.2]
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ))
      hsin_nonneg) hcos_01.1)]
    have hsin_le : Real.sin u ≤ u := Real.sin_le hu0.le
    nlinarith
  have hcos_double : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
    rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq u]
  have hratio : Real.cos (2 * u) * (Real.cos u / Real.sin u) =
      Real.cos u / Real.sin u - 2 * Real.sin u * Real.cos u := by
    rw [hcos_double]
    field_simp [hsin_pos.ne']
  have huε : 2 * u = ε := by dsimp [u]; ring
  rw [Real.dist_eq, sub_zero]
  have hrew : -8 * Real.pi * Real.cos ε *
      (Real.cos u / Real.sin u) + 16 * Real.pi / ε =
      8 * Real.pi * ((1 / u - Real.cos u / Real.sin u) +
        2 * Real.sin u * Real.cos u) := by
    rw [← huε]
    rw [show Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 from hcos_double]
    field_simp [hu0.ne', hsin_pos.ne', Real.pi_ne_zero]
    ring
  rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 8 * Real.pi)]
  have hsum : |(1 / u - Real.cos u / Real.sin u) +
      2 * Real.sin u * Real.cos u| ≤ 3 * u := by
    calc
      |(1 / u - Real.cos u / Real.sin u) + 2 * Real.sin u * Real.cos u|
          ≤ |1 / u - Real.cos u / Real.sin u| + |2 * Real.sin u * Real.cos u| :=
            abs_add_le _ _
      _ ≤ u + 2 * u := add_le_add hcore hsecond
      _ = 3 * u := by ring
  have hbound : 8 * Real.pi *
      |(1 / u - Real.cos u / Real.sin u) + 2 * Real.sin u * Real.cos u| ≤
      12 * Real.pi * ε := by
    calc
      8 * Real.pi *
          |(1 / u - Real.cos u / Real.sin u) + 2 * Real.sin u * Real.cos u|
          ≤ 8 * Real.pi * (3 * u) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 12 * Real.pi * ε := by rw [← huε]; ring
  have hlt : 12 * Real.pi * ε < δ := by
    calc
      12 * Real.pi * ε < (12 * Real.pi + 1) * ε := by nlinarith
      _ < (12 * Real.pi + 1) * (δ / (12 * Real.pi + 1)) :=
        mul_lt_mul_of_pos_left hεδ (by positivity)
      _ = δ := by field_simp [show (12 * Real.pi + 1 : ℝ) ≠ 0 by positivity]
  exact lt_of_le_of_lt hbound hlt

/-- Vanishing Hadamard `ε⁰` finite part of the `R_n` normal-derivative boundary integral on `∂M(π - ε)`. -/
theorem bdy_Rn_zero_pf :
    Tendsto (fun ε : ℝ => -8 * Real.pi * (Real.cos (ε / 2) / Real.sin (ε / 2)) + 16 * Real.pi / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  refine ⟨min (Real.pi / 2) (δ / (4 * Real.pi + 1)), lt_min (by positivity) (by positivity), ?_⟩
  intro ε hε_mem hε_dist
  have hε0 : 0 < ε := hε_mem
  rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hε_dist
  have hεpi : ε < Real.pi / 2 := lt_of_lt_of_le hε_dist (min_le_left _ _)
  have hεδ : ε < δ / (4 * Real.pi + 1) := lt_of_lt_of_le hε_dist (min_le_right _ _)
  set u := ε / 2
  have hu0 : 0 < u := by positivity
  have hupi : u ≤ Real.pi / 3 := by dsimp [u]; nlinarith [Real.pi_pos, hεpi]
  have hb := sin_sub_cos_helper u hu0.le hupi
  have hsin_pos : 0 < Real.sin u := by linarith [hb.2.2]
  have hcore : |1 / u - Real.cos u / Real.sin u| ≤ u := by
    rw [show 1 / u - Real.cos u / Real.sin u = (Real.sin u - u * Real.cos u) / (u * Real.sin u) by
      field_simp [hu0.ne', hsin_pos.ne']]
    rw [abs_of_nonneg (div_nonneg hb.1 (mul_pos hu0 hsin_pos).le), div_le_iff₀ (mul_pos hu0 hsin_pos)]
    have hden : u * (u / 2) ≤ u * Real.sin u := mul_le_mul_of_nonneg_left hb.2.2 hu0.le
    calc
      Real.sin u - u * Real.cos u ≤ u ^ 3 / 2 := hb.2.1
      _ = u * (u * (u / 2)) := by ring
      _ ≤ u * (u * Real.sin u) := mul_le_mul_of_nonneg_left hden hu0.le
  rw [Real.dist_eq, sub_zero]
  have hrew : -8 * Real.pi * (Real.cos u / Real.sin u) + 16 * Real.pi / ε =
      8 * Real.pi * (1 / u - Real.cos u / Real.sin u) := by
    unfold u; field_simp [hu0.ne', Real.pi_ne_zero]; ring
  rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 8 * Real.pi)]
  have hbound : 8 * Real.pi * |1 / u - Real.cos u / Real.sin u| ≤ 4 * Real.pi * ε := by
    nlinarith [hcore, Real.pi_pos, show 2 * u = ε by unfold u; ring]
  have hlt : 4 * Real.pi * ε < δ := by
    calc
      4 * Real.pi * ε < (4 * Real.pi + 1) * ε := by nlinarith
      _ < (4 * Real.pi + 1) * (δ / (4 * Real.pi + 1)) := mul_lt_mul_of_pos_left hεδ (by positivity)
      _ = δ := by field_simp [show (4 * Real.pi + 1 : ℝ) ≠ 0 by positivity]
  exact lt_of_le_of_lt hbound hlt

structure RenormScheme where
  kOrders : ℕ
  dFrame : ℕ
  c1Coeff : ℝ
  c2Coeff : ℝ
  c3Gauge : ℝ
  c3Hadronic : ℝ

noncomputable def canonicalPinchScheme : RenormScheme :=
  { kOrders := 3
    dFrame := 7
    c1Coeff := (4 * Real.pi ^ 2) / 8
    c2Coeff := -(2 * Real.pi) / 28
    c3Gauge := (1 : ℝ) / 3
    c3Hadronic := -(1 : ℝ) / 168 }

noncomputable def renormalizedLoopMap (S : RenormScheme) (x : ℝ) : ℝ :=
  137 + S.c1Coeff / x + S.c2Coeff / x ^ 2 + S.c3Gauge / x ^ 3

theorem canonical_pinch_matches_loop_map (x : ℝ) :
    renormalizedLoopMap canonicalPinchScheme x =
      137 + Real.pi ^ 2 / (2 * x) - Real.pi / (14 * x ^ 2) + 1 / (3 * x ^ 3) := by
  unfold renormalizedLoopMap canonicalPinchScheme
  ring

theorem pinch_hadamard_finite_part_value :
    -(1 : ℝ) / 30 * (-Real.pi) = Real.pi / 30 := by
  ring

theorem pinch_bulk_counterterm_coefficient :
    -(1 : ℝ) / 30 * (2 / (1 : ℝ)) = -(1 : ℝ) / 15 := by
  norm_num

/-! ## Coupled structural and numerical derivation chain -/

/-- The selected basis is read directly from the three independent structural
counts already established in the Grammar: order count, frame dimension, and
Belnap cardinality. -/
def grammarForcedBasis : ForcedBasis := ⟨cardOrders, dimFrame, cardFour⟩

theorem grammar_forces_compiler_outputs :
    grammarForcedBasis = ⟨3, 7, 4⟩ ∧
    compileSector grammarForcedBasis .fineStructureBare = .bareInverseCoupling 137 ∧
    compileSector grammarForcedBasis .higgsOverElectron = .rationalBranching 4 42 ∧
    compileSector grammarForcedBasis .vevOverElectron = .rationalBranching 3 16 ∧
    compileSector grammarForcedBasis .higgsOverVev = .rationalBranching 32 63 ∧
    compileSector grammarForcedBasis .strongCouplingMZ = .inverseSqrtChannel 3 8 ∧
    compileSector grammarForcedBasis .protonOverElectron = .spectralVolumeFactor 6 5 8 168 ∧
    compileSector grammarForcedBasis .weakMixingMZ = .weakMixing 3 13 16 := by
  constructor
  · decide
  · simpa [grammarForcedBasis] using compiler_outputs_at_forced_basis

def absDiff (x y : Nat) : Nat := if x ≤ y then y - x else x - y

def scanL1 : List Nat :=
  (List.range 65).filter fun m =>
    0 < m && decide (absDiff (4 * 98696044 * 100) (35999 * m * 137036) ≤ 100 * m * 137036)

def scanL2 : List Nat :=
  (List.range 129).filter fun m =>
    0 < m &&
    decide (absDiff
      (314159265 * 314159265 * m * 137035999 - 4 * 10 ^ 14 * 314159265)
      (20 * 35999177 * m * 137035999 * 137035999)
      ≤ 4000 * m * 137035999 * 137035999)

theorem divisor_isolation_unique : scanL1 = [8] ∧ scanL2 = [28] := by
  decide

structure PhysicsProcessState where
  pl : AppendProcessState
  xLo : Nat
  xHi : Nat
  deriving DecidableEq, Repr

def physicsAdvance (p : PhysicsProcessState) : PhysicsProcessState :=
  ⟨appendAdvance p.pl, loopStepLo p.xLo p.xHi, loopStepHi p.xLo p.xHi⟩

def physicsRun : Nat → PhysicsProcessState → PhysicsProcessState
  | 0, p => p
  | n + 1, p => physicsAdvance (physicsRun n p)

def physicsStart : PhysicsProcessState :=
  ⟨appendStart, 137 * 10 ^ 12, 137 * 10 ^ 12⟩

theorem physicsAdvance_preserves_information (p : PhysicsProcessState) :
    Sixteen3.leI p.pl.carrier (physicsAdvance p).pl.carrier = true ∧
    Prefix p.pl.history (physicsAdvance p).pl.history := by
  constructor
  · exact Sixteen3.wind_information_monotone p.pl.carrier
  · exact prefix_append_one p.pl.history (appendFrame p.pl.winding.phase p.pl.carrier)

def boxLo12 : Nat := 137035999171000
def boxHi12 : Nat := 137035999172000

theorem physics_four_contraction_and_codata :
    ((physicsRun 4 physicsStart).pl.carrier = Sixteen3.total ∧
      (physicsRun 4 physicsStart).pl.winding = ⟨.p00, 1⟩ ∧
      (physicsRun 4 physicsStart).pl.history.length = 4) ∧
    (boxLo12 ≤ (physicsRun 4 physicsStart).xLo ∧
      (physicsRun 4 physicsStart).xHi ≤ boxHi12) ∧
    (boxLo12 ≤ loopStepLo boxLo12 boxHi12 ∧
      loopStepHi boxLo12 boxHi12 ≤ boxHi12) ∧
    (loopStepHi boxLo12 boxHi12 - loopStepLo boxLo12 boxHi12 ≤ 10) ∧
    (137035999156000 ≤ boxLo12 ∧ boxHi12 ≤ 137035999198000) := by
  decide

/-! ## 49-state frame Laplacian and exact spectral gap -/

def sumN : Nat → (Nat → Int) → Int
  | 0,     _ => 0
  | n + 1, f => sumN n f + f n

def sqSumN (n : Nat) (v : Nat → Int) : Int :=
  sumN n (fun a => v a * v a)

def diffSqSumN (n : Nat) (v : Nat → Int) : Int :=
  sumN n (fun a => sumN a (fun b => (v a - v b) * (v a - v b)))

def frameLaplacian (v : Nat → Int) (a : Nat) : Int :=
  49 * v a - sumN 49 v

private theorem sumN_const (n : Nat) (c : Int) :
    sumN n (fun _ => c) = Int.ofNat n * c := by
  induction n with
  | zero => exact (Int.zero_mul c).symm
  | succ n ih =>
    change sumN n (fun _ => c) + c = Int.ofNat (n + 1) * c
    rw [ih]
    calc
      Int.ofNat n * c + c
        = Int.ofNat n * c + 1 * c := by rw [Int.one_mul]
      _ = (Int.ofNat n + 1) * c := (Int.add_mul (Int.ofNat n) 1 c).symm
      _ = Int.ofNat (n + 1) * c := rfl

/-- Constant rays lie in the exact zero-mode kernel (`M(c·1) = 0`). -/
theorem frame_vacuum_kernel (c : Int) (a : Nat) :
    frameLaplacian (fun _ => c) a = 0 := by
  unfold frameLaplacian
  rw [sumN_const]
  exact Int.sub_self (49 * c)

/-- Every state orthogonal to `1` (`∑ v_a = 0`) is an exact eigenstate with eigenvalue `49`. -/
theorem frame_excited_eigenvalue_49 (v : Nat → Int) (horth : sumN 49 v = 0) (a : Nat) :
    frameLaplacian v a = 49 * v a := by
  unfold frameLaplacian
  rw [horth]
  exact Int.sub_zero (49 * v a)

private theorem sq_diff_add_two_mul (x y : Int) :
    (x - y) * (x - y) + 2 * x * y = x * x + y * y := by
  ring

private theorem inner_diff_sum (k : Nat) (x : Int) (v : Nat → Int) :
    sumN k (fun b => (x - v b) * (x - v b)) + 2 * x * sumN k v =
      Int.ofNat k * (x * x) + sqSumN k v := by
  induction k with
  | zero => simp [sumN, sqSumN]
  | succ k ih =>
      simp only [sumN, sqSumN]
      change (sumN k (fun b => (x - v b) * (x - v b)) +
          (x - v k) * (x - v k)) + 2 * x * (sumN k v + v k) =
        Int.ofNat (Nat.succ k) * (x * x) + (sqSumN k v + v k * v k)
      have hcast : Int.ofNat (Nat.succ k) = Int.ofNat k + 1 := by simp
      rw [hcast]
      nlinarith [ih, sq_diff_add_two_mul x (v k)]

/-- Exact algebraic Rayleigh identity for every dimension `n`:
    `n * ∑_{a<n} v_a² = (∑_{a<n} v_a)² + ∑_{a<n} ∑_{b<a} (v_a - v_b)²`. -/
theorem frame_rayleigh_identity (n : Nat) (v : Nat → Int) :
    Int.ofNat n * sqSumN n v = sumN n v * sumN n v + diffSqSumN n v := by
  induction n with
  | zero => simp [sumN, sqSumN, diffSqSumN]
  | succ n ih =>
      change (Int.ofNat n + 1) * (sqSumN n v + v n * v n) =
        (sumN n v + v n) * (sumN n v + v n) +
          (diffSqSumN n v + sumN n (fun b => (v n - v b) * (v n - v b)))
      have hinner := inner_diff_sum n (v n) v
      nlinarith [ih, hinner]

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n => exact Int.le.intro (n * n) (Int.zero_add _)
  | negSucc n => exact Int.le.intro ((n + 1) * (n + 1)) (Int.zero_add _)

private theorem sumN_nonneg (k : Nat) (f : Nat → Int) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ sumN k f := by
  induction k with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    change 0 ≤ sumN k f + f k
    have hadd := Int.add_le_add ih (hf k)
    rw [Int.add_zero] at hadd
    exact hadd

private theorem diffSqSumN_nonneg (n : Nat) (v : Nat → Int) : 0 ≤ diffSqSumN n v :=
  sumN_nonneg n _ (fun a => sumN_nonneg a _ (fun b => int_sq_nonneg (v a - v b)))

private theorem sumN_eq_zero_of_nonneg (k : Nat) (f : Nat → Int) (hf : ∀ i, 0 ≤ f i)
    (hle : sumN k f ≤ 0) : ∀ i, i < k → f i = 0 := by
  induction k with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    change sumN k f + f k ≤ 0 at hle
    have hsum_nonneg : 0 ≤ sumN k f := sumN_nonneg k f hf
    have hsum_le : sumN k f ≤ 0 := by
      have h1 : sumN k f + 0 ≤ sumN k f + f k := Int.add_le_add (Int.le_refl _) (hf k)
      rw [Int.add_zero] at h1
      exact Int.le_trans h1 hle
    have hfk_le : f k ≤ 0 := by
      have h1 : 0 + f k ≤ sumN k f + f k := Int.add_le_add hsum_nonneg (Int.le_refl _)
      rw [Int.zero_add] at h1
      exact Int.le_trans h1 hle
    have hfk_zero : f k = 0 := Int.le_antisymm hfk_le (hf k)
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with heq | hlt
    · rw [heq]; exact hfk_zero
    · exact ih hsum_le i hlt

/-- **49-Element SIC-POVM Spectral Gap Theorem**:
    1. Cauchy–Schwarz vacuum positivity: `(∑ v_a)² ≤ 49 * ∑ v_a²`.
    2. Exact gap on `1⊥`: `∑ v_a = 0 → 49 * ∑ v_a² = ∑_{a<49} v_a * (M v)_a` (`Δ(M) = 49 = d²`).
    3. Uniqueness of the 1D vacuum ray: vanishing difference-energy forces `v a = v b` for all `a, b < 49`. -/
theorem frame_spectral_gap_49 (v : Nat → Int) :
    (sumN 49 v * sumN 49 v ≤ 49 * sqSumN 49 v) ∧
    (sumN 49 v = 0 → 49 * sqSumN 49 v = diffSqSumN 49 v) ∧
    (diffSqSumN 49 v = 0 → ∀ a b, a < 49 → b < a → v a = v b) := by
  have hid := frame_rayleigh_identity 49 v
  have hdn := diffSqSumN_nonneg 49 v
  refine ⟨?_, ?_, ?_⟩
  · change sumN 49 v * sumN 49 v ≤ Int.ofNat 49 * sqSumN 49 v
    rw [hid]
    exact Int.le_add_of_nonneg_right hdn
  · intro horth
    change Int.ofNat 49 * sqSumN 49 v = diffSqSumN 49 v
    rw [hid, horth]
    simp
  · intro hd0 a b ha hb
    have hle : diffSqSumN 49 v ≤ 0 := by simpa [hd0]
    have hinner0 : sumN a (fun j => (v a - v j) * (v a - v j)) = 0 :=
      sumN_eq_zero_of_nonneg 49 _
        (fun i => sumN_nonneg i _ (fun j => int_sq_nonneg (v i - v j))) hle a ha
    have hterm0 : (v a - v b) * (v a - v b) = 0 :=
      sumN_eq_zero_of_nonneg a _ (fun j => int_sq_nonneg (v a - v j))
        (by simpa [hinner0]) b hb
    rcases Int.mul_eq_zero.mp hterm0 with hsub | hsub <;> exact Int.sub_eq_zero.mp hsub

theorem cp6_hopf_spectral_gaps :
    (4 * 6 * 7 = 168) ∧ (168 / 4 = 42) ∧ (2 * 7 - 1 = 13) ∧
    (13 * 13 = 169) ∧ (4 * 42 < 169) := by
  decide

/-! This theorem gives the connected kernel-level spine: Grammar re-entry,
the forced sector compiler, exhaustive divisor isolation, the synchronized
four-step Prima Logica/Picard process, and the grouped numerical enclosures. -/
theorem fine_structure_connected_spine :
    tensorProduct theGrammar theGrammar = theGrammar ∧
    dimFrame * dimFrame = 49 ∧
    (∀ v : Nat → Int,
      (sumN 49 v * sumN 49 v ≤ 49 * sqSumN 49 v) ∧
      (sumN 49 v = 0 → 49 * sqSumN 49 v = diffSqSumN 49 v) ∧
      (diffSqSumN 49 v = 0 → ∀ a b, a < 49 → b < a → v a = v b)) ∧
    (4 * 6 * 7 = 168 ∧ 168 / 4 = 42 ∧ 2 * 7 - 1 = 13 ∧ 13 * 13 = 169 ∧ 4 * 42 < 169) ∧
    grammarForcedBasis = ⟨3, 7, 4⟩ ∧
    compileSector grammarForcedBasis .fineStructureBare = .bareInverseCoupling 137 ∧
    compileSector grammarForcedBasis .protonOverElectron =
      .spectralVolumeFactor 6 5 8 168 ∧
    numAxes = 12 ∧ numAtoms = 49 ∧ reconCoeff = 56 ∧
    (4 : ℚ) / 42 = 2 / 21 ∧ (2 : ℚ) / 21 / (3 / 16) = 32 / 63 ∧
    scanL1 = [8] ∧ scanL2 = [28] ∧
    (physicsRun 4 physicsStart).pl.carrier = Sixteen3.total ∧
    (physicsRun 4 physicsStart).pl.history.length = 4 ∧
    boxLo12 ≤ (physicsRun 4 physicsStart).xLo ∧
    (physicsRun 4 physicsStart).xHi ≤ boxHi12 ∧
    (137035999156000 ≤ boxLo12 ∧ boxHi12 ≤ 137035999198000) ∧
    (alphaLo9 * 1000 ≤ boxHDLo ∧ boxHDHi ≤ alphaHi9 * 1000) := by
  have hcomp := grammar_forces_compiler_outputs
  have hphys := physics_four_contraction_and_codata
  have hhd := spectral_l3_codata_certificates
  exact ⟨grammar_self_reentry, by decide, frame_spectral_gap_49,
    cp6_hopf_spectral_gaps, hcomp.1, hcomp.2.1,
    hcomp.2.2.2.2.2.2.1,
    grammar_structural_counts.1, grammar_structural_counts.2.1,
    grammar_structural_counts.2.2.2.1,
    by norm_num [derived_sector_exact_ratios],
    by norm_num [derived_sector_exact_ratios],
    divisor_isolation_unique.1, divisor_isolation_unique.2,
    hphys.1.1, hphys.1.2.2,
    hphys.2.1.1, hphys.2.1.2,
    hphys.2.2.2.2,
    hhd.2.2.2.2⟩

/-! These integer enclosures certify the numerical values and windows stated
for the dressed fine-structure value, Higgs and VEV scales, charge-sum
plateaux, strong coupling, QCD-dressed Z width, weak mixing, and proton/electron
mass ratio. -/

#print axioms grammar_self_reentry
#print axioms imscription_frobenius_reentry
#print axioms finMin_top
#print axioms finMax_bot
#print axioms finMax_top
#print axioms theGrammar_probe_coupling
#print axioms grammar_tensor_reentry
#print axioms grammar_frobenius_reentry
#print axioms sic_49_dual_frame_identity
#print axioms sic_49_dual_frame_scale
#print axioms grammar_partition_counts
#print axioms grammar_structural_counts
#print axioms bare_alpha_inv_triad
#print axioms dim_selection_unique
#print axioms one_le_pow2
#print axioms unique_k_d_b_from_axioms
#print axioms exterior_tower_at_seven
#print axioms reentry_fixed_point_bracket
#print axioms wyler_rational_prefactor
#print axioms compiler_outputs_at_forced_basis
#print axioms exterior_and_fano_values
#print axioms alphaInvReentry_fixed_point
#print axioms alphaInvWyler_pow_four
#print axioms derived_sector_exact_ratios
#print axioms strong_coupling_exact_forms
#print axioms horn_dressing_coefficients
#print axioms all_derived_value_certificates
#print axioms dressed_proton_electron_window
#print axioms spectral_l3_codata_certificates
#print axioms alphaInvReentry_real_bounds
#print axioms alphaInvWyler_real_bounds
#print axioms prefix_append_one
#print axioms append_frame_reassembles
#print axioms append_run_four_values
#print axioms machin_pi_12digit_bounds
#print axioms machin_pi_div_four
#print axioms append_coupled_four_step_certificate
#print axioms belnap_states_on_bloch_sphere
#print axioms pinch_point_on_horn_torus
#print axioms horn_sphere_intersection
#print axioms horn_geometric_dressing_values
#print axioms horn_weierstrass_spinor_identity
#print axioms lichnerowicz_algebraic_coefficients
#print axioms rank_escalation_counts
#print axioms higgs_prefactor_and_quartic_values
#print axioms higgs_regime_windows
#print axioms hornAreaIntegral_eq
#print axioms hornVolumeIntegral_eq
#print axioms volBallEven_closed
#print axioms horn_and_spectral_volume_values
#print axioms horn_a0_regularized
#print axioms horn_a2_regularized
#print axioms horn_R_sq_integral
#print axioms codata_and_loop_residual_values
#print axioms electroweak_rg_integer_decomposition
#print axioms cp6_a4_over_a0_exact
#print axioms pi_12digit_real_bounds
#print axioms loopMapHD_maps_unit_interval
#print axioms loopMapHD_has_fixed_point
#print axioms loopMapHD_lipschitz
#print axioms loopMapHD_exists_unique_fixed_point
#print axioms os2_reflection_positivity_limit
#print axioms os1_covariance_limit
#print axioms os3_permutation_limit
#print axioms os4_exponential_clustering
#print axioms rgIter_reaches_bound_aux
#print axioms rg_reaches_strong_coupling
#print axioms multiscale_gap_persistence_nat
#print axioms higgs_potential_tree_identity
#print axioms electroweak_precision_values
#print axioms cp6_internal_curvature_values
#print axioms pinch_coefficients_from_exterior_ranks
#print axioms sin_sub_mul_cos_bounds
#print axioms half_mul_le_sin
#print axioms horn_pinch_laurent_remainder
#print axioms horn_pinch_hadamard_finite_part
#print axioms horn_R_sq_normalized_cut_formula
#print axioms horn_boundary_integral_expressions
#print axioms sin_sub_cos_helper
#print axioms bdy_kg3_zero_pf
#print axioms bdy_R_kg_zero_pf
#print axioms bdy_Rn_zero_pf
#print axioms canonical_pinch_matches_loop_map
#print axioms pinch_hadamard_finite_part_value
#print axioms pinch_bulk_counterterm_coefficient
#print axioms frame_vacuum_kernel
#print axioms frame_excited_eigenvalue_49
#print axioms frame_rayleigh_identity
#print axioms frame_spectral_gap_49
#print axioms cp6_hopf_spectral_gaps
#print axioms grammar_forces_compiler_outputs
#print axioms divisor_isolation_unique
#print axioms physicsAdvance_preserves_information
#print axioms physics_four_contraction_and_codata
#print axioms fine_structure_connected_spine

end Imscribing.Derivations.FineStructure
