/-
  Imscribing/Uroboraeus/GaussianMoatResolution.lean
  Standalone Lean 4 formalization of:
    1. Imscription 12-axis grammar, 49 primal atoms, Crystal bijection, and CLINK L9
    2. IMASM opcodes and structural protocol closure on all 12 L9 atom type programs
    3. Prima Logica Sixteen3 trilattice, non-commutative re-entry, delta/mu, and wind
    4. Gaussian integers Z[i], normSq, ring-theoretic Gaussian primality, Euclid's lemma
    5. Gaussian Moat predicates, verified K = 1 and K = 2 moat closures from (1 + i),
       and concrete prime chain (1,1) -> ... -> (11,4)
    6. Exact Hodge Bridge (H) reduction theorems to GaussianMoatResolution
-/

namespace ImscribingMoat

-- ============================================================================
-- PART I: 12-Axis Grammar, 49 Primal Atoms, Crystal Address, and CLINK L9
-- ============================================================================

inductive DimAxis where
  | point | surjective | rankEscalation | holographic
  deriving DecidableEq, Repr

inductive BoundaryAxis where
  | branch | cont | moatCross | irreducible | holobound
  deriving DecidableEq, Repr

inductive FunctorAxis where
  | up | functor | adjoint | lrDual
  deriving DecidableEq, Repr

inductive ParityAxis where
  | noSym | superposition | moatParity | fix | pmZ2
  deriving DecidableEq, Repr

inductive CommAxis where
  | det | mixed | bridgeComm
  deriving DecidableEq, Repr

inductive GateAxis where
  | fast | noisy | gateOpen | infiniteExt | mbl
  deriving DecidableEq, Repr

inductive GranAxis where
  | strict | bridgeExist | properSub
  deriving DecidableEq, Repr

inductive BroadcastAxis where
  | andOp | orOp | seqax | broadcast
  deriving DecidableEq, Repr

inductive CritAxis where
  | subcritical | monad | complex | nonHermEP | chaotic
  deriving DecidableEq, Repr

inductive ChirAxis where
  | periodic | s2 | tempd2 | infiniteStitch
  deriving DecidableEq, Repr

inductive StoichAxis where
  | oneToOne | same | moatBridge
  deriving DecidableEq, Repr

inductive WindAxis where
  | zero | z2 | zwind | braid
  deriving DecidableEq, Repr

def DimAxis.toNat : DimAxis → Nat
  | .point => 0 | .surjective => 1 | .rankEscalation => 2 | .holographic => 3

def DimAxis.ofNat? : Nat → Option DimAxis
  | 0 => some .point | 1 => some .surjective | 2 => some .rankEscalation | 3 => some .holographic | _ => none

def BoundaryAxis.toNat : BoundaryAxis → Nat
  | .branch => 0 | .cont => 1 | .moatCross => 2 | .irreducible => 3 | .holobound => 4

def BoundaryAxis.ofNat? : Nat → Option BoundaryAxis
  | 0 => some .branch | 1 => some .cont | 2 => some .moatCross | 3 => some .irreducible | 4 => some .holobound | _ => none

def FunctorAxis.toNat : FunctorAxis → Nat
  | .up => 0 | .functor => 1 | .adjoint => 2 | .lrDual => 3

def FunctorAxis.ofNat? : Nat → Option FunctorAxis
  | 0 => some .up | 1 => some .functor | 2 => some .adjoint | 3 => some .lrDual | _ => none

def ParityAxis.toNat : ParityAxis → Nat
  | .noSym => 0 | .superposition => 1 | .moatParity => 2 | .fix => 3 | .pmZ2 => 4

def ParityAxis.ofNat? : Nat → Option ParityAxis
  | 0 => some .noSym | 1 => some .superposition | 2 => some .moatParity | 3 => some .fix | 4 => some .pmZ2 | _ => none

def CommAxis.toNat : CommAxis → Nat
  | .det => 0 | .mixed => 1 | .bridgeComm => 2

def CommAxis.ofNat? : Nat → Option CommAxis
  | 0 => some .det | 1 => some .mixed | 2 => some .bridgeComm | _ => none

def GateAxis.toNat : GateAxis → Nat
  | .fast => 0 | .noisy => 1 | .gateOpen => 2 | .infiniteExt => 3 | .mbl => 4

def GateAxis.ofNat? : Nat → Option GateAxis
  | 0 => some .fast | 1 => some .noisy | 2 => some .gateOpen | 3 => some .infiniteExt | 4 => some .mbl | _ => none

def GranAxis.toNat : GranAxis → Nat
  | .strict => 0 | .bridgeExist => 1 | .properSub => 2

def GranAxis.ofNat? : Nat → Option GranAxis
  | 0 => some .strict | 1 => some .bridgeExist | 2 => some .properSub | _ => none

def BroadcastAxis.toNat : BroadcastAxis → Nat
  | .andOp => 0 | .orOp => 1 | .seqax => 2 | .broadcast => 3

def BroadcastAxis.ofNat? : Nat → Option BroadcastAxis
  | 0 => some .andOp | 1 => some .orOp | 2 => some .seqax | 3 => some .broadcast | _ => none

def CritAxis.toNat : CritAxis → Nat
  | .subcritical => 0 | .monad => 1 | .complex => 2 | .nonHermEP => 3 | .chaotic => 4

def CritAxis.ofNat? : Nat → Option CritAxis
  | 0 => some .subcritical | 1 => some .monad | 2 => some .complex | 3 => some .nonHermEP | 4 => some .chaotic | _ => none

def ChirAxis.toNat : ChirAxis → Nat
  | .periodic => 0 | .s2 => 1 | .tempd2 => 2 | .infiniteStitch => 3

def ChirAxis.ofNat? : Nat → Option ChirAxis
  | 0 => some .periodic | 1 => some .s2 | 2 => some .tempd2 | 3 => some .infiniteStitch | _ => none

def StoichAxis.toNat : StoichAxis → Nat
  | .oneToOne => 0 | .same => 1 | .moatBridge => 2

def StoichAxis.ofNat? : Nat → Option StoichAxis
  | 0 => some .oneToOne | 1 => some .same | 2 => some .moatBridge | _ => none

def WindAxis.toNat : WindAxis → Nat
  | .zero => 0 | .z2 => 1 | .zwind => 2 | .braid => 3

def WindAxis.ofNat? : Nat → Option WindAxis
  | 0 => some .zero | 1 => some .z2 | 2 => some .zwind | 3 => some .braid | _ => none

private theorem dim_rt       (a : DimAxis)       : DimAxis.ofNat? a.toNat = some a       := by cases a <;> rfl
private theorem bound_rt     (a : BoundaryAxis)  : BoundaryAxis.ofNat? a.toNat = some a  := by cases a <;> rfl
private theorem func_rt      (a : FunctorAxis)   : FunctorAxis.ofNat? a.toNat = some a   := by cases a <;> rfl
private theorem par_rt       (a : ParityAxis)    : ParityAxis.ofNat? a.toNat = some a    := by cases a <;> rfl
private theorem comm_rt      (a : CommAxis)      : CommAxis.ofNat? a.toNat = some a      := by cases a <;> rfl
private theorem gate_rt      (a : GateAxis)      : GateAxis.ofNat? a.toNat = some a      := by cases a <;> rfl
private theorem gran_rt      (a : GranAxis)      : GranAxis.ofNat? a.toNat = some a      := by cases a <;> rfl
private theorem broad_rt     (a : BroadcastAxis) : BroadcastAxis.ofNat? a.toNat = some a := by cases a <;> rfl
private theorem crit_rt      (a : CritAxis)      : CritAxis.ofNat? a.toNat = some a      := by cases a <;> rfl
private theorem chir_rt      (a : ChirAxis)      : ChirAxis.ofNat? a.toNat = some a      := by cases a <;> rfl
private theorem stoich_rt    (a : StoichAxis)    : StoichAxis.ofNat? a.toNat = some a    := by cases a <;> rfl
private theorem wind_rt      (a : WindAxis)      : WindAxis.ofNat? a.toNat = some a      := by cases a <;> rfl

structure Imscription where
  dim    : DimAxis
  bound  : BoundaryAxis
  func   : FunctorAxis
  par    : ParityAxis
  comm   : CommAxis
  gate   : GateAxis
  gran   : GranAxis
  broad  : BroadcastAxis
  crit   : CritAxis
  chir   : ChirAxis
  stoich : StoichAxis
  wind   : WindAxis
  deriving DecidableEq, Repr

/-- The Grammar: ⟨𐑼; 𐑰; 𐑑; 𐑹; 𐑐; 𐑧; 𐑔; 𐑠; ⊙; 𐑫; 𐑙; 𐑭⟩ -/
def theGrammar : Imscription :=
  { dim := .rankEscalation, bound := .cont, func := .functor, par := .pmZ2
    comm := .bridgeComm, gate := .gateOpen, gran := .bridgeExist, broad := .seqax
    crit := .monad, chir := .infiniteStitch, stoich := .oneToOne, wind := .zwind }

/-- CLINK L8 (The Organism): ⟨𐑦𐑸𐑾𐑹𐑐𐑧𐑲𐑵⊙𐑫𐑳𐑟⟩ -/
def clinkL8 : Imscription :=
  { dim := .holographic, bound := .holobound, func := .lrDual, par := .pmZ2
    comm := .bridgeComm, gate := .gateOpen, gran := .properSub, broad := .broadcast
    crit := .monad, chir := .infiniteStitch, stoich := .moatBridge, wind := .braid }

/-- CLINK L9 (Gaussian Moat Resolution): ⟨𐑛𐑥𐑑𐑬𐑐𐑪𐑔𐑝⊙𐑫𐑳𐑭⟩ -/
def clinkL9 : Imscription :=
  { dim := .point, bound := .moatCross, func := .functor, par := .moatParity
    comm := .bridgeComm, gate := .infiniteExt, gran := .bridgeExist, broad := .andOp
    crit := .monad, chir := .infiniteStitch, stoich := .moatBridge, wind := .zwind }

/-- Lean tuple tensorProduct: coordinate-wise min on ≺ (par) and ⋈ (comm), max on the other 10 axes. -/
def tensorProduct (a b : Imscription) : Imscription :=
  { dim    := if a.dim.toNat ≤ b.dim.toNat then b.dim else a.dim
    bound  := if a.bound.toNat ≤ b.bound.toNat then b.bound else a.bound
    func   := if a.func.toNat ≤ b.func.toNat then b.func else a.func
    par    := if a.par.toNat ≤ b.par.toNat then a.par else b.par
    comm   := if a.comm.toNat ≤ b.comm.toNat then a.comm else b.comm
    gate   := if a.gate.toNat ≤ b.gate.toNat then b.gate else a.gate
    gran   := if a.gran.toNat ≤ b.gran.toNat then b.gran else a.gran
    broad  := if a.broad.toNat ≤ b.broad.toNat then b.broad else a.broad
    crit   := if a.crit.toNat ≤ b.crit.toNat then b.crit else a.crit
    chir   := if a.chir.toNat ≤ b.chir.toNat then b.chir else a.chir
    stoich := if a.stoich.toNat ≤ b.stoich.toNat then b.stoich else a.stoich
    wind   := if a.wind.toNat ≤ b.wind.toNat then b.wind else a.wind }

def primitiveDistance (a b : Imscription) : Nat :=
  (if a.dim = b.dim then 0 else 1) +
  (if a.bound = b.bound then 0 else 1) +
  (if a.func = b.func then 0 else 1) +
  (if a.par = b.par then 0 else 1) +
  (if a.comm = b.comm then 0 else 1) +
  (if a.gate = b.gate then 0 else 1) +
  (if a.gran = b.gran then 0 else 1) +
  (if a.broad = b.broad then 0 else 1) +
  (if a.crit = b.crit then 0 else 1) +
  (if a.chir = b.chir then 0 else 1) +
  (if a.stoich = b.stoich then 0 else 1) +
  (if a.wind = b.wind then 0 else 1)

theorem tensorProduct_theGrammar_self :
    tensorProduct theGrammar theGrammar = theGrammar := by rfl

theorem tensorProduct_clinkL9_self :
    tensorProduct clinkL9 clinkL9 = clinkL9 := by rfl

theorem primitiveDistance_theGrammar_clinkL9 :
    primitiveDistance theGrammar clinkL9 = 6 := by rfl

theorem primitiveDistance_clinkL8_clinkL9 :
    primitiveDistance clinkL8 clinkL9 = 8 := by rfl

theorem crystal_total_size : 3 ^ 3 * 4 ^ 5 * 5 ^ 4 = 17280000 := by rfl

theorem primal_atom_count : 4 + 5 + 4 + 5 + 3 + 5 + 3 + 4 + 5 + 4 + 3 + 4 = 49 := by rfl

def crystalI3 (x : Imscription) : Nat :=
  9 * x.comm.toNat + 3 * x.gran.toNat + x.stoich.toNat

def crystalI4 (x : Imscription) : Nat :=
  256 * x.dim.toNat + 64 * x.func.toNat + 16 * x.broad.toNat + 4 * x.chir.toNat + x.wind.toNat

def crystalI5 (x : Imscription) : Nat :=
  125 * x.bound.toNat + 25 * x.par.toNat + 5 * x.gate.toNat + x.crit.toNat

def crystalAddr (x : Imscription) : Nat :=
  crystalI3 x + 27 * crystalI4 x + 27 * 1024 * crystalI5 x

def crystalDecodeParts (i3 i4 i5 : Nat) : Option Imscription :=
  match StoichAxis.ofNat? (i3 % 3),
        GranAxis.ofNat? ((i3 / 3) % 3),
        CommAxis.ofNat? ((i3 / 3) / 3),
        WindAxis.ofNat? (i4 % 4),
        ChirAxis.ofNat? ((i4 / 4) % 4),
        BroadcastAxis.ofNat? (((i4 / 4) / 4) % 4),
        FunctorAxis.ofNat? ((((i4 / 4) / 4) / 4) % 4),
        DimAxis.ofNat? ((((i4 / 4) / 4) / 4) / 4),
        CritAxis.ofNat? (i5 % 5),
        GateAxis.ofNat? ((i5 / 5) % 5),
        ParityAxis.ofNat? (((i5 / 5) / 5) % 5),
        BoundaryAxis.ofNat? (((i5 / 5) / 5) / 5) with
  | some st, some gr, some co, some wi, some ch, some br, some fu, some di,
    some cr, some ga, some pa, some bo =>
      some { dim := di, bound := bo, func := fu, par := pa, comm := co, gate := ga
             gran := gr, broad := br, crit := cr, chir := ch, stoich := st, wind := wi }
  | _, _, _, _, _, _, _, _, _, _, _, _ => none

def crystalDecode (n : Nat) : Option Imscription :=
  if n < 17280000 then
    crystalDecodeParts (n % 27) ((n / 27) % 1024) ((n / 27) / 1024)
  else none

theorem crystalAddr_clinkL9 : crystalAddr clinkL9 = 8738897 := by rfl

theorem crystalDecode_clinkL9 : crystalDecode 8738897 = some clinkL9 := by rfl

private theorem div_mod_3 (q r : Nat) (hr : r < 3) :
    (r + 3 * q) / 3 = q ∧ (r + 3 * q) % 3 = r := by
  have h1 := Nat.div_add_mod (r + 3 * q) 3
  have h2 : (r + 3 * q) % 3 < 3 := Nat.mod_lt _ (by decide)
  omega

private theorem div_mod_4 (q r : Nat) (hr : r < 4) :
    (r + 4 * q) / 4 = q ∧ (r + 4 * q) % 4 = r := by
  have h1 := Nat.div_add_mod (r + 4 * q) 4
  have h2 : (r + 4 * q) % 4 < 4 := Nat.mod_lt _ (by decide)
  omega

private theorem div_mod_5 (q r : Nat) (hr : r < 5) :
    (r + 5 * q) / 5 = q ∧ (r + 5 * q) % 5 = r := by
  have h1 := Nat.div_add_mod (r + 5 * q) 5
  have h2 : (r + 5 * q) % 5 < 5 := Nat.mod_lt _ (by decide)
  omega

private theorem div_mod_27 (q r : Nat) (hr : r < 27) :
    (r + 27 * q) / 27 = q ∧ (r + 27 * q) % 27 = r := by
  have h1 := Nat.div_add_mod (r + 27 * q) 27
  have h2 : (r + 27 * q) % 27 < 27 := Nat.mod_lt _ (by decide)
  omega

private theorem div_mod_1024 (q r : Nat) (hr : r < 1024) :
    (r + 1024 * q) / 1024 = q ∧ (r + 1024 * q) % 1024 = r := by
  have h1 := Nat.div_add_mod (r + 1024 * q) 1024
  have h2 : (r + 1024 * q) % 1024 < 1024 := Nat.mod_lt _ (by decide)
  omega

theorem crystalAddr_lt (x : Imscription) : crystalAddr x < 17280000 := by
  have h1 : x.dim.toNat < 4 := by cases x.dim <;> decide
  have h2 : x.bound.toNat < 5 := by cases x.bound <;> decide
  have h3 : x.func.toNat < 4 := by cases x.func <;> decide
  have h4 : x.par.toNat < 5 := by cases x.par <;> decide
  have h5 : x.comm.toNat < 3 := by cases x.comm <;> decide
  have h6 : x.gate.toNat < 5 := by cases x.gate <;> decide
  have h7 : x.gran.toNat < 3 := by cases x.gran <;> decide
  have h8 : x.broad.toNat < 4 := by cases x.broad <;> decide
  have h9 : x.crit.toNat < 5 := by cases x.crit <;> decide
  have h10 : x.chir.toNat < 4 := by cases x.chir <;> decide
  have h11 : x.stoich.toNat < 3 := by cases x.stoich <;> decide
  have h12 : x.wind.toNat < 4 := by cases x.wind <;> decide
  unfold crystalAddr crystalI3 crystalI4 crystalI5
  omega

theorem crystal_roundtrip (x : Imscription) : crystalDecode (crystalAddr x) = some x := by
  have h1 : x.dim.toNat < 4 := by cases x.dim <;> decide
  have h2 : x.bound.toNat < 5 := by cases x.bound <;> decide
  have h3 : x.func.toNat < 4 := by cases x.func <;> decide
  have h4 : x.par.toNat < 5 := by cases x.par <;> decide
  have h5 : x.comm.toNat < 3 := by cases x.comm <;> decide
  have h6 : x.gate.toNat < 5 := by cases x.gate <;> decide
  have h7 : x.gran.toNat < 3 := by cases x.gran <;> decide
  have h8 : x.broad.toNat < 4 := by cases x.broad <;> decide
  have h9 : x.crit.toNat < 5 := by cases x.crit <;> decide
  have h10 : x.chir.toNat < 4 := by cases x.chir <;> decide
  have h11 : x.stoich.toNat < 3 := by cases x.stoich <;> decide
  have h12 : x.wind.toNat < 4 := by cases x.wind <;> decide
  have hlt : crystalAddr x < 17280000 := crystalAddr_lt x
  unfold crystalDecode
  rw [if_pos hlt]
  have hi3 : crystalI3 x < 27 := by unfold crystalI3; omega
  have hi4 : crystalI4 x < 1024 := by unfold crystalI4; omega
  have haddr : crystalAddr x = crystalI3 x + 27 * (crystalI4 x + 1024 * crystalI5 x) := by
    unfold crystalAddr; omega
  rw [haddr]
  have d27 := div_mod_27 (crystalI4 x + 1024 * crystalI5 x) (crystalI3 x) hi3
  rw [d27.1, d27.2]
  have d1024 := div_mod_1024 (crystalI5 x) (crystalI4 x) hi4
  rw [d1024.1, d1024.2]
  unfold crystalDecodeParts crystalI3 crystalI4 crystalI5
  have e3 : 9 * x.comm.toNat + 3 * x.gran.toNat + x.stoich.toNat =
      x.stoich.toNat + 3 * (x.gran.toNat + 3 * x.comm.toNat) := by omega
  have d3a := div_mod_3 (x.gran.toNat + 3 * x.comm.toNat) x.stoich.toNat h11
  have d3b := div_mod_3 x.comm.toNat x.gran.toNat h7
  rw [e3, d3a.1, d3a.2, d3b.1, d3b.2]
  have e4 : 256 * x.dim.toNat + 64 * x.func.toNat + 16 * x.broad.toNat + 4 * x.chir.toNat + x.wind.toNat =
      x.wind.toNat + 4 * (x.chir.toNat + 4 * (x.broad.toNat + 4 * (x.func.toNat + 4 * x.dim.toNat))) := by omega
  have d4a := div_mod_4 (x.chir.toNat + 4 * (x.broad.toNat + 4 * (x.func.toNat + 4 * x.dim.toNat))) x.wind.toNat h12
  have d4b := div_mod_4 (x.broad.toNat + 4 * (x.func.toNat + 4 * x.dim.toNat)) x.chir.toNat h10
  have d4c := div_mod_4 (x.func.toNat + 4 * x.dim.toNat) x.broad.toNat h8
  have d4d := div_mod_4 x.dim.toNat x.func.toNat h3
  rw [e4, d4a.1, d4a.2, d4b.1, d4b.2, d4c.1, d4c.2, d4d.1, d4d.2]
  have e5 : 125 * x.bound.toNat + 25 * x.par.toNat + 5 * x.gate.toNat + x.crit.toNat =
      x.crit.toNat + 5 * (x.gate.toNat + 5 * (x.par.toNat + 5 * x.bound.toNat)) := by omega
  have d5a := div_mod_5 (x.gate.toNat + 5 * (x.par.toNat + 5 * x.bound.toNat)) x.crit.toNat h9
  have d5b := div_mod_5 (x.par.toNat + 5 * x.bound.toNat) x.gate.toNat h6
  have d5c := div_mod_5 x.bound.toNat x.par.toNat h4
  rw [e5, d5a.1, d5a.2, d5b.1, d5b.2, d5c.1, d5c.2]
  rw [stoich_rt, gran_rt, comm_rt, wind_rt, chir_rt, broad_rt, func_rt, dim_rt,
      crit_rt, gate_rt, par_rt, bound_rt]

-- ============================================================================
-- PART II: IMASM Opcode Alphabet & Protocol Closure of L9 Atom Programs
-- ============================================================================

inductive Opcode where
  | vinit | tanch | afwd | arev | clink | imscrib
  | fsplit | ffuse | evalt | evalf | engagr | ifix
  deriving DecidableEq, Repr

def Opcode.isWork : Opcode → Bool
  | .afwd | .arev | .clink | .evalt | .evalf | .engagr | .ifix => true
  | .vinit | .tanch | .imscrib | .fsplit | .ffuse => false

def protocolCloseAux (depth : Nat) (seenPair hasWork : Bool) : List Opcode → Bool
  | [] => (depth == 0) && seenPair && hasWork
  | op :: rest =>
    match op with
    | .fsplit => protocolCloseAux (depth + 1) seenPair hasWork rest
    | .ffuse  =>
      if depth == 0 then false
      else protocolCloseAux (depth - 1) true hasWork rest
    | _ =>
      let w := hasWork || ((0 < depth) && op.isWork)
      protocolCloseAux depth seenPair w rest

def protocolClosesT (prog : List Opcode) : Bool :=
  protocolCloseAux 0 false false prog

/-- Exact IMASM type programs of the 12 atoms in CLINK L9 (Section 2.1). -/
def l9AtomPrograms : List (String × List Opcode) :=
  [ ("Point (𐑛)",           [.vinit, .fsplit, .afwd, .evalt, .arev, .evalf, .engagr, .ffuse, .clink, .imscrib, .ifix, .tanch])
  , ("Moat-Cross (𐑥)",      [.vinit, .fsplit, .afwd, .evalt, .arev, .evalf, .clink, .engagr, .imscrib, .ffuse, .ifix, .tanch])
  , ("Functor (𐑑)",         [.vinit, .fsplit, .afwd, .evalt, .clink, .imscrib, .arev, .evalf, .engagr, .ffuse, .ifix, .tanch])
  , ("Moat-Parity (𐑬)",     [.vinit, .afwd, .fsplit, .evalt, .clink, .ifix, .evalf, .arev, .engagr, .ffuse, .imscrib, .tanch])
  , ("Bridge-Comm (𐑐)",     [.vinit, .fsplit, .afwd, .evalt, .arev, .evalf, .engagr, .clink, .imscrib, .ffuse, .ifix, .tanch])
  , ("Infinite-Ext (𐑪)",    [.vinit, .fsplit, .afwd, .evalt, .clink, .arev, .evalf, .clink, .engagr, .ffuse, .imscrib, .ifix, .tanch])
  , ("Bridge-Exist (𐑔)",    [.vinit, .fsplit, .afwd, .evalt, .clink, .imscrib, .arev, .evalf, .engagr, .ifix, .ffuse, .tanch])
  , ("AND (𐑝)",             [.vinit, .fsplit, .afwd, .evalt, .clink, .arev, .evalf, .engagr, .ffuse, .imscrib, .ifix, .tanch])
  , ("Monad (⊙)",           [.vinit, .fsplit, .afwd, .evalt, .arev, .evalf, .clink, .imscrib, .engagr, .ffuse, .ifix, .tanch])
  , ("Infinite Stitch (𐑫)", [.vinit, .afwd, .fsplit, .evalt, .evalf, .engagr, .clink, .imscrib, .ifix, .ffuse, .tanch])
  , ("Moat-Bridge (𐑳)",     [.vinit, .fsplit, .afwd, .evalt, .arev, .evalf, .clink, .imscrib, .engagr, .ffuse, .ifix, .tanch])
  , ("ZWIND (𐑭)",           [.vinit, .fsplit, .afwd, .evalt, .arev, .evalf, .clink, .imscrib, .engagr, .ffuse, .ifix, .tanch])
  ]

theorem l9_atoms_protocol_close_T :
    l9AtomPrograms.all (fun entry => protocolClosesT entry.2) = true := by decide

-- ============================================================================
-- PART III: Prima Logica Sixteen3 Trilattice, Re-Entry, Split/Fuse, and Wind
-- ============================================================================

structure Sixteen3 where
  hasN : Bool
  hasT : Bool
  hasF : Bool
  hasB : Bool
  deriving DecidableEq, Repr

namespace Sixteen3

def unmarked : Sixteen3 := ⟨false, false, false, false⟩
def onlyN    : Sixteen3 := ⟨true,  false, false, false⟩
def onlyT    : Sixteen3 := ⟨false, true,  false, false⟩
def onlyF    : Sixteen3 := ⟨false, false, true,  false⟩
def onlyB    : Sixteen3 := ⟨false, false, false, true⟩
def complete : Sixteen3 := ⟨true,  true,  true,  true⟩

private def bImp (a b : Bool) : Bool := (!a) || b

def le_i (x y : Sixteen3) : Bool :=
  bImp x.hasN y.hasN && bImp x.hasT y.hasT && bImp x.hasF y.hasF && bImp x.hasB y.hasB

def le_t (x y : Sixteen3) : Bool :=
  bImp y.hasN x.hasN && bImp x.hasT y.hasT && bImp y.hasF x.hasF && bImp x.hasB y.hasB

def le_f (x y : Sixteen3) : Bool :=
  bImp y.hasN x.hasN && bImp y.hasT x.hasT && bImp x.hasF y.hasF && bImp x.hasB y.hasB

def join_i (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN || y.hasN, x.hasT || y.hasT, x.hasF || y.hasF, x.hasB || y.hasB⟩

def meet_i (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN && y.hasN, x.hasT && y.hasT, x.hasF && y.hasF, x.hasB && y.hasB⟩

def join_t (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN && y.hasN, x.hasT || y.hasT, x.hasF && y.hasF, x.hasB || y.hasB⟩

def meet_t (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN || y.hasN, x.hasT && y.hasT, x.hasF || y.hasF, x.hasB && y.hasB⟩

def join_f (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN && y.hasN, x.hasT && y.hasT, x.hasF || y.hasF, x.hasB || y.hasB⟩

def meet_f (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN || y.hasN, x.hasT || y.hasT, x.hasF && y.hasF, x.hasB && y.hasB⟩

def inc (a b : Sixteen3) : Sixteen3 :=
  ⟨b.hasN, a.hasT, b.hasF, true⟩

def delta (x : Sixteen3) : Sixteen3 × Sixteen3 × Sixteen3 :=
  ( ⟨x.hasN, false, false, false⟩
  , ⟨false, x.hasT, false, x.hasB⟩
  , ⟨false, false, x.hasF, x.hasB⟩ )

def mu (t : Sixteen3 × Sixteen3 × Sixteen3) : Sixteen3 :=
  ⟨t.1.hasN, t.2.1.hasT, t.2.2.hasF, t.2.1.hasB && t.2.2.hasB⟩

def wind (x : Sixteen3) : Sixteen3 :=
  if !x.hasN then ⟨true, x.hasT, x.hasF, x.hasB⟩
  else if !x.hasT then ⟨x.hasN, true, x.hasF, x.hasB⟩
  else if !x.hasF then ⟨x.hasN, x.hasT, true, x.hasB⟩
  else if !x.hasB then ⟨x.hasN, x.hasT, x.hasF, true⟩
  else x

def heldClosure (x : Sixteen3) : Sixteen3 :=
  ⟨x.hasN, x.hasT, x.hasF, true⟩

theorem mu_delta_id (x : Sixteen3) : mu (delta x) = x := by
  cases x with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem inc_noncomm : inc onlyN onlyT ≠ inc onlyT onlyN := by decide

theorem inc_diag_idem (x : Sixteen3) :
    inc (inc x x) (inc x x) = inc x x := by
  cases x with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem inc_diag_nonempty (x : Sixteen3) : inc x x ≠ unmarked := by
  cases x with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem wind_extensive (x : Sixteen3) : le_i x (wind x) = true := by
  cases x with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem wind_monotone (x y : Sixteen3) (h : le_i x y = true) :
    le_i (wind x) (wind y) = true := by
  cases x with
  | mk a1 b1 c1 d1 =>
    cases y with
    | mk a2 b2 c2 d2 =>
      cases a1 <;> cases b1 <;> cases c1 <;> cases d1 <;>
      cases a2 <;> cases b2 <;> cases c2 <;> cases d2 <;>
      revert h <;> decide

theorem wind_four_complete (x : Sixteen3) :
    wind (wind (wind (wind x))) = complete := by
  cases x with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem wind_fixed_iff (x : Sixteen3) : wind x = x ↔ x = complete := by
  cases x with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem heldClosure_fixed_iff (x : Sixteen3) :
    heldClosure x = x ↔ x.hasB = true := by
  cases x with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> decide

end Sixteen3

-- ============================================================================
-- PART IV: Gaussian Integers Z[i], Norm, Primality, and Arithmetic Theory
-- ============================================================================

structure GInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GInt

def zero  : GInt := ⟨0, 0⟩
def one   : GInt := ⟨1, 0⟩
def iUnit : GInt := ⟨0, 1⟩

def add  (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
def neg  (a : GInt)   : GInt := ⟨-a.re, -a.im⟩
def sub  (a b : GInt) : GInt := ⟨a.re - b.re, a.im - b.im⟩
def mul  (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def conj (a : GInt)   : GInt := ⟨a.re, -a.im⟩

instance : Zero GInt := ⟨GInt.zero⟩
instance : One  GInt := ⟨GInt.one⟩
instance : Add  GInt := ⟨GInt.add⟩
instance : Neg  GInt := ⟨GInt.neg⟩
instance : Sub  GInt := ⟨GInt.sub⟩
instance : Mul  GInt := ⟨GInt.mul⟩

theorem ext {a b : GInt} (h1 : a.re = b.re) (h2 : a.im = b.im) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

def normSq (z : GInt) : Nat :=
  z.re.natAbs * z.re.natAbs + z.im.natAbs * z.im.natAbs

def distSq (z w : GInt) : Nat :=
  normSq (z - w)

private theorem normSq_coe (z : GInt) :
    Int.ofNat (normSq z) = z.re * z.re + z.im * z.im := by
  unfold normSq
  cases z.re <;> cases z.im <;> rfl

private theorem int_sq_sub (x y : Int) :
    (x - y) * (x - y) = x * x + y * y - (x * y + x * y) := by
  simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.mul_neg, Int.neg_mul, Int.neg_neg]
  rw [Int.mul_comm y x]
  omega

private theorem int_sq_add (x y : Int) :
    (x + y) * (x + y) = x * x + y * y + (x * y + x * y) := by
  simp only [Int.add_mul, Int.mul_add]
  rw [Int.mul_comm y x]
  omega

theorem normSq_mul (a b : GInt) : normSq (a * b) = normSq a * normSq b := by
  apply Int.ofNat.inj
  have hL : Int.ofNat (normSq (a * b)) =
      (a.re * b.re - a.im * b.im) * (a.re * b.re - a.im * b.im) +
      (a.re * b.im + a.im * b.re) * (a.re * b.im + a.im * b.re) := normSq_coe (a * b)
  have hR : Int.ofNat (normSq a * normSq b) =
      (a.re * a.re + a.im * a.im) * (b.re * b.re + b.im * b.im) := by
    change Int.ofNat (normSq a) * Int.ofNat (normSq b) = _
    rw [normSq_coe a, normSq_coe b]
  rw [hL, hR, int_sq_sub, int_sq_add]
  have p1 : (a.re * b.re) * (a.re * b.re) = (a.re * a.re) * (b.re * b.re) := by ac_rfl
  have p2 : (a.im * b.im) * (a.im * b.im) = (a.im * a.im) * (b.im * b.im) := by ac_rfl
  have p3 : (a.re * b.im) * (a.re * b.im) = (a.re * a.re) * (b.im * b.im) := by ac_rfl
  have p4 : (a.im * b.re) * (a.im * b.re) = (a.im * a.im) * (b.re * b.re) := by ac_rfl
  have p5 : (a.re * b.re) * (a.im * b.im) = (a.re * b.im) * (a.im * b.re) := by ac_rfl
  rw [p1, p2, p3, p4, p5]
  simp only [Int.add_mul, Int.mul_add]
  omega

theorem normSq_one  : normSq 1 = 1 := by rfl
theorem normSq_zero : normSq 0 = 0 := by rfl

theorem normSq_eq_zero_iff (z : GInt) : normSq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    unfold normSq at h
    have h1 : z.re.natAbs * z.re.natAbs = 0 := by omega
    have h2 : z.im.natAbs * z.im.natAbs = 0 := by omega
    have hr : z.re.natAbs = 0 := by
      cases hr' : z.re.natAbs with
      | zero => rfl
      | succ _ => rw [hr', Nat.mul_succ] at h1; omega
    have hi : z.im.natAbs = 0 := by
      cases hi' : z.im.natAbs with
      | zero => rfl
      | succ _ => rw [hi', Nat.mul_succ] at h2; omega
    have hz1 : z.re = 0 := by
      cases hzre : z.re with
      | ofNat n => rw [hzre] at hr; change n = 0 at hr; subst hr; rfl
      | negSucc n => rw [hzre] at hr; change n + 1 = 0 at hr; omega
    have hz2 : z.im = 0 := by
      cases hzim : z.im with
      | ofNat n => rw [hzim] at hi; change n = 0 at hi; subst hi; rfl
      | negSucc n => rw [hzim] at hi; change n + 1 = 0 at hi; omega
    exact ext hz1 hz2
  · intro h; subst h; rfl

theorem normSq_conj (z : GInt) : normSq (conj z) = normSq z := by
  unfold normSq conj
  have h : (-z.im).natAbs = z.im.natAbs := by
    cases z.im with | ofNat n => cases n <;> rfl | negSucc _ => rfl
  rw [h]

theorem normSq_neg (z : GInt) : normSq (-z) = normSq z := by
  change normSq (GInt.neg z) = normSq z
  unfold normSq GInt.neg
  have h1 : (-z.re).natAbs = z.re.natAbs := by
    cases z.re with | ofNat n => cases n <;> rfl | negSucc _ => rfl
  have h2 : (-z.im).natAbs = z.im.natAbs := by
    cases z.im with | ofNat n => cases n <;> rfl | negSucc _ => rfl
  rw [h1, h2]

theorem mul_conj (z : GInt) : z * conj z = ⟨Int.ofNat (normSq z), 0⟩ := by
  apply ext
  · change z.re * z.re - z.im * (-z.im) = Int.ofNat (normSq z)
    rw [normSq_coe z, Int.mul_neg, Int.sub_eq_add_neg, Int.neg_neg]
  · change z.re * (-z.im) + z.im * z.re = 0
    rw [Int.mul_neg, Int.mul_comm z.im z.re]
    omega

theorem conj_mul (a b : GInt) : conj (a * b) = conj a * conj b := by
  apply ext
  · change a.re * b.re - a.im * b.im = a.re * b.re - (-a.im) * (-b.im)
    simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  · change -(a.re * b.im + a.im * b.re) = a.re * (-b.im) + (-a.im) * b.re
    simp only [Int.mul_neg, Int.neg_mul]
    omega

theorem conj_conj (a : GInt) : conj (conj a) = a := by
  apply ext <;> change _ = _
  · rfl
  · exact Int.neg_neg a.im

theorem mul_assoc (a b c : GInt) : (a * b) * c = a * (b * c) := by
  apply ext
  · change (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im =
           a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re)
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_assoc]
    omega
  · change (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re =
           a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im)
    simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add, Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.mul_assoc]
    omega

theorem mul_one (a : GInt) : a * 1 = a := by
  apply ext
  · change a.re * 1 - a.im * 0 = a.re; omega
  · change a.re * 0 + a.im * 1 = a.im; omega

theorem one_mul (a : GInt) : 1 * a = a := by
  apply ext
  · change 1 * a.re - 0 * a.im = a.re; omega
  · change 1 * a.im + 0 * a.re = a.im; omega

theorem neg_mul (a b : GInt) : (-a) * b = -(a * b) := by
  apply ext
  · change (-a.re) * b.re - (-a.im) * b.im = -(a.re * b.re - a.im * b.im)
    simp only [Int.neg_mul]; omega
  · change (-a.re) * b.im + (-a.im) * b.re = -(a.re * b.im + a.im * b.re)
    simp only [Int.neg_mul]; omega

theorem neg_neg (a : GInt) : -(-a) = a := by
  apply ext <;> exact Int.neg_neg _

private theorem iUnit_mul (r m : Int) :
    iUnit * (⟨r, m⟩ : GInt) = ⟨-m, r⟩ := by
  apply ext
  · change 0 * r - 1 * m = -m; rw [Int.zero_mul, Int.one_mul, Int.zero_sub]
  · change 0 * m + 1 * r = r; rw [Int.zero_mul, Int.one_mul, Int.zero_add]

def IsUnit (u : GInt) : Prop := ∃ v : GInt, u * v = 1

private theorem nat_mul_eq_one {a b : Nat} (h : a * b = 1) : a = 1 ∧ b = 1 := by
  cases a with
  | zero => rw [Nat.zero_mul] at h; cases h
  | succ a' =>
    cases a' with
    | zero => rw [Nat.one_mul] at h; exact ⟨rfl, h⟩
    | succ a'' =>
      cases b with
      | zero => rw [Nat.mul_zero] at h; cases h
      | succ b' => rw [Nat.mul_succ] at h; omega

theorem isUnit_iff_normSq_eq_one (u : GInt) : IsUnit u ↔ normSq u = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    have hmul : normSq (u * v) = normSq u * normSq v := normSq_mul u v
    rw [hv, normSq_one] at hmul
    exact (nat_mul_eq_one hmul.symm).1
  · intro hn
    refine ⟨conj u, ?_⟩
    rw [mul_conj u, hn]
    rfl

/-- Exact algebraic irreducibility in Z[i]. -/
def IsGaussianPrime (p : GInt) : Prop :=
  ¬ IsUnit p ∧ p ≠ 0 ∧ ∀ a b : GInt, p = a * b → IsUnit a ∨ IsUnit b

def NatPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

private theorem nat_mul_le_left (b : Nat) {x y : Nat} (h : x ≤ y) : b * x ≤ b * y := by
  have hy : y = x + (y - x) := by omega
  rw [hy, Nat.left_distrib]
  omega

private theorem nat_mul_cancel_le {p a v : Nat} (hp : 0 < p) (h : p * a ≤ p * v) : a ≤ v := by
  if hle : a ≤ v then exact hle
  else
    have hva : v + 1 ≤ a := by omega
    have hm := nat_mul_le_left p hva
    rw [Nat.mul_succ] at hm
    omega

private theorem div_mod_unique (b q1 r1 q2 r2 : Nat) (hr1 : r1 < b) (hr2 : r2 < b)
    (h : b * q1 + r1 = b * q2 + r2) : q1 = q2 ∧ r1 = r2 := by
  if h1 : q1 < q2 then
    have hs : q1 + 1 ≤ q2 := h1
    have hm := nat_mul_le_left b hs
    rw [Nat.mul_succ] at hm
    omega
  else if h2 : q2 < q1 then
    have hs : q2 + 1 ≤ q1 := h2
    have hm := nat_mul_le_left b hs
    rw [Nat.mul_succ] at hm
    omega
  else
    have hq : q1 = q2 := by omega
    subst hq
    exact ⟨rfl, by omega⟩

private theorem mul_mod_zero (a b : Nat) : (a * b) % a = 0 := by
  cases a with
  | zero => rw [Nat.zero_mul]
  | succ a' =>
    have h1 := Nat.div_add_mod ((a' + 1) * b) (a' + 1)
    have h2 : ((a' + 1) * b) % (a' + 1) < a' + 1 := Nat.mod_lt _ (by omega)
    have hu := div_mod_unique (a' + 1) (((a' + 1) * b) / (a' + 1)) (((a' + 1) * b) % (a' + 1)) b 0 h2 (by omega) (by omega)
    exact hu.2

private def firstDvdFrom (p v k : Nat) : Nat → Nat
  | 0 => p
  | rem + 1 => if (k * v) % p == 0 then k else firstDvdFrom p v (k + 1) rem

private theorem firstDvdFrom_spec (p v : Nat) (hp : 0 < p) :
    ∀ (rem k : Nat), 0 < k → k ≤ p → p ≤ k + rem →
      k ≤ firstDvdFrom p v k rem ∧
      firstDvdFrom p v k rem ≤ p ∧
      (firstDvdFrom p v k rem * v) % p = 0 ∧
      (∀ j, k ≤ j → j < firstDvdFrom p v k rem → (j * v) % p ≠ 0)
  | 0, k, hk, hkp, hpk => by
    have heq : k = p := by omega
    subst heq
    dsimp only [firstDvdFrom]
    refine ⟨Nat.le_refl k, Nat.le_refl k, ?_, fun j hj1 hj2 => by omega⟩
    exact mul_mod_zero k v
  | rem + 1, k, hk, hkp, hpk => by
    dsimp only [firstDvdFrom]
    split
    · next htest =>
      have heq0 : (k * v) % p = 0 := by
        cases hm : (k * v) % p with
        | zero => rfl
        | succ _ => rw [hm] at htest; cases htest
      exact ⟨Nat.le_refl k, hkp, heq0, fun j hj1 hj2 => by omega⟩
    · next htest =>
      have hneq : (k * v) % p ≠ 0 := by
        intro hc; apply htest; rw [hc]; rfl
      have hklt : k < p := by
        if heq : k = p then
          subst heq
          exact absurd (mul_mod_zero k v) hneq
        else omega
      have ih := firstDvdFrom_spec p v hp rem (k + 1) (by omega) (by omega) (by omega)
      refine ⟨by omega, ih.2.1, ih.2.2.1, ?_⟩
      intro j hj1 hj2
      if hjk : j = k then subst hjk; exact hneq
      else exact ih.2.2.2 j (by omega) hj2

private theorem dvd_of_mod_zero {a b : Nat} (ha : 0 < a) (h : b % a = 0) : a ∣ b := by
  have hd := Nat.div_add_mod b a
  rw [h, Nat.add_zero] at hd
  exact ⟨b / a, hd.symm⟩

theorem natPrime_dvd_mul {p u v : Nat} (hp : NatPrime p) (hdvd : p ∣ u * v) :
    p ∣ u ∨ p ∣ v := by
  have hp1 : 1 < p := hp.1
  have hp0 : 0 < p := by omega
  have spec := firstDvdFrom_spec p v hp0 p 1 (by omega) (by omega) (by omega)
  let m := firstDvdFrom p v 1 p
  have hm1 : 1 ≤ m := spec.1
  have hm0 : 0 < m := Nat.lt_of_lt_of_le (by decide) hm1
  have hmp : m ≤ p := spec.2.1
  have hmmod : (m * v) % p = 0 := spec.2.2.1
  have hmin : ∀ j, 1 ≤ j → j < m → (j * v) % p ≠ 0 := spec.2.2.2
  have hmt : p ∣ m * v := dvd_of_mod_zero hp0 hmmod
  rcases hmt with ⟨t, ht⟩
  have hdiv_p := Nat.div_add_mod p m
  have hr_lt : p % m < m := Nat.mod_lt p hm0
  have hsum : (p % m) * v + p * (t * (p / m)) = p * v := by
    have hmul : (m * (p / m) + p % m) * v = p * v := by rw [hdiv_p]
    rw [Nat.right_distrib] at hmul
    have h1 : (m * (p / m)) * v = (m * v) * (p / m) := by ac_rfl
    have h2 : p * (t * (p / m)) = (p * t) * (p / m) := by ac_rfl
    rw [h1, ht, ← h2] at hmul
    omega
  have hle : p * (t * (p / m)) ≤ p * v := by omega
  have hle2 : t * (p / m) ≤ v := nat_mul_cancel_le hp0 hle
  have hdiff : v = t * (p / m) + (v - t * (p / m)) := by omega
  have hmul2 : p * v = p * (t * (p / m)) + p * (v - t * (p / m)) := by
    conv => lhs; rw [hdiff]
    exact Nat.left_distrib p _ _
  have hrv : (p % m) * v = p * (v - t * (p / m)) := by omega
  have hrmod : ((p % m) * v) % p = 0 := by rw [hrv]; exact mul_mod_zero p _
  have hr0 : p % m = 0 := by
    if hz : p % m = 0 then exact hz
    else
      have hpos : 1 ≤ p % m := Nat.pos_of_ne_zero hz
      exact absurd hrmod (hmin (p % m) hpos hr_lt)
  have hmdvd : m ∣ p := dvd_of_mod_zero hm0 hr0
  rcases hp.2 m hmdvd with hm_eq1 | hm_eqp
  · right
    rw [hm_eq1, Nat.one_mul] at hmmod
    exact dvd_of_mod_zero hp0 hmmod
  · left
    have hdiv_u := Nat.div_add_mod u p
    have hr'_lt : u % p < p := Nat.mod_lt u hp0
    rcases hdvd with ⟨w, hw⟩
    have hsum2 : (u % p) * v + p * (v * (u / p)) = p * w := by
      have hmul : (p * (u / p) + u % p) * v = u * v := by rw [hdiv_u]
      rw [Nat.right_distrib] at hmul
      have h1 : (p * (u / p)) * v = p * (v * (u / p)) := by ac_rfl
      rw [h1, hw] at hmul
      omega
    have hle' : p * (v * (u / p)) ≤ p * w := by omega
    have hle2' : v * (u / p) ≤ w := nat_mul_cancel_le hp0 hle'
    have hdiff' : w = v * (u / p) + (w - v * (u / p)) := by omega
    have hmul2' : p * w = p * (v * (u / p)) + p * (w - v * (u / p)) := by
      conv => lhs; rw [hdiff']
      exact Nat.left_distrib p _ _
    have hr'v : (u % p) * v = p * (w - v * (u / p)) := by omega
    have hr'mod : ((u % p) * v) % p = 0 := by rw [hr'v]; exact mul_mod_zero p _
    have hr'0 : u % p = 0 := by
      if hz : u % p = 0 then exact hz
      else
        have hpos : 1 ≤ u % p := Nat.pos_of_ne_zero hz
        have hltm : u % p < m := by rw [hm_eqp]; exact hr'_lt
        exact absurd hr'mod (hmin (u % p) hpos hltm)
    exact dvd_of_mod_zero hp0 hr'0

theorem isGaussianPrime_of_NatPrime_normSq (p : GInt) (hp : NatPrime (normSq p)) :
    IsGaussianPrime p := by
  have hgt1 : 1 < normSq p := hp.1
  refine ⟨?_, ?_, ?_⟩
  · intro hu; rw [isUnit_iff_normSq_eq_one] at hu; omega
  · intro hz; rw [hz, normSq_zero] at hgt1; omega
  · intro a b hab
    have hmul : normSq p = normSq a * normSq b := by rw [hab, normSq_mul]
    have hdvd : normSq a ∣ normSq p := ⟨normSq b, hmul⟩
    rcases hp.2 (normSq a) hdvd with ha1 | hap
    · left; exact (isUnit_iff_normSq_eq_one a).mpr ha1
    · right
      rw [hap] at hmul
      have hb1 : normSq b = 1 := by
        cases hb : normSq b with
        | zero => rw [hb, Nat.mul_zero] at hmul; omega
        | succ b' =>
          cases b' with
          | zero => rfl
          | succ b'' => rw [hb, Nat.mul_succ, Nat.mul_succ] at hmul; omega
      exact (isUnit_iff_normSq_eq_one b).mpr hb1

private theorem mod_add_four_mul (a c : Nat) : (a + 4 * c) % 4 = a % 4 := by
  have h1 := Nat.div_add_mod (a + 4 * c) 4
  have h2 := Nat.div_add_mod a 4
  have h3 : (a + 4 * c) % 4 < 4 := Nat.mod_lt _ (by decide)
  have h4 : a % 4 < 4 := Nat.mod_lt _ (by decide)
  omega

private theorem sq_four_add (q r : Nat) :
    (4 * q + r) * (4 * q + r) = r * r + 4 * (4 * q * q + q * r + q * r) := by
  simp only [Nat.left_distrib, Nat.right_distrib, Nat.mul_assoc]
  have h1 : q * (4 * q) = 4 * (q * q) := by ac_rfl
  have h2 : r * (4 * q) = 4 * (q * r) := by ac_rfl
  rw [h1, h2]
  omega

private theorem small_sq_mod4 (rx ry : Nat) (hx : rx < 4) (hy : ry < 4) :
    (rx * rx + ry * ry) % 4 ≠ 3 := by
  match rx with
  | 0 => match ry with | 0 => decide | 1 => decide | 2 => decide | 3 => decide | _ + 4 => omega
  | 1 => match ry with | 0 => decide | 1 => decide | 2 => decide | 3 => decide | _ + 4 => omega
  | 2 => match ry with | 0 => decide | 1 => decide | 2 => decide | 3 => decide | _ + 4 => omega
  | 3 => match ry with | 0 => decide | 1 => decide | 2 => decide | 3 => decide | _ + 4 => omega
  | _ + 4 => omega

private theorem sq_add_sq_mod_four_ne_three (x y : Nat) :
    (x * x + y * y) % 4 ≠ 3 := by
  have hx := Nat.div_add_mod x 4
  have hy := Nat.div_add_mod y 4
  have hrx : x % 4 < 4 := Nat.mod_lt _ (by decide)
  have hry : y % 4 < 4 := Nat.mod_lt _ (by decide)
  have hdecomp : x * x + y * y = (x % 4 * (x % 4) + y % 4 * (y % 4)) +
      4 * ((4 * (x / 4) * (x / 4) + (x / 4) * (x % 4) + (x / 4) * (x % 4)) +
           (4 * (y / 4) * (y / 4) + (y / 4) * (y % 4) + (y / 4) * (y % 4))) := by
    conv => lhs; rw [← hx, ← hy]
    rw [sq_four_add (x / 4) (x % 4), sq_four_add (y / 4) (y % 4)]
    rw [Nat.left_distrib]
    omega
  rw [hdecomp, mod_add_four_mul]
  exact small_sq_mod4 (x % 4) (y % 4) hrx hry

private theorem nat_sq_gt_one {q : Nat} (hq : 1 < q) : 1 < q * q := by
  cases q with
  | zero => omega
  | succ q' =>
    cases q' with
    | zero => omega
    | succ _ => rw [Nat.mul_succ]; omega

theorem isGaussianPrime_of_inert_three_mod_four (p : GInt)
    (hq : NatPrime (p.re.natAbs + p.im.natAbs))
    (hmod : (p.re.natAbs + p.im.natAbs) % 4 = 3)
    (haxis : p.re = 0 ∨ p.im = 0) : IsGaussianPrime p := by
  let q := p.re.natAbs + p.im.natAbs
  have hnorm : normSq p = q * q := by
    unfold normSq
    rcases haxis with hr | hi
    · have ha : p.re.natAbs = 0 := by rw [hr]; rfl
      have hq' : q = p.im.natAbs := by change p.re.natAbs + p.im.natAbs = p.im.natAbs; rw [ha]; omega
      rw [hq', ha, Nat.zero_mul, Nat.zero_add]
    · have hb : p.im.natAbs = 0 := by rw [hi]; rfl
      have hq' : q = p.re.natAbs := by change p.re.natAbs + p.im.natAbs = p.re.natAbs; rw [hb]; omega
      rw [hq', hb, Nat.zero_mul, Nat.add_zero]
  have hq_sq_gt1 : 1 < q * q := nat_sq_gt_one hq.1
  refine ⟨?_, ?_, ?_⟩
  · intro hu; rw [isUnit_iff_normSq_eq_one, hnorm] at hu; omega
  · intro hz; rw [hz, normSq_zero] at hnorm; omega
  · intro a b hab
    have hmul : normSq a * normSq b = q * q := by rw [← normSq_mul, ← hab, hnorm]
    have hdvd : q ∣ normSq a * normSq b := ⟨q, hmul⟩
    rcases natPrime_dvd_mul hq hdvd with ha | hb
    · rcases ha with ⟨k, hk⟩
      rw [hk] at hmul
      have hq_cancel : q * (k * normSq b) = q * q := by
        have hassoc : (q * k) * normSq b = q * (k * normSq b) := by ac_rfl
        rw [← hassoc, hmul]
      have hk_eq : k * normSq b = q := by
        if hlt : k * normSq b < q then
          have := nat_mul_le_left q (by omega : k * normSq b + 1 ≤ q)
          rw [Nat.mul_succ] at this; omega
        else if hgt : q < k * normSq b then
          have := nat_mul_le_left q (by omega : q + 1 ≤ k * normSq b)
          rw [Nat.mul_succ] at this; omega
        else omega
      have hkd : k ∣ q := ⟨normSq b, hk_eq.symm⟩
      rcases hq.2 k hkd with hk1 | hkq
      · rw [hk1, Nat.mul_one] at hk
        exfalso
        have hbad := sq_add_sq_mod_four_ne_three a.re.natAbs a.im.natAbs
        change (normSq a) % 4 ≠ 3 at hbad
        rw [hk] at hbad
        exact hbad hmod
      · right
        rw [hkq] at hk_eq
        have hb1 : normSq b = 1 := by
          cases hb' : normSq b with
          | zero => rw [hb', Nat.mul_zero] at hk_eq; omega
          | succ b1 =>
            cases b1 with
            | zero => rfl
            | succ b2 => rw [hb', Nat.mul_succ, Nat.mul_succ] at hk_eq; omega
        exact (isUnit_iff_normSq_eq_one b).mpr hb1
    · rcases hb with ⟨k, hk⟩
      rw [hk] at hmul
      have hq_cancel : q * (normSq a * k) = q * q := by
        have hassoc : normSq a * (q * k) = q * (normSq a * k) := by ac_rfl
        rw [← hassoc, hmul]
      have hk_eq : normSq a * k = q := by
        if hlt : normSq a * k < q then
          have := nat_mul_le_left q (by omega : normSq a * k + 1 ≤ q)
          rw [Nat.mul_succ] at this; omega
        else if hgt : q < normSq a * k then
          have := nat_mul_le_left q (by omega : q + 1 ≤ normSq a * k)
          rw [Nat.mul_succ] at this; omega
        else omega
      have hkd : k ∣ q := ⟨normSq a, by rw [Nat.mul_comm]; exact hk_eq.symm⟩
      rcases hq.2 k hkd with hk1 | hkq
      · rw [hk1, Nat.mul_one] at hk
        exfalso
        have hbad := sq_add_sq_mod_four_ne_three b.re.natAbs b.im.natAbs
        change (normSq b) % 4 ≠ 3 at hbad
        rw [hk] at hbad
        exact hbad hmod
      · left
        rw [hkq] at hk_eq
        have ha1 : normSq a = 1 := by
          cases ha' : normSq a with
          | zero => rw [ha', Nat.zero_mul] at hk_eq; omega
          | succ a1 =>
            cases a1 with
            | zero => rfl
            | succ a2 => rw [ha', Nat.succ_mul, Nat.succ_mul] at hk_eq; omega
        exact (isUnit_iff_normSq_eq_one a).mpr ha1

def hasNoDvdBelow (n : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | k + 1 => !(n % (k + 1) == 0) && hasNoDvdBelow n k

private theorem hasNoDvdBelow_sound (n : Nat) :
    ∀ m : Nat, hasNoDvdBelow n m = true → ∀ d : Nat, 1 < d → d ≤ m → n % d ≠ 0
  | 0, _, d, hd1, hdm => by omega
  | 1, _, d, hd1, hdm => by omega
  | k + 2, h, d, hd1, hdm => by
    change (!(n % (k + 2) == 0) && hasNoDvdBelow n (k + 1)) = true at h
    cases hmod : (n % (k + 2) == 0)
    · rw [hmod] at h
      change hasNoDvdBelow n (k + 1) = true at h
      if hd : d = k + 2 then
        subst hd
        intro hc
        rw [hc] at hmod
        cases hmod
      else
        exact hasNoDvdBelow_sound n (k + 1) h d hd1 (by omega)
    · rw [hmod] at h; cases h

def isNatPrime (n : Nat) : Bool :=
  decide (1 < n) && hasNoDvdBelow n (n - 1)

theorem isNatPrime_sound (n : Nat) (h : isNatPrime n = true) : NatPrime n := by
  unfold isNatPrime at h
  cases h1 : decide (1 < n)
  · rw [h1] at h; cases h
  · rw [h1] at h
    change hasNoDvdBelow n (n - 1) = true at h
    have hgt1 : 1 < n := of_decide_eq_true h1
    refine ⟨hgt1, ?_⟩
    rintro d ⟨q, hq⟩
    if hd0 : d = 0 then subst hd0; rw [Nat.zero_mul] at hq; omega
    else if hq0 : q = 0 then subst hq0; rw [Nat.mul_zero] at hq; omega
    else if hd1 : d = 1 then left; exact hd1
    else if hdn : d = n then right; exact hdn
    else
      have hdn_le : d ≤ n := by
        cases q with
        | zero => exact absurd rfl hq0
        | succ q' => rw [hq, Nat.mul_succ]; omega
      have hmod0 : n % d = 0 := by rw [hq]; exact mul_mod_zero d q
      exact absurd hmod0 (hasNoDvdBelow_sound n (n - 1) h d (by omega) (by omega))

theorem not_isGaussianPrime_of_factor {p a b : GInt}
    (hab : p = a * b) (ha : 1 < normSq a) (hb : 1 < normSq b) : ¬ IsGaussianPrime p := by
  intro hp
  rcases hp.2.2 a b hab with hua | hub
  · rw [isUnit_iff_normSq_eq_one] at hua; omega
  · rw [isUnit_iff_normSq_eq_one] at hub; omega

theorem not_isGaussianPrime_zero : ¬ IsGaussianPrime 0 := by
  intro h; exact h.2.1 rfl

theorem not_isGaussianPrime_of_unit {u : GInt} (hu : normSq u = 1) : ¬ IsGaussianPrime u := by
  intro h; exact h.1 ((isUnit_iff_normSq_eq_one u).mpr hu)

theorem isGaussianPrime_neg {p : GInt} (hp : IsGaussianPrime p) : IsGaussianPrime (-p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hu
    rw [isUnit_iff_normSq_eq_one, normSq_neg] at hu
    exact hp.1 ((isUnit_iff_normSq_eq_one p).mpr hu)
  · intro hz
    have : normSq (-p) = 0 := by rw [hz, normSq_zero]
    rw [normSq_neg, normSq_eq_zero_iff] at this
    exact hp.2.1 this
  · intro a b hab
    have hpab : p = (-a) * b := by
      have := congrArg Neg.neg hab
      rw [neg_neg, ← neg_mul] at this
      exact this
    rcases hp.2.2 (-a) b hpab with hua | hub
    · left
      rw [isUnit_iff_normSq_eq_one, normSq_neg] at hua
      exact (isUnit_iff_normSq_eq_one a).mpr hua
    · right; exact hub

theorem isGaussianPrime_conj {p : GInt} (hp : IsGaussianPrime p) : IsGaussianPrime (conj p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hu
    rw [isUnit_iff_normSq_eq_one, normSq_conj] at hu
    exact hp.1 ((isUnit_iff_normSq_eq_one p).mpr hu)
  · intro hz
    have : normSq (conj p) = 0 := by rw [hz, normSq_zero]
    rw [normSq_conj, normSq_eq_zero_iff] at this
    exact hp.2.1 this
  · intro a b hab
    have hpab : p = conj a * conj b := by
      have := congrArg conj hab
      rw [conj_conj, conj_mul] at this
      exact this
    rcases hp.2.2 (conj a) (conj b) hpab with hua | hub
    · left
      rw [isUnit_iff_normSq_eq_one, normSq_conj] at hua
      exact (isUnit_iff_normSq_eq_one a).mpr hua
    · right
      rw [isUnit_iff_normSq_eq_one, normSq_conj] at hub
      exact (isUnit_iff_normSq_eq_one b).mpr hub

theorem isGaussianPrime_mul_i {p : GInt} (hp : IsGaussianPrime p) :
    IsGaussianPrime (iUnit * p) := by
  have hi_norm : normSq iUnit = 1 := by rfl
  have hci : conj iUnit * iUnit = 1 := by rfl
  refine ⟨?_, ?_, ?_⟩
  · intro hu
    rw [isUnit_iff_normSq_eq_one, normSq_mul, hi_norm, Nat.one_mul] at hu
    exact hp.1 ((isUnit_iff_normSq_eq_one p).mpr hu)
  · intro hz
    have : normSq (iUnit * p) = 0 := by rw [hz, normSq_zero]
    rw [normSq_mul, hi_norm, Nat.one_mul, normSq_eq_zero_iff] at this
    exact hp.2.1 this
  · intro a b hab
    have hpab : p = (conj iUnit * a) * b := by
      have := congrArg (fun x => conj iUnit * x) hab
      dsimp only at this
      rw [← mul_assoc, hci, one_mul, ← mul_assoc] at this
      exact this
    rcases hp.2.2 (conj iUnit * a) b hpab with hua | hub
    · left
      rw [isUnit_iff_normSq_eq_one, normSq_mul, normSq_conj, hi_norm, Nat.one_mul] at hua
      exact (isUnit_iff_normSq_eq_one a).mpr hua
    · right; exact hub

def natMax (a b : Nat) : Nat := if a ≤ b then b else a
def natMin (a b : Nat) : Nat := if a ≤ b then a else b

def canonOctant (z : GInt) : Nat × Nat :=
  (natMax z.re.natAbs z.im.natAbs, natMin z.re.natAbs z.im.natAbs)

def canonGInt (z : GInt) : GInt :=
  let c := canonOctant z
  ⟨Int.ofNat c.1, Int.ofNat c.2⟩

theorem normSq_canonGInt (z : GInt) : normSq (canonGInt z) = normSq z := by
  unfold canonGInt canonOctant natMax natMin normSq
  dsimp only
  split
  · change z.im.natAbs * z.im.natAbs + z.re.natAbs * z.re.natAbs =
           z.re.natAbs * z.re.natAbs + z.im.natAbs * z.im.natAbs
    omega
  · rfl

private theorem canonGInt_eq_d4 (z : GInt) :
    canonGInt z = z ∨ canonGInt z = -z ∨
    canonGInt z = iUnit * z ∨ canonGInt z = -(iUnit * z) ∨
    canonGInt z = conj z ∨ canonGInt z = -(conj z) ∨
    canonGInt z = iUnit * conj z ∨ canonGInt z = -(iUnit * conj z) := by
  rcases z with ⟨rz, iz⟩
  unfold canonGInt canonOctant natMax natMin
  dsimp only
  cases rz with
  | ofNat a =>
    cases iz with
    | ofNat b =>
      if hle : a ≤ b then
        have hc : (⟨Int.ofNat (if a ≤ b then b else a), Int.ofNat (if a ≤ b then a else b)⟩ : GInt) =
            iUnit * conj ⟨Int.ofNat a, Int.ofNat b⟩ := by
          rw [if_pos hle, if_pos hle]
          change (⟨Int.ofNat b, Int.ofNat a⟩ : GInt) = iUnit * ⟨Int.ofNat a, -Int.ofNat b⟩
          rw [iUnit_mul]
          apply ext
          · exact (Int.neg_neg (Int.ofNat b)).symm
          · rfl
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc))))))
      else
        have hc : (⟨Int.ofNat (if a ≤ b then b else a), Int.ofNat (if a ≤ b then a else b)⟩ : GInt) =
            ⟨Int.ofNat a, Int.ofNat b⟩ := by
          rw [if_neg hle, if_neg hle]
        exact Or.inl hc
    | negSucc b =>
      if hle : a ≤ b + 1 then
        have hc : (⟨Int.ofNat (if a ≤ b + 1 then b + 1 else a), Int.ofNat (if a ≤ b + 1 then a else b + 1)⟩ : GInt) =
            iUnit * ⟨Int.ofNat a, Int.negSucc b⟩ := by
          rw [if_pos hle, if_pos hle, iUnit_mul]
          rfl
        exact Or.inr (Or.inr (Or.inl hc))
      else
        have hc : (⟨Int.ofNat (if a ≤ b + 1 then b + 1 else a), Int.ofNat (if a ≤ b + 1 then a else b + 1)⟩ : GInt) =
            conj ⟨Int.ofNat a, Int.negSucc b⟩ := by
          rw [if_neg hle, if_neg hle]
          rfl
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc))))
  | negSucc a =>
    cases iz with
    | ofNat b =>
      if hle : a + 1 ≤ b then
        have hc : (⟨Int.ofNat (if a + 1 ≤ b then b else a + 1), Int.ofNat (if a + 1 ≤ b then a + 1 else b)⟩ : GInt) =
            -(iUnit * ⟨Int.negSucc a, Int.ofNat b⟩) := by
          rw [if_pos hle, if_pos hle, iUnit_mul]
          apply ext
          · change Int.ofNat b = -(-Int.ofNat b); exact (Int.neg_neg _).symm
          · rfl
        exact Or.inr (Or.inr (Or.inr (Or.inl hc)))
      else
        have hc : (⟨Int.ofNat (if a + 1 ≤ b then b else a + 1), Int.ofNat (if a + 1 ≤ b then a + 1 else b)⟩ : GInt) =
            -(conj ⟨Int.negSucc a, Int.ofNat b⟩) := by
          rw [if_neg hle, if_neg hle]
          apply ext
          · rfl
          · change Int.ofNat b = -(-Int.ofNat b); exact (Int.neg_neg _).symm
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc)))))
    | negSucc b =>
      if hle : a + 1 ≤ b + 1 then
        have hc : (⟨Int.ofNat (if a + 1 ≤ b + 1 then b + 1 else a + 1), Int.ofNat (if a + 1 ≤ b + 1 then a + 1 else b + 1)⟩ : GInt) =
            -(iUnit * conj ⟨Int.negSucc a, Int.negSucc b⟩) := by
          rw [if_pos hle, if_pos hle]
          change (⟨Int.ofNat (b + 1), Int.ofNat (a + 1)⟩ : GInt) = -(iUnit * ⟨Int.negSucc a, -Int.negSucc b⟩)
          rw [iUnit_mul]
          apply ext
          · change Int.ofNat (b + 1) = -(-(-Int.negSucc b))
            rw [Int.neg_neg]; rfl
          · rfl
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc))))))
      else
        have hc : (⟨Int.ofNat (if a + 1 ≤ b + 1 then b + 1 else a + 1), Int.ofNat (if a + 1 ≤ b + 1 then a + 1 else b + 1)⟩ : GInt) =
            -⟨Int.negSucc a, Int.negSucc b⟩ := by
          rw [if_neg hle, if_neg hle]
          rfl
        exact Or.inr (Or.inl hc)

theorem isGaussianPrime_canonGInt {z : GInt} (hz : IsGaussianPrime z) :
    IsGaussianPrime (canonGInt z) := by
  have h1 := isGaussianPrime_neg hz
  have h2 := isGaussianPrime_mul_i hz
  have h3 := isGaussianPrime_neg h2
  have h4 := isGaussianPrime_conj hz
  have h5 := isGaussianPrime_neg h4
  have h6 := isGaussianPrime_mul_i h4
  have h7 := isGaussianPrime_neg h6
  rcases canonGInt_eq_d4 z with e | e | e | e | e | e | e | e <;> rw [e]
  · exact hz
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

end GInt

-- ============================================================================
-- PART V: Gaussian Moat Formulation, Finite Moat Proofs (K=1, 2), and Chains
-- ============================================================================

open GInt

def BoundedStepWalk (K : Nat) (f : Nat → GInt) : Prop :=
  ∀ n : Nat, IsGaussianPrime (f n) ∧ distSq (f n) (f (n + 1)) ≤ K

def Escapes (f : Nat → GInt) : Prop :=
  ∀ R : Nat, ∃ n : Nat, R < normSq (f n)

/-- L9 Resolution Claim: existence of a uniform step bound K and an escaping prime walk. -/
def GaussianMoatResolution : Prop :=
  ∃ (K : Nat) (f : Nat → GInt), BoundedStepWalk K f ∧ Escapes f

/-- Classical Gaussian Moat Conjecture: negation of GaussianMoatResolution. -/
def GaussianMoatConjecture : Prop :=
  ¬ GaussianMoatResolution

theorem moatConjecture_iff_no_escape_from_any_prime :
    GaussianMoatConjecture ↔
      ∀ (K : Nat) (p : GInt), IsGaussianPrime p →
        ¬ ∃ f : Nat → GInt, f 0 = p ∧ BoundedStepWalk K f ∧ Escapes f := by
  constructor
  · intro h K p _ ⟨f, _, hwalk, hesc⟩
    exact h ⟨K, f, hwalk, hesc⟩
  · intro h ⟨K, f, hwalk, hesc⟩
    exact h K (f 0) (hwalk 0).1 ⟨f, rfl, hwalk, hesc⟩

private def bAll {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | a :: as => p a && bAll p as

private def bIn {α : Type} [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | a :: as => if x = a then true else bIn x as

private theorem bAll_sound {α : Type} [DecidableEq α] (p : α → Bool) :
    ∀ (l : List α), bAll p l = true → ∀ x, bIn x l = true → p x = true
  | [], _, _, hx => by cases hx
  | a :: as, h, x, hx => by
    change (p a && bAll p as) = true at h
    cases hpa : p a
    · rw [hpa] at h; cases h
    · rw [hpa] at h
      change (if x = a then true else bIn x as) = true at hx
      split at hx
      · next heq => subst heq; exact hpa
      · exact bAll_sound p as h x hx

private def rangeRev : Nat → List Nat
  | 0 => []
  | n + 1 => n :: rangeRev n

private theorem bIn_rangeRev : ∀ (n x : Nat), x < n → bIn x (rangeRev n) = true
  | 0, _, h => by omega
  | n + 1, x, h => by
    change (if x = n then true else bIn x (rangeRev n)) = true
    split
    · rfl
    · exact bIn_rangeRev n x (by omega)

def diffAtMostOne (a b : Nat) : Bool :=
  decide (a ≤ b + 1) && decide (b ≤ a + 1)

private theorem nat_sq_add_sq_le_two {x y : Nat} (h : x * x + y * y ≤ 2) :
    x ≤ 1 ∧ y ≤ 1 := by
  have hx : x ≤ 1 := by
    cases x with
    | zero => omega
    | succ x' =>
      cases x' with
      | zero => omega
      | succ x'' => rw [Nat.mul_succ, Nat.mul_succ] at h; omega
  have hy : y ≤ 1 := by
    cases y with
    | zero => omega
    | succ y' =>
      cases y' with
      | zero => omega
      | succ y'' => rw [Nat.mul_succ, Nat.mul_succ] at h; omega
  exact ⟨hx, hy⟩

private theorem int_natAbs_le_one (d : Int) (hd : d.natAbs ≤ 1) : -1 ≤ d ∧ d ≤ 1 := by
  cases d with
  | ofNat n =>
    change n ≤ 1 at hd
    cases n with
    | zero => decide
    | succ n' =>
      cases n' with
      | zero => decide
      | succ _ => omega
  | negSucc n =>
    change n + 1 ≤ 1 at hd
    cases n with
    | zero => decide
    | succ _ => omega

private theorem int_natAbs_sub_le_one (u v : Int) (h : (u - v).natAbs ≤ 1) :
    u.natAbs ≤ v.natAbs + 1 ∧ v.natAbs ≤ u.natAbs + 1 := by
  have h1 := int_natAbs_le_one (u - v) h
  have hu : (u.natAbs : Int) = if 0 ≤ u then u else -u := by
    cases u with
    | ofNat n =>
      have hge : 0 ≤ (n : Int) := by omega
      change (n : Int) = if 0 ≤ (n : Int) then (n : Int) else -(n : Int)
      rw [if_pos hge]
    | negSucc n =>
      have hn : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
      have hlt : ¬ (0 ≤ Int.negSucc n) := by rw [hn]; omega
      rw [if_neg hlt, hn]
      change ((n + 1 : Nat) : Int) = -(-((n + 1 : Nat) : Int))
      omega
  have hv : (v.natAbs : Int) = if 0 ≤ v then v else -v := by
    cases v with
    | ofNat n =>
      have hge : 0 ≤ (n : Int) := by omega
      change (n : Int) = if 0 ≤ (n : Int) then (n : Int) else -(n : Int)
      rw [if_pos hge]
    | negSucc n =>
      have hn : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
      have hlt : ¬ (0 ≤ Int.negSucc n) := by rw [hn]; omega
      rw [if_neg hlt, hn]
      change ((n + 1 : Nat) : Int) = -(-((n + 1 : Nat) : Int))
      omega
  split at hu <;> split at hv <;> omega

theorem distSq_le_two_canon {z w : GInt} (h : distSq z w ≤ 2) :
    diffAtMostOne (canonOctant z).1 (canonOctant w).1 = true ∧
    diffAtMostOne (canonOctant z).2 (canonOctant w).2 = true := by
  unfold distSq normSq at h
  have hxy := nat_sq_add_sq_le_two h
  have hr := int_natAbs_sub_le_one z.re w.re hxy.1
  have hm := int_natAbs_sub_le_one z.im w.im hxy.2
  unfold diffAtMostOne canonOctant natMax natMin
  dsimp only
  constructor
  · have hmax1 : (if z.re.natAbs ≤ z.im.natAbs then z.im.natAbs else z.re.natAbs) ≤
                 (if w.re.natAbs ≤ w.im.natAbs then w.im.natAbs else w.re.natAbs) + 1 := by
      split <;> split <;> omega
    have hmax2 : (if w.re.natAbs ≤ w.im.natAbs then w.im.natAbs else w.re.natAbs) ≤
                 (if z.re.natAbs ≤ z.im.natAbs then z.im.natAbs else z.re.natAbs) + 1 := by
      split <;> split <;> omega
    rw [decide_eq_true hmax1, decide_eq_true hmax2]; rfl
  · have hmin1 : (if z.re.natAbs ≤ z.im.natAbs then z.re.natAbs else z.im.natAbs) ≤
                 (if w.re.natAbs ≤ w.im.natAbs then w.re.natAbs else w.im.natAbs) + 1 := by
      split <;> split <;> omega
    have hmin2 : (if w.re.natAbs ≤ w.im.natAbs then w.re.natAbs else w.im.natAbs) ≤
                 (if z.re.natAbs ≤ z.im.natAbs then z.re.natAbs else z.im.natAbs) + 1 := by
      split <;> split <;> omega
    rw [decide_eq_true hmin1, decide_eq_true hmin2]; rfl

def moat2Octants : List (Nat × Nat) :=
  [ (1, 1), (2, 1), (3, 0), (3, 2), (4, 1), (5, 2), (6, 1)
  , (7, 0), (7, 2), (8, 3), (9, 4), (8, 5), (10, 3), (11, 4) ]

def factorWitness : Nat × Nat → Option (GInt × GInt)
  | (2, 0)  => some (⟨1, 1⟩, ⟨1, -1⟩)
  | (2, 2)  => some (⟨1, 1⟩, ⟨2, 0⟩)
  | (3, 1)  => some (⟨1, 1⟩, ⟨2, -1⟩)
  | (3, 3)  => some (⟨1, 1⟩, ⟨3, 0⟩)
  | (4, 0)  => some (⟨2, 0⟩, ⟨2, 0⟩)
  | (4, 2)  => some (⟨2, 0⟩, ⟨2, 1⟩)
  | (4, 3)  => some (⟨2, -1⟩, ⟨1, 2⟩)
  | (5, 0)  => some (⟨2, 1⟩, ⟨2, -1⟩)
  | (5, 1)  => some (⟨1, 1⟩, ⟨3, -2⟩)
  | (5, 3)  => some (⟨1, 1⟩, ⟨4, -1⟩)
  | (6, 0)  => some (⟨2, 0⟩, ⟨3, 0⟩)
  | (6, 2)  => some (⟨2, 0⟩, ⟨3, 1⟩)
  | (6, 3)  => some (⟨3, 0⟩, ⟨2, 1⟩)
  | (7, 1)  => some (⟨1, 1⟩, ⟨4, -3⟩)
  | (7, 3)  => some (⟨1, 1⟩, ⟨5, -2⟩)
  | (7, 4)  => some (⟨2, -1⟩, ⟨2, 3⟩)
  | (7, 5)  => some (⟨1, 1⟩, ⟨6, -1⟩)
  | (7, 6)  => some (⟨2, 1⟩, ⟨4, 1⟩)
  | (8, 0)  => some (⟨2, 0⟩, ⟨4, 0⟩)
  | (8, 1)  => some (⟨2, -1⟩, ⟨3, 2⟩)
  | (8, 2)  => some (⟨2, 0⟩, ⟨4, 1⟩)
  | (8, 4)  => some (⟨4, 0⟩, ⟨2, 1⟩)
  | (8, 6)  => some (⟨2, 0⟩, ⟨4, 3⟩)
  | (9, 2)  => some (⟨2, 1⟩, ⟨4, -1⟩)
  | (9, 3)  => some (⟨3, 0⟩, ⟨3, 1⟩)
  | (9, 5)  => some (⟨1, 1⟩, ⟨7, -2⟩)
  | (9, 6)  => some (⟨3, 0⟩, ⟨3, 2⟩)
  | (10, 2) => some (⟨2, 0⟩, ⟨5, 1⟩)
  | (10, 4) => some (⟨2, 0⟩, ⟨5, 2⟩)
  | (10, 5) => some (⟨5, 0⟩, ⟨2, 1⟩)
  | (11, 2) => some (⟨2, -1⟩, ⟨4, 3⟩)
  | (11, 3) => some (⟨1, 1⟩, ⟨7, -4⟩)
  | (11, 5) => some (⟨1, 1⟩, ⟨8, -3⟩)
  | (12, 3) => some (⟨3, 0⟩, ⟨4, 1⟩)
  | (12, 4) => some (⟨4, 0⟩, ⟨3, 1⟩)
  | (12, 5) => some (⟨3, -2⟩, ⟨2, 3⟩)
  | _       => none

def nonPrimeTargets : List (Nat × Nat) :=
  [ (0, 0), (1, 0),
    (2, 0), (2, 2), (3, 1), (3, 3), (4, 0), (4, 2), (4, 3),
    (5, 0), (5, 1), (5, 3), (6, 0), (6, 2), (6, 3), (7, 1),
    (7, 3), (7, 4), (7, 5), (7, 6), (8, 0), (8, 1), (8, 2),
    (8, 4), (8, 6), (9, 2), (9, 3), (9, 5), (9, 6), (10, 2),
    (10, 4), (10, 5), (11, 2), (11, 3), (11, 5), (12, 3), (12, 4), (12, 5) ]

def nonPrimeWitness (p : Nat × Nat) : Bool :=
  if p = (0, 0) then true
  else if p = (1, 0) then true
  else
    match factorWitness p with
    | some (a, b) =>
      let z : GInt := ⟨Int.ofNat p.1, Int.ofNat p.2⟩
      decide (z = a * b) && decide (1 < normSq a) && decide (1 < normSq b)
    | none => false

theorem nonPrimeTargets_all_witnessed :
    bAll nonPrimeWitness nonPrimeTargets = true := by decide

theorem nonPrimeWitness_sound (p : Nat × Nat) (h : nonPrimeWitness p = true) :
    ¬ IsGaussianPrime ⟨Int.ofNat p.1, Int.ofNat p.2⟩ := by
  unfold nonPrimeWitness at h
  split at h
  · next heq =>
    have h1 : p.1 = 0 := congrArg Prod.fst heq
    have h2 : p.2 = 0 := congrArg Prod.snd heq
    rw [h1, h2]
    exact not_isGaussianPrime_zero
  · split at h
    · next heq =>
      have h1 : p.1 = 1 := congrArg Prod.fst heq
      have h2 : p.2 = 0 := congrArg Prod.snd heq
      rw [h1, h2]
      exact not_isGaussianPrime_of_unit (by rfl)
    · cases hfw : factorWitness p with
      | none => rw [hfw] at h; cases h
      | some ab =>
        rcases ab with ⟨a, b⟩
        rw [hfw] at h
        dsimp only at h
        cases h1 : decide ((⟨Int.ofNat p.1, Int.ofNat p.2⟩ : GInt) = a * b)
        · rw [h1] at h; cases h
        · rw [h1] at h
          cases h2 : decide (1 < normSq a)
          · rw [h2] at h; cases h
          · rw [h2] at h
            cases h3 : decide (1 < normSq b)
            · rw [h3] at h; cases h
            · exact not_isGaussianPrime_of_factor (of_decide_eq_true h1)
                (of_decide_eq_true h2) (of_decide_eq_true h3)

def checkOctantNeighbor (x y x' y' : Nat) : Bool :=
  (!(decide (y' ≤ x') && diffAtMostOne x x' && diffAtMostOne y y')) ||
    (bIn (x', y') moat2Octants || bIn (x', y') nonPrimeTargets)

def moat2Check : Bool :=
  bAll (fun p =>
    decide (p.1 ≤ 11) && decide (p.2 ≤ 5) && decide (p.2 ≤ p.1) &&
    decide (normSq ⟨Int.ofNat p.1, Int.ofNat p.2⟩ ≤ 137) &&
    bAll (fun x' => bAll (fun y' => checkOctantNeighbor p.1 p.2 x' y') (rangeRev 7)) (rangeRev 13))
    moat2Octants

theorem moat2Check_holds : moat2Check = true := by decide

private theorem canonOctant_le (z : GInt) : (canonOctant z).2 ≤ (canonOctant z).1 := by
  unfold canonOctant natMax natMin
  dsimp only
  split <;> omega

theorem moat2_invariant {f : Nat → GInt} (hf0 : f 0 = ⟨1, 1⟩)
    (hwalk : BoundedStepWalk 2 f) :
    ∀ n : Nat, bIn (canonOctant (f n)) moat2Octants = true
  | 0 => by rw [hf0]; decide
  | n + 1 => by
    have ihn := moat2_invariant hf0 hwalk n
    have hrow := bAll_sound _ moat2Octants moat2Check_holds (canonOctant (f n)) ihn
    cases h1 : decide ((canonOctant (f n)).1 ≤ 11)
    · rw [h1] at hrow; cases hrow
    · rw [h1] at hrow
      cases h2 : decide ((canonOctant (f n)).2 ≤ 5)
      · rw [h2] at hrow; cases hrow
      · rw [h2] at hrow
        cases h3 : decide ((canonOctant (f n)).2 ≤ (canonOctant (f n)).1)
        · rw [h3] at hrow; cases hrow
        · rw [h3] at hrow
          cases h4 : decide (normSq ⟨Int.ofNat (canonOctant (f n)).1, Int.ofNat (canonOctant (f n)).2⟩ ≤ 137)
          · rw [h4] at hrow; cases hrow
          · rw [h4] at hrow
            change bAll (fun x' => bAll (fun y' => checkOctantNeighbor (canonOctant (f n)).1 (canonOctant (f n)).2 x' y') (rangeRev 7)) (rangeRev 13) = true at hrow
            have hx_le : (canonOctant (f n)).1 ≤ 11 := of_decide_eq_true h1
            have hy_le : (canonOctant (f n)).2 ≤ 5 := of_decide_eq_true h2
            have hstep := (hwalk n).2
            have hdiff := distSq_le_two_canon hstep
            have hx'_le : (canonOctant (f (n + 1))).1 ≤ 12 := by
              have hd := hdiff.1
              unfold diffAtMostOne at hd
              cases ha : decide ((canonOctant (f n)).1 ≤ (canonOctant (f (n + 1))).1 + 1)
              · rw [ha] at hd; cases hd
              · rw [ha] at hd
                have hb : (canonOctant (f (n + 1))).1 ≤ (canonOctant (f n)).1 + 1 := of_decide_eq_true hd
                omega
            have hy'_le : (canonOctant (f (n + 1))).2 ≤ 6 := by
              have hd := hdiff.2
              unfold diffAtMostOne at hd
              cases ha : decide ((canonOctant (f n)).2 ≤ (canonOctant (f (n + 1))).2 + 1)
              · rw [ha] at hd; cases hd
              · rw [ha] at hd
                have hb : (canonOctant (f (n + 1))).2 ≤ (canonOctant (f n)).2 + 1 := of_decide_eq_true hd
                omega
            have hrow2 := bAll_sound _ (rangeRev 13) hrow (canonOctant (f (n + 1))).1
              (bIn_rangeRev 13 _ (by omega))
            have hcell := bAll_sound _ (rangeRev 7) hrow2 (canonOctant (f (n + 1))).2
              (bIn_rangeRev 7 _ (by omega))
            unfold checkOctantNeighbor at hcell
            have hord : decide ((canonOctant (f (n + 1))).2 ≤ (canonOctant (f (n + 1))).1) = true :=
              decide_eq_true (canonOctant_le (f (n + 1)))
            rw [hord, hdiff.1, hdiff.2] at hcell
            change (bIn (canonOctant (f (n + 1))) moat2Octants || bIn (canonOctant (f (n + 1))) nonPrimeTargets) = true at hcell
            cases hmem : bIn (canonOctant (f (n + 1))) moat2Octants
            · rw [hmem] at hcell
              change bIn (canonOctant (f (n + 1))) nonPrimeTargets = true at hcell
              have hwit := bAll_sound nonPrimeWitness nonPrimeTargets nonPrimeTargets_all_witnessed
                (canonOctant (f (n + 1))) hcell
              have hnp := nonPrimeWitness_sound (canonOctant (f (n + 1))) hwit
              have hp := isGaussianPrime_canonGInt (hwalk (n + 1)).1
              exact absurd hp hnp
            · rfl

theorem no_escape_from_1_1_step2 :
    ¬ ∃ f : Nat → GInt, f 0 = ⟨1, 1⟩ ∧ BoundedStepWalk 2 f ∧ Escapes f := by
  rintro ⟨f, hf0, hwalk, hesc⟩
  rcases hesc 137 with ⟨n, hn⟩
  have hmem := moat2_invariant hf0 hwalk n
  have hrow := bAll_sound _ moat2Octants moat2Check_holds (canonOctant (f n)) hmem
  cases h1 : decide ((canonOctant (f n)).1 ≤ 11)
  · rw [h1] at hrow; cases hrow
  · rw [h1] at hrow
    cases h2 : decide ((canonOctant (f n)).2 ≤ 5)
    · rw [h2] at hrow; cases hrow
    · rw [h2] at hrow
      cases h3 : decide ((canonOctant (f n)).2 ≤ (canonOctant (f n)).1)
      · rw [h3] at hrow; cases hrow
      · rw [h3] at hrow
        cases h4 : decide (normSq ⟨Int.ofNat (canonOctant (f n)).1, Int.ofNat (canonOctant (f n)).2⟩ ≤ 137)
        · rw [h4] at hrow; cases hrow
        · have hle : normSq (canonGInt (f n)) ≤ 137 := of_decide_eq_true h4
          rw [normSq_canonGInt] at hle
          omega

theorem no_escape_from_1_1_step1 :
    ¬ ∃ f : Nat → GInt, f 0 = ⟨1, 1⟩ ∧ BoundedStepWalk 1 f ∧ Escapes f := by
  rintro ⟨f, hf0, hwalk, hesc⟩
  apply no_escape_from_1_1_step2
  refine ⟨f, hf0, ?_, hesc⟩
  intro n
  exact ⟨(hwalk n).1, Nat.le_trans (hwalk n).2 (by decide)⟩

inductive IsPrimeChain (K : Nat) : GInt → List GInt → GInt → Prop where
  | single (p q : GInt) (hp : IsGaussianPrime p) (hq : IsGaussianPrime q)
      (hd : distSq p q ≤ K) : IsPrimeChain K p [q] q
  | cons (p r q : GInt) (rest : List GInt)
      (hp : IsGaussianPrime p) (hr : IsGaussianPrime r)
      (hd : distSq p r ≤ K) (hrest : IsPrimeChain K r rest q) :
      IsPrimeChain K p (r :: rest) q

private theorem prime_of_normSq_check (p : GInt) (h : isNatPrime (normSq p) = true) :
    IsGaussianPrime p :=
  isGaussianPrime_of_NatPrime_normSq p (isNatPrime_sound (normSq p) h)

theorem concrete_prime_chain_1_1_to_11_4 :
    IsPrimeChain 2 ⟨1, 1⟩
      [⟨2, 1⟩, ⟨3, 2⟩, ⟨4, 1⟩, ⟨5, 2⟩, ⟨6, 1⟩, ⟨7, 2⟩, ⟨8, 3⟩, ⟨9, 4⟩, ⟨10, 3⟩, ⟨11, 4⟩]
      ⟨11, 4⟩ := by
  have p0  : IsGaussianPrime ⟨1, 1⟩  := prime_of_normSq_check ⟨1, 1⟩  (by decide)
  have p1  : IsGaussianPrime ⟨2, 1⟩  := prime_of_normSq_check ⟨2, 1⟩  (by decide)
  have p2  : IsGaussianPrime ⟨3, 2⟩  := prime_of_normSq_check ⟨3, 2⟩  (by decide)
  have p3  : IsGaussianPrime ⟨4, 1⟩  := prime_of_normSq_check ⟨4, 1⟩  (by decide)
  have p4  : IsGaussianPrime ⟨5, 2⟩  := prime_of_normSq_check ⟨5, 2⟩  (by decide)
  have p5  : IsGaussianPrime ⟨6, 1⟩  := prime_of_normSq_check ⟨6, 1⟩  (by decide)
  have p6  : IsGaussianPrime ⟨7, 2⟩  := prime_of_normSq_check ⟨7, 2⟩  (by decide)
  have p7  : IsGaussianPrime ⟨8, 3⟩  := prime_of_normSq_check ⟨8, 3⟩  (by decide)
  have p8  : IsGaussianPrime ⟨9, 4⟩  := prime_of_normSq_check ⟨9, 4⟩  (by decide)
  have p9  : IsGaussianPrime ⟨10, 3⟩ := prime_of_normSq_check ⟨10, 3⟩ (by decide)
  have p10 : IsGaussianPrime ⟨11, 4⟩ := prime_of_normSq_check ⟨11, 4⟩ (by decide)
  exact .cons _ _ _ _ p0  p1  (by decide) <|
        .cons _ _ _ _ p1  p2  (by decide) <|
        .cons _ _ _ _ p2  p3  (by decide) <|
        .cons _ _ _ _ p3  p4  (by decide) <|
        .cons _ _ _ _ p4  p5  (by decide) <|
        .cons _ _ _ _ p5  p6  (by decide) <|
        .cons _ _ _ _ p6  p7  (by decide) <|
        .cons _ _ _ _ p7  p8  (by decide) <|
        .cons _ _ _ _ p8  p9  (by decide) <|
        .single _ _   p9  p10 (by decide)

theorem prime_3_0_inert : IsGaussianPrime ⟨3, 0⟩ :=
  isGaussianPrime_of_inert_three_mod_four ⟨3, 0⟩ (isNatPrime_sound 3 (by decide)) (by decide) (Or.inr rfl)

theorem prime_7_0_inert : IsGaussianPrime ⟨7, 0⟩ :=
  isGaussianPrime_of_inert_three_mod_four ⟨7, 0⟩ (isNatPrime_sound 7 (by decide)) (by decide) (Or.inr rfl)

-- ============================================================================
-- PART VI: Hodge Bridge (H) Infinite-Stitch Reduction to GaussianMoatResolution
-- ============================================================================

structure ZonePoint (InZone : GInt → Prop) where
  pt     : GInt
  prime  : IsGaussianPrime pt
  inZone : InZone pt

structure BridgeStep (K : Nat) (InZone : GInt → Prop) (src : GInt) where
  seg     : List GInt
  dest    : ZonePoint InZone
  chain   : IsPrimeChain K src seg dest.pt
  normInc : normSq src < normSq dest.pt

/-- Constructive Hodge Bridge (L9 operator H):
    INFINITE_STITCH = [moat · hodge · linker]^∞ across a designated prime zone. -/
structure HodgeBridgeData (K : Nat) where
  InZone : GInt → Prop
  anchor : ZonePoint InZone
  stitch : (z : ZonePoint InZone) → BridgeStep K InZone z.pt

private theorem isPrimeChain_nil_false {K : Nat} {p q : GInt}
    (h : IsPrimeChain K p [] q) : False := by
  cases h

private def ChainRest (K : Nat) (r q : GInt) : List GInt → Prop
  | [] => r = q
  | r2 :: rest2 => IsPrimeChain K r (r2 :: rest2) q

private theorem isPrimeChain_cons_inv {K : Nat} {p r q : GInt} {rest : List GInt}
    (h : IsPrimeChain K p (r :: rest) q) :
    IsGaussianPrime r ∧ distSq p r ≤ K ∧ ChainRest K r q rest := by
  cases h with
  | single _ _ _ hq hd => exact ⟨hq, hd, rfl⟩
  | cons _ _ _ _ _ hr hd hrest =>
    cases rest with
    | nil => cases hrest
    | cons _ _ => exact ⟨hr, hd, hrest⟩

private structure WalkCursor (K : Nat) (InZone : GInt → Prop) where
  curr      : GInt
  currPrime : IsGaussianPrime curr
  rem       : List GInt
  dest      : ZonePoint InZone
  remValid  : ChainRest K curr dest.pt rem

private def stepFromEmpty {K : Nat} {InZone : GInt → Prop}
    (src : GInt) : (seg : List GInt) → (dest : ZonePoint InZone) →
    IsPrimeChain K src seg dest.pt → WalkCursor K InZone
  | [], _, hc0 => False.elim (isPrimeChain_nil_false hc0)
  | r :: rest, dest, hc1 =>
    have hinv := isPrimeChain_cons_inv hc1
    { curr := r
      currPrime := hinv.1
      rem := rest
      dest := dest
      remValid := hinv.2.2 }

private theorem stepFromEmpty_dest {K : Nat} {InZone : GInt → Prop}
    (src : GInt) (seg : List GInt) (dest : ZonePoint InZone)
    (hc : IsPrimeChain K src seg dest.pt) :
    (stepFromEmpty src seg dest hc).dest = dest := by
  cases seg with
  | nil => exact False.elim (isPrimeChain_nil_false hc)
  | cons _ _ => rfl

private theorem stepFromEmpty_dist {K : Nat} {InZone : GInt → Prop}
    (src : GInt) (seg : List GInt) (dest : ZonePoint InZone)
    (hc : IsPrimeChain K src seg dest.pt) :
    distSq src (stepFromEmpty src seg dest hc).curr ≤ K := by
  cases seg with
  | nil => exact False.elim (isPrimeChain_nil_false hc)
  | cons _ _ => exact (isPrimeChain_cons_inv hc).2.1

private def stepCursor {K : Nat} (h : HodgeBridgeData K) :
    WalkCursor K h.InZone → WalkCursor K h.InZone
  | ⟨_, _, r :: rest, dest, hv⟩ =>
    have hinv := isPrimeChain_cons_inv hv
    { curr := r
      currPrime := hinv.1
      rem := rest
      dest := dest
      remValid := hinv.2.2 }
  | ⟨_, _, [], dest, _⟩ =>
    let st := h.stitch dest
    stepFromEmpty dest.pt st.seg st.dest st.chain

private theorem stepCursor_dist {K : Nat} (h : HodgeBridgeData K)
    (c : WalkCursor K h.InZone) :
    distSq c.curr (stepCursor h c).curr ≤ K := by
  rcases c with ⟨curr, cp, rem, dest, hv⟩
  cases rem with
  | cons r rest =>
    exact (isPrimeChain_cons_inv hv).2.1
  | nil =>
    have hce : curr = dest.pt := hv
    change distSq curr (stepFromEmpty dest.pt (h.stitch dest).seg (h.stitch dest).dest (h.stitch dest).chain).curr ≤ K
    rw [hce]
    exact stepFromEmpty_dist dest.pt (h.stitch dest).seg (h.stitch dest).dest (h.stitch dest).chain

private def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iter f n (f x)

private theorem iter_add_rev {α : Type} (f : α → α) (n : Nat) :
    ∀ (m : Nat) (x : α), iter f (m + n) x = iter f n (iter f m x)
  | 0, x => by rw [Nat.zero_add]; rfl
  | m + 1, x => by
    rw [Nat.succ_add]
    exact iter_add_rev f n m (f x)

private theorem iter_add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    iter f (m + n) x = iter f m (iter f n x) := by
  rw [Nat.add_comm]
  exact iter_add_rev f m n x

private theorem iter_succ_outer {α : Type} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = f (iter f n x) := by
  rw [Nat.add_comm n 1]
  exact iter_add f 1 n x

private theorem reach_empty_rem {K : Nat} (h : HodgeBridgeData K) :
    ∀ (l : List GInt) (c : WalkCursor K h.InZone),
      c.rem = l →
      ∃ m : Nat, (iter (stepCursor h) m c).rem = [] ∧
                 (iter (stepCursor h) m c).dest = c.dest
  | [], c, hl => ⟨0, hl, rfl⟩
  | r :: rest, c, hl => by
    rcases c with ⟨curr, cp, rem, dest, hv⟩
    dsimp only at hl
    subst hl
    let c' := stepCursor h ⟨curr, cp, r :: rest, dest, hv⟩
    have hrem' : c'.rem = rest := rfl
    have hdest' : c'.dest = dest := rfl
    rcases reach_empty_rem h rest c' hrem' with ⟨m, hm1, hm2⟩
    refine ⟨m + 1, ?_, ?_⟩
    · rw [iter_add (stepCursor h) m 1]; exact hm1
    · rw [iter_add (stepCursor h) m 1]; exact hm2

private theorem advance_normSq {K : Nat} (h : HodgeBridgeData K)
    (c : WalkCursor K h.InZone) (hrem : c.rem = []) :
    ∃ m : Nat, (iter (stepCursor h) m c).rem = [] ∧
               normSq c.dest.pt < normSq (iter (stepCursor h) m c).dest.pt := by
  rcases c with ⟨curr, cp, rem, dest, hv⟩
  dsimp only at hrem
  subst hrem
  let c1 := stepCursor h ⟨curr, cp, [], dest, hv⟩
  have hc1_dest : c1.dest = (h.stitch dest).dest :=
    stepFromEmpty_dest dest.pt (h.stitch dest).seg (h.stitch dest).dest (h.stitch dest).chain
  rcases reach_empty_rem h c1.rem c1 rfl with ⟨m, hm1, hm2⟩
  refine ⟨m + 1, ?_, ?_⟩
  · rw [iter_add (stepCursor h) m 1]; exact hm1
  · rw [iter_add (stepCursor h) m 1]
    change normSq dest.pt < normSq (iter (stepCursor h) m c1).dest.pt
    rw [hm2, hc1_dest]
    exact (h.stitch dest).normInc

private theorem reach_normSq_ge {K : Nat} (h : HodgeBridgeData K)
    (c0 : WalkCursor K h.InZone) (h0 : c0.rem = []) :
    ∀ R : Nat, ∃ n : Nat,
      (iter (stepCursor h) n c0).rem = [] ∧
      R ≤ normSq (iter (stepCursor h) n c0).dest.pt
  | 0 => ⟨0, h0, Nat.zero_le _⟩
  | R + 1 => by
    rcases reach_normSq_ge h c0 h0 R with ⟨n, hn_rem, hn_le⟩
    rcases advance_normSq h (iter (stepCursor h) n c0) hn_rem with ⟨m, hm_rem, hm_lt⟩
    refine ⟨m + n, ?_, ?_⟩
    · rw [iter_add]; exact hm_rem
    · rw [iter_add]; omega

/-- Zero-axiom constructive reduction:
    any HodgeBridgeData K yields an infinite K-step escaping Gaussian prime walk. -/
theorem hodge_bridge_implies_moat_resolution {K : Nat} (h : HodgeBridgeData K) :
    GaussianMoatResolution := by
  let c0 : WalkCursor K h.InZone :=
    { curr := h.anchor.pt
      currPrime := h.anchor.prime
      rem := []
      dest := h.anchor
      remValid := rfl }
  let f : Nat → GInt := fun n => (iter (stepCursor h) n c0).curr
  refine ⟨K, f, ?_, ?_⟩
  · intro n
    refine ⟨(iter (stepCursor h) n c0).currPrime, ?_⟩
    change distSq (iter (stepCursor h) n c0).curr (iter (stepCursor h) (n + 1) c0).curr ≤ K
    rw [iter_succ_outer]
    exact stepCursor_dist h (iter (stepCursor h) n c0)
  · intro R
    rcases reach_normSq_ge h c0 rfl (R + 1) with ⟨n, hn_rem, hn_ge⟩
    refine ⟨n, ?_⟩
    have hcurr : f n = (iter (stepCursor h) n c0).dest.pt := by
      have hv := (iter (stepCursor h) n c0).remValid
      rw [hn_rem] at hv
      exact hv
    rw [hcurr]
    omega

/-- Pure Prop-hypothesis bridge reduction (via Classical.choice). -/
theorem hodge_bridge_prop_implies_moat_resolution
    (K : Nat)
    (InZone : GInt → Prop)
    (anchor : GInt)
    (hAnchorP : IsGaussianPrime anchor)
    (hAnchorZ : InZone anchor)
    (hStitch : ∀ p : GInt, IsGaussianPrime p → InZone p →
      ∃ (seg : List GInt) (q : GInt),
        IsPrimeChain K p seg q ∧ IsGaussianPrime q ∧ InZone q ∧ normSq p < normSq q) :
    GaussianMoatResolution := by
  have hdata : HodgeBridgeData K :=
    { InZone := InZone
      anchor := ⟨anchor, hAnchorP, hAnchorZ⟩
      stitch := fun z =>
        let h1 := hStitch z.pt z.prime z.inZone
        let seg := Classical.choose h1
        let h2 := Classical.choose_spec h1
        let q := Classical.choose h2
        let h3 := Classical.choose_spec h2
        { seg := seg
          dest := ⟨q, h3.2.1, h3.2.2.1⟩
          chain := h3.1
          normInc := h3.2.2.2 } }
  exact hodge_bridge_implies_moat_resolution hdata

theorem classical_no_go_forces_no_hodge_bridge :
    GaussianMoatConjecture → ∀ K : Nat, ¬ Nonempty (HodgeBridgeData K) := by
  intro hNoGo K ⟨hBridge⟩
  exact hNoGo (hodge_bridge_implies_moat_resolution hBridge)

def IsRecordOn (f : Nat → GInt) (z : GInt) : Prop :=
  ∃ n : Nat, z = f n ∧ ∀ m : Nat, m < n → normSq (f m) < normSq (f n)

private def firstAboveAux (f : Nat → GInt) (thresh k : Nat) : Nat → Nat
  | 0 => k
  | rem + 1 => if decide (thresh < normSq (f k)) then k else firstAboveAux f thresh (k + 1) rem

private theorem firstAboveAux_spec (f : Nat → GInt) (thresh : Nat) :
    ∀ (rem k : Nat), thresh < normSq (f (k + rem)) →
      k ≤ firstAboveAux f thresh k rem ∧
      thresh < normSq (f (firstAboveAux f thresh k rem)) ∧
      (∀ m : Nat, k ≤ m → m < firstAboveAux f thresh k rem → normSq (f m) ≤ thresh)
  | 0, k, htop => by
    dsimp only [firstAboveAux]
    exact ⟨Nat.le_refl k, htop, fun m hm1 hm2 => by omega⟩
  | rem + 1, k, htop => by
    dsimp only [firstAboveAux]
    split
    · next ht =>
      exact ⟨Nat.le_refl k, of_decide_eq_true ht, fun m hm1 hm2 => by omega⟩
    · next ht =>
      have hle : normSq (f k) ≤ thresh := by
        if hlt : thresh < normSq (f k) then exact absurd (decide_eq_true hlt) ht else omega
      have htop' : thresh < normSq (f ((k + 1) + rem)) := by
        rw [show (k + 1) + rem = k + (rem + 1) from by omega]
        exact htop
      have ih := firstAboveAux_spec f thresh rem (k + 1) htop'
      refine ⟨by omega, ih.2.1, ?_⟩
      intro m hm1 hm2
      if hmk : m = k then subst hmk; exact hle
      else exact ih.2.2 m (by omega) hm2

private def buildPrimeChainData (K : Nat) (f : Nat → GInt) (hwalk : BoundedStepWalk K f) :
    ∀ (d i : Nat), { seg : List GInt // IsPrimeChain K (f i) seg (f (i + d + 1)) }
  | 0, i =>
    ⟨[f (i + 1)], .single (f i) (f (i + 1)) (hwalk i).1 (hwalk (i + 1)).1 (hwalk i).2⟩
  | d + 1, i =>
    let res := buildPrimeChainData K f hwalk d (i + 1)
    have hchain : IsPrimeChain K (f i) (f (i + 1) :: res.val) (f (i + (d + 1) + 1)) := by
      have heq : (i + 1) + d + 1 = i + (d + 1) + 1 := by omega
      have hrest : IsPrimeChain K (f (i + 1)) res.val (f (i + (d + 1) + 1)) := by
        rw [← heq]; exact res.property
      exact .cons (f i) (f (i + 1)) (f (i + (d + 1) + 1)) res.val
        (hwalk i).1 (hwalk (i + 1)).1 (hwalk i).2 hrest
    ⟨f (i + 1) :: res.val, hchain⟩

private theorem stitch_lt (f : Nat → GInt) (n N : Nat)
    (hn : ∀ m : Nat, m < n → normSq (f m) < normSq (f n))
    (hN : normSq (f n) < normSq (f N)) : n < N := by
  if hlt : n < N then exact hlt
  else if heq : N = n then subst heq; omega
  else
    have hlt2 : N < n := by omega
    have h1 := hn N hlt2
    omega

theorem moat_resolution_iff_hodge_bridge :
    GaussianMoatResolution ↔ ∃ K : Nat, Nonempty (HodgeBridgeData K) := by
  constructor
  · rintro ⟨K, f, hwalk, hesc⟩
    refine ⟨K, ⟨{
      InZone := IsRecordOn f
      anchor := ⟨f 0, (hwalk 0).1, ⟨0, rfl, fun m hm => by omega⟩⟩
      stitch := fun z =>
        let hn := z.inZone
        let n := Classical.choose hn
        have hspec := Classical.choose_spec hn
        let hN0 := hesc (normSq (f n))
        let N0 := Classical.choose hN0
        have hN0_gt : normSq (f n) < normSq (f N0) := Classical.choose_spec hN0
        let N := firstAboveAux f (normSq (f n)) 0 N0
        have hspecN := firstAboveAux_spec f (normSq (f n)) N0 0 (by rw [Nat.zero_add]; exact hN0_gt)
        have hn_lt_N : n < N := stitch_lt f n N hspec.2 hspecN.2.1
        have hN_eq : n + (N - n - 1) + 1 = N := by omega
        match buildPrimeChainData K f hwalk (N - n - 1) n with
        | ⟨seg, hseg⟩ =>
          { seg := seg
            dest := ⟨f N, (hwalk N).1, ⟨N, rfl, fun m hm => Nat.lt_of_le_of_lt (hspecN.2.2 m (Nat.zero_le m) hm) hspecN.2.1⟩⟩
            chain := by
              change IsPrimeChain K z.pt seg (f N)
              rw [hspec.1, ← hN_eq]
              exact hseg
            normInc := by rw [hspec.1]; exact hspecN.2.1 }
    }⟩⟩
  · rintro ⟨K, ⟨hBridge⟩⟩
    exact hodge_bridge_implies_moat_resolution hBridge

-- ============================================================================
-- PART VII: Generalized Edge Register (EuclideanEdge vs. HodgeEdge Separation)
-- ============================================================================

def EdgeWalk (Edge : GInt → GInt → Prop) (f : Nat → GInt) : Prop :=
  ∀ n : Nat, IsGaussianPrime (f n) ∧ Edge (f n) (f (n + 1))

def EdgeResolution (Edge : GInt → GInt → Prop) : Prop :=
  ∃ f : Nat → GInt, EdgeWalk Edge f ∧ Escapes f

def EuclideanEdge (K : Nat) (z w : GInt) : Prop :=
  distSq z w ≤ K

def HodgeEdge (K : Nat) (BridgeRel : GInt → GInt → Prop) (z w : GInt) : Prop :=
  distSq z w ≤ K ∨ BridgeRel z w

inductive IsEdgeChain (Edge : GInt → GInt → Prop) : GInt → List GInt → GInt → Prop where
  | single (p q : GInt) (hp : IsGaussianPrime p) (hq : IsGaussianPrime q)
      (he : Edge p q) : IsEdgeChain Edge p [q] q
  | cons (p r q : GInt) (rest : List GInt)
      (hp : IsGaussianPrime p) (hr : IsGaussianPrime r)
      (he : Edge p r) (hrest : IsEdgeChain Edge r rest q) :
      IsEdgeChain Edge p (r :: rest) q

structure EdgeBridgeStep (Edge : GInt → GInt → Prop) (InZone : GInt → Prop) (src : GInt) where
  seg     : List GInt
  dest    : ZonePoint InZone
  chain   : IsEdgeChain Edge src seg dest.pt
  normInc : normSq src < normSq dest.pt

structure EdgeBridgeData (Edge : GInt → GInt → Prop) where
  InZone : GInt → Prop
  anchor : ZonePoint InZone
  stitch : (z : ZonePoint InZone) → EdgeBridgeStep Edge InZone z.pt

private theorem isEdgeChain_nil_false {Edge : GInt → GInt → Prop} {p q : GInt}
    (h : IsEdgeChain Edge p [] q) : False := by
  cases h

private def EdgeChainRest (Edge : GInt → GInt → Prop) (r q : GInt) : List GInt → Prop
  | [] => r = q
  | r2 :: rest2 => IsEdgeChain Edge r (r2 :: rest2) q

private theorem isEdgeChain_cons_inv {Edge : GInt → GInt → Prop} {p r q : GInt} {rest : List GInt}
    (h : IsEdgeChain Edge p (r :: rest) q) :
    IsGaussianPrime r ∧ Edge p r ∧ EdgeChainRest Edge r q rest := by
  cases h with
  | single _ _ _ hq he => exact ⟨hq, he, rfl⟩
  | cons _ _ _ _ _ hr he hrest =>
    cases rest with
    | nil => cases hrest
    | cons _ _ => exact ⟨hr, he, hrest⟩

private structure EdgeWalkCursor (Edge : GInt → GInt → Prop) (InZone : GInt → Prop) where
  curr      : GInt
  currPrime : IsGaussianPrime curr
  rem       : List GInt
  dest      : ZonePoint InZone
  remValid  : EdgeChainRest Edge curr dest.pt rem

private def edgeStepFromEmpty {Edge : GInt → GInt → Prop} {InZone : GInt → Prop}
    (src : GInt) : (seg : List GInt) → (dest : ZonePoint InZone) →
    IsEdgeChain Edge src seg dest.pt → EdgeWalkCursor Edge InZone
  | [], _, hc0 => False.elim (isEdgeChain_nil_false hc0)
  | r :: rest, dest, hc1 =>
    have hinv := isEdgeChain_cons_inv hc1
    { curr := r
      currPrime := hinv.1
      rem := rest
      dest := dest
      remValid := hinv.2.2 }

private theorem edgeStepFromEmpty_dest {Edge : GInt → GInt → Prop} {InZone : GInt → Prop}
    (src : GInt) (seg : List GInt) (dest : ZonePoint InZone)
    (hc : IsEdgeChain Edge src seg dest.pt) :
    (edgeStepFromEmpty src seg dest hc).dest = dest := by
  cases seg with
  | nil => exact False.elim (isEdgeChain_nil_false hc)
  | cons _ _ => rfl

private theorem edgeStepFromEmpty_edge {Edge : GInt → GInt → Prop} {InZone : GInt → Prop}
    (src : GInt) (seg : List GInt) (dest : ZonePoint InZone)
    (hc : IsEdgeChain Edge src seg dest.pt) :
    Edge src (edgeStepFromEmpty src seg dest hc).curr := by
  cases seg with
  | nil => exact False.elim (isEdgeChain_nil_false hc)
  | cons _ _ => exact (isEdgeChain_cons_inv hc).2.1

private def edgeStepCursor {Edge : GInt → GInt → Prop} (h : EdgeBridgeData Edge) :
    EdgeWalkCursor Edge h.InZone → EdgeWalkCursor Edge h.InZone
  | ⟨_, _, r :: rest, dest, hv⟩ =>
    have hinv := isEdgeChain_cons_inv hv
    { curr := r
      currPrime := hinv.1
      rem := rest
      dest := dest
      remValid := hinv.2.2 }
  | ⟨_, _, [], dest, _⟩ =>
    let st := h.stitch dest
    edgeStepFromEmpty dest.pt st.seg st.dest st.chain

private theorem edgeStepCursor_edge {Edge : GInt → GInt → Prop} (h : EdgeBridgeData Edge)
    (c : EdgeWalkCursor Edge h.InZone) :
    Edge c.curr (edgeStepCursor h c).curr := by
  rcases c with ⟨curr, cp, rem, dest, hv⟩
  cases rem with
  | cons r rest =>
    exact (isEdgeChain_cons_inv hv).2.1
  | nil =>
    have hce : curr = dest.pt := hv
    change Edge curr (edgeStepFromEmpty dest.pt (h.stitch dest).seg (h.stitch dest).dest (h.stitch dest).chain).curr
    rw [hce]
    exact edgeStepFromEmpty_edge dest.pt (h.stitch dest).seg (h.stitch dest).dest (h.stitch dest).chain

private theorem edge_reach_empty_rem {Edge : GInt → GInt → Prop} (h : EdgeBridgeData Edge) :
    ∀ (l : List GInt) (c : EdgeWalkCursor Edge h.InZone),
      c.rem = l →
      ∃ m : Nat, (iter (edgeStepCursor h) m c).rem = [] ∧
                 (iter (edgeStepCursor h) m c).dest = c.dest
  | [], c, hl => ⟨0, hl, rfl⟩
  | r :: rest, c, hl => by
    rcases c with ⟨curr, cp, rem, dest, hv⟩
    dsimp only at hl
    subst hl
    let c' := edgeStepCursor h ⟨curr, cp, r :: rest, dest, hv⟩
    have hrem' : c'.rem = rest := rfl
    have hdest' : c'.dest = dest := rfl
    rcases edge_reach_empty_rem h rest c' hrem' with ⟨m, hm1, hm2⟩
    refine ⟨m + 1, ?_, ?_⟩
    · rw [iter_add (edgeStepCursor h) m 1]; exact hm1
    · rw [iter_add (edgeStepCursor h) m 1]; exact hm2

private theorem edge_advance_normSq {Edge : GInt → GInt → Prop} (h : EdgeBridgeData Edge)
    (c : EdgeWalkCursor Edge h.InZone) (hrem : c.rem = []) :
    ∃ m : Nat, (iter (edgeStepCursor h) m c).rem = [] ∧
               normSq c.dest.pt < normSq (iter (edgeStepCursor h) m c).dest.pt := by
  rcases c with ⟨curr, cp, rem, dest, hv⟩
  dsimp only at hrem
  subst hrem
  let c1 := edgeStepCursor h ⟨curr, cp, [], dest, hv⟩
  have hc1_dest : c1.dest = (h.stitch dest).dest :=
    edgeStepFromEmpty_dest dest.pt (h.stitch dest).seg (h.stitch dest).dest (h.stitch dest).chain
  rcases edge_reach_empty_rem h c1.rem c1 rfl with ⟨m, hm1, hm2⟩
  refine ⟨m + 1, ?_, ?_⟩
  · rw [iter_add (edgeStepCursor h) m 1]; exact hm1
  · rw [iter_add (edgeStepCursor h) m 1]
    change normSq dest.pt < normSq (iter (edgeStepCursor h) m c1).dest.pt
    rw [hm2, hc1_dest]
    exact (h.stitch dest).normInc

private theorem edge_reach_normSq_ge {Edge : GInt → GInt → Prop} (h : EdgeBridgeData Edge)
    (c0 : EdgeWalkCursor Edge h.InZone) (h0 : c0.rem = []) :
    ∀ R : Nat, ∃ n : Nat,
      (iter (edgeStepCursor h) n c0).rem = [] ∧
      R ≤ normSq (iter (edgeStepCursor h) n c0).dest.pt
  | 0 => ⟨0, h0, Nat.zero_le _⟩
  | R + 1 => by
    rcases edge_reach_normSq_ge h c0 h0 R with ⟨n, hn_rem, hn_le⟩
    rcases edge_advance_normSq h (iter (edgeStepCursor h) n c0) hn_rem with ⟨m, hm_rem, hm_lt⟩
    refine ⟨m + n, ?_, ?_⟩
    · rw [iter_add]; exact hm_rem
    · rw [iter_add]; omega

theorem edge_bridge_implies_resolution {Edge : GInt → GInt → Prop} (h : EdgeBridgeData Edge) :
    EdgeResolution Edge := by
  let c0 : EdgeWalkCursor Edge h.InZone :=
    { curr := h.anchor.pt
      currPrime := h.anchor.prime
      rem := []
      dest := h.anchor
      remValid := rfl }
  let f : Nat → GInt := fun n => (iter (edgeStepCursor h) n c0).curr
  refine ⟨f, ?_, ?_⟩
  · intro n
    refine ⟨(iter (edgeStepCursor h) n c0).currPrime, ?_⟩
    change Edge (iter (edgeStepCursor h) n c0).curr (iter (edgeStepCursor h) (n + 1) c0).curr
    rw [iter_succ_outer]
    exact edgeStepCursor_edge h (iter (edgeStepCursor h) n c0)
  · intro R
    rcases edge_reach_normSq_ge h c0 rfl (R + 1) with ⟨n, hn_rem, hn_ge⟩
    refine ⟨n, ?_⟩
    have hcurr : f n = (iter (edgeStepCursor h) n c0).dest.pt := by
      have hv := (iter (edgeStepCursor h) n c0).remValid
      rw [hn_rem] at hv
      exact hv
    rw [hcurr]
    omega

private def edge_buildChainData (Edge : GInt → GInt → Prop) (f : Nat → GInt) (hwalk : EdgeWalk Edge f) :
    ∀ (d i : Nat), { seg : List GInt // IsEdgeChain Edge (f i) seg (f (i + d + 1)) }
  | 0, i =>
    ⟨[f (i + 1)], .single (f i) (f (i + 1)) (hwalk i).1 (hwalk (i + 1)).1 (hwalk i).2⟩
  | d + 1, i =>
    let res := edge_buildChainData Edge f hwalk d (i + 1)
    have hchain : IsEdgeChain Edge (f i) (f (i + 1) :: res.val) (f (i + (d + 1) + 1)) := by
      have heq : (i + 1) + d + 1 = i + (d + 1) + 1 := by omega
      have hrest : IsEdgeChain Edge (f (i + 1)) res.val (f (i + (d + 1) + 1)) := by
        rw [← heq]; exact res.property
      exact .cons (f i) (f (i + 1)) (f (i + (d + 1) + 1)) res.val
        (hwalk i).1 (hwalk (i + 1)).1 (hwalk i).2 hrest
    ⟨f (i + 1) :: res.val, hchain⟩

theorem edge_resolution_iff_bridge (Edge : GInt → GInt → Prop) :
    EdgeResolution Edge ↔ Nonempty (EdgeBridgeData Edge) := by
  constructor
  · rintro ⟨f, hwalk, hesc⟩
    refine ⟨{
      InZone := IsRecordOn f
      anchor := ⟨f 0, (hwalk 0).1, ⟨0, rfl, fun m hm => by omega⟩⟩
      stitch := fun z =>
        let hn := z.inZone
        let n := Classical.choose hn
        have hspec := Classical.choose_spec hn
        let hN0 := hesc (normSq (f n))
        let N0 := Classical.choose hN0
        have hN0_gt : normSq (f n) < normSq (f N0) := Classical.choose_spec hN0
        let N := firstAboveAux f (normSq (f n)) 0 N0
        have hspecN := firstAboveAux_spec f (normSq (f n)) N0 0 (by rw [Nat.zero_add]; exact hN0_gt)
        have hn_lt_N : n < N := stitch_lt f n N hspec.2 hspecN.2.1
        have hN_eq : n + (N - n - 1) + 1 = N := by omega
        match edge_buildChainData Edge f hwalk (N - n - 1) n with
        | ⟨seg, hseg⟩ =>
          { seg := seg
            dest := ⟨f N, (hwalk N).1, ⟨N, rfl, fun m hm => Nat.lt_of_le_of_lt (hspecN.2.2 m (Nat.zero_le m) hm) hspecN.2.1⟩⟩
            chain := by
              change IsEdgeChain Edge z.pt seg (f N)
              rw [hspec.1, ← hN_eq]
              exact hseg
            normInc := by rw [hspec.1]; exact hspecN.2.1 }
    }⟩
  · rintro ⟨hBridge⟩
    exact edge_bridge_implies_resolution hBridge

theorem gaussianMoat_iff_euclideanEdge :
    GaussianMoatResolution ↔ ∃ K : Nat, EdgeResolution (EuclideanEdge K) := by
  rfl

theorem edge_resolution_mono {E1 E2 : GInt → GInt → Prop}
    (hsub : ∀ p q : GInt, E1 p q → E2 p q) :
    EdgeResolution E1 → EdgeResolution E2 := by
  rintro ⟨f, hwalk, hesc⟩
  exact ⟨f, fun n => ⟨(hwalk n).1, hsub (f n) (f (n + 1)) (hwalk n).2⟩, hesc⟩

private theorem neg_natAbs_le (z : Int) : -((z.natAbs : Nat) : Int) ≤ z := by
  cases z with
  | ofNat n => change -((n : Nat) : Int) ≤ (n : Int); omega
  | negSucc n => change -((n + 1 : Nat) : Int) ≤ -((n + 1 : Nat) : Int); omega

private def leastFactorFrom (n d : Nat) : Nat → Nat
  | 0 => n
  | rem + 1 => if n % d == 0 then d else leastFactorFrom n (d + 1) rem

private theorem leastFactorFrom_spec (n : Nat) (hn : 1 < n) :
    ∀ (rem d : Nat), 2 ≤ d → d ≤ n → n ≤ d + rem →
      2 ≤ leastFactorFrom n d rem ∧
      leastFactorFrom n d rem ≤ n ∧
      leastFactorFrom n d rem ∣ n ∧
      (∀ j, 2 ≤ j → (∀ j0, 2 ≤ j0 → j0 < d → n % j0 ≠ 0) → j < leastFactorFrom n d rem → n % j ≠ 0)
  | 0, d, hd2, hdn, hnd => by
    have heq : d = n := by omega
    subst heq
    dsimp only [leastFactorFrom]
    exact ⟨hd2, Nat.le_refl d, ⟨1, (Nat.mul_one d).symm⟩, fun j hj hprev hlt => hprev j hj hlt⟩
  | rem + 1, d, hd2, hdn, hnd => by
    dsimp only [leastFactorFrom]
    split
    · next htest =>
      have hmod0 : n % d = 0 := by
        cases hm : n % d with
        | zero => rfl
        | succ _ => rw [hm] at htest; cases htest
      exact ⟨hd2, hdn, dvd_of_mod_zero (by omega) hmod0, fun j hj hprev hlt => hprev j hj hlt⟩
    · next htest =>
      have hneq : n % d ≠ 0 := by intro hc; apply htest; rw [hc]; rfl
      have hdlt : d < n := by
        if heq : d = n then
          subst heq
          have hz : d % d = 0 := by
            have hm := mul_mod_zero d 1
            rwa [Nat.mul_one] at hm
          exact absurd hz hneq
        else omega
      have ih := leastFactorFrom_spec n hn rem (d + 1) (by omega) (by omega) (by omega)
      refine ⟨ih.1, ih.2.1, ih.2.2.1, ?_⟩
      intro j hj hprev hlt
      apply ih.2.2.2 j hj _ hlt
      intro j0 hj0 hj0lt
      if hj0d : j0 = d then subst hj0d; exact hneq
      else exact hprev j0 hj0 (by omega)

def leastPrimeFactor (n : Nat) : Nat :=
  leastFactorFrom n 2 n

theorem leastPrimeFactor_spec (n : Nat) (hn : 1 < n) :
    NatPrime (leastPrimeFactor n) ∧ leastPrimeFactor n ∣ n := by
  have sp := leastFactorFrom_spec n hn n 2 (by omega) (by omega) (by omega)
  let p := leastPrimeFactor n
  have hp2 : 2 ≤ p := sp.1
  have hpdvd : p ∣ n := sp.2.2.1
  have hmin : ∀ j, 2 ≤ j → j < p → n % j ≠ 0 := by
    intro j hj hlt
    exact sp.2.2.2 j hj (fun j0 hj0 hj0lt => by omega) hlt
  refine ⟨⟨by omega, ?_⟩, hpdvd⟩
  rintro d ⟨k, hk⟩
  if hd0 : d = 0 then subst hd0; rw [Nat.zero_mul] at hk; omega
  else if hk0 : k = 0 then subst hk0; rw [Nat.mul_zero] at hk; omega
  else if hd1 : d = 1 then left; exact hd1
  else
    have hd_le : d ≤ p := by
      change d ≤ leastPrimeFactor n
      rw [hk]
      cases k with
      | zero => cases hk0 rfl
      | succ k' => rw [Nat.mul_succ]; omega
    if hdlt : d < p then
      rcases hpdvd with ⟨t, ht⟩
      have hpk : p = d * k := hk
      have hdvdn : d ∣ n := ⟨k * t, by rw [ht, hpk]; ac_rfl⟩
      rcases hdvdn with ⟨w, hw⟩
      have hmod0 : n % d = 0 := by rw [hw]; exact mul_mod_zero d w
      exact absurd hmod0 (hmin d (by omega) hdlt)
    else
      right; omega

private def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

private theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => by decide
  | n + 1 => by
    have ih := fact_pos n
    unfold fact
    rw [Nat.succ_mul]
    omega

private theorem dvd_fact : ∀ (n k : Nat), 1 ≤ k → k ≤ n → k ∣ fact n
  | 0, _, hk1, hkn => by omega
  | n + 1, k, hk1, hkn => by
    if heq : k = n + 1 then
      subst heq
      exact ⟨fact n, rfl⟩
    else
      rcases dvd_fact n k hk1 (by omega) with ⟨t, ht⟩
      exact ⟨(n + 1) * t, by unfold fact; rw [ht]; ac_rfl⟩

private theorem even_mul_mod_four (k : Nat) : (2 * k) % 4 = 0 ∨ (2 * k) % 4 = 2 := by
  have hk := Nat.div_add_mod k 2
  have hr : k % 2 < 2 := Nat.mod_lt k (by decide)
  have hdecomp : 2 * k = 2 * (k % 2) + 4 * (k / 2) := by
    conv => lhs; rw [← hk]
    rw [Nat.left_distrib]
    omega
  rw [hdecomp, mod_add_four_mul]
  cases hk2 : k % 2 with
  | zero => left; rfl
  | succ r =>
    cases r with
    | zero => right; rfl
    | succ _ => rw [hk2] at hr; omega

private theorem exists_prime_3_mod_4_dvd_aux :
    ∀ (fuel m : Nat), m ≤ fuel → m % 4 = 3 → ∃ p : Nat, NatPrime p ∧ p % 4 = 3 ∧ p ∣ m
  | 0, m, hle, hm => by
    have hm0 : m = 0 := by omega
    subst hm0; cases hm
  | fuel + 1, m, hle, hm => by
    have hm_gt1 : 1 < m := by
      have := Nat.div_add_mod m 4
      omega
    have hlpf := leastPrimeFactor_spec m hm_gt1
    let p := leastPrimeFactor m
    have hp : NatPrime p := hlpf.1
    have hdvd : p ∣ m := hlpf.2
    have hp_lt4 : p % 4 < 4 := Nat.mod_lt p (by decide)
    if hp3 : p % 4 = 3 then
      exact ⟨p, hp, hp3, hdvd⟩
    else if hp_even : p % 4 = 0 ∨ p % 4 = 2 then
      exfalso
      have h2p : 2 ∣ p := by
        have hdiv := Nat.div_add_mod p 4
        rcases hp_even with h0 | h2
        · refine ⟨2 * (p / 4), by omega⟩
        · refine ⟨2 * (p / 4) + 1, by omega⟩
      have hp2 : p = 2 := by
        rcases hp.2 2 h2p with h1 | h2
        · cases h1
        · exact h2.symm
      rcases hdvd with ⟨q, hq⟩
      rw [hp2] at hq
      rcases even_mul_mod_four q with he0 | he2
      · rw [← hq, hm] at he0; cases he0
      · rw [← hq, hm] at he2; cases he2
    else
      have hp0 : p % 4 ≠ 0 := fun h => hp_even (Or.inl h)
      have hp2 : p % 4 ≠ 2 := fun h => hp_even (Or.inr h)
      have hp1 : p % 4 = 1 := by omega
      rcases hdvd with ⟨q, hq⟩
      have hq_pos : 0 < q := by
        cases q with | zero => rw [Nat.mul_zero] at hq; omega | succ _ => omega
      have hq_lt_m : q < m := by
        have hp1' : 1 < p := hp.1
        have h2q := nat_mul_le_left q (by omega : 2 ≤ p)
        have hqp : m = q * p := by rw [hq, Nat.mul_comm]
        omega
      have hq_mod3 : q % 4 = 3 := by
        have hp_div := Nat.div_add_mod p 4
        have hq_div := Nat.div_add_mod q 4
        have hqr : q % 4 < 4 := Nat.mod_lt q (by decide)
        have hdecomp : m = q % 4 + 4 * (4 * (p / 4) * (q / 4) + (p / 4) * (q % 4) + q / 4) := by
          rw [hq]
          conv => lhs; rw [← hp_div, ← hq_div, hp1]
          simp only [Nat.left_distrib, Nat.right_distrib, Nat.mul_assoc]
          have ha : (p / 4) * (4 * (q / 4)) = 4 * ((p / 4) * (q / 4)) := by ac_rfl
          rw [ha]
          omega
        rw [hdecomp, mod_add_four_mul] at hm
        have hmod_lt : (q % 4) % 4 = q % 4 := Nat.mod_eq_of_lt hqr
        rw [hmod_lt] at hm
        exact hm
      rcases exists_prime_3_mod_4_dvd_aux fuel q (by omega) hq_mod3 with ⟨r, hrp, hrmod, ⟨t, ht⟩⟩
      exact ⟨r, hrp, hrmod, ⟨p * t, by rw [hq, ht]; ac_rfl⟩⟩

theorem next_inert_prime_gt (N : Nat) :
    ∃ p : Nat, N < p ∧ NatPrime p ∧ p % 4 = 3 := by
  have hf := fact_pos (N + 1)
  let M := 4 * fact (N + 1) - 1
  have hM_eq : M = 3 + 4 * (fact (N + 1) - 1) := by
    unfold M; omega
  have hM_mod : M % 4 = 3 := by
    rw [hM_eq, mod_add_four_mul]
  rcases exists_prime_3_mod_4_dvd_aux M M (Nat.le_refl M) hM_mod with ⟨p, hp, hmod3, ⟨k, hk⟩⟩
  refine ⟨p, ?_, hp, hmod3⟩
  if hle : p ≤ N + 1 then
    exfalso
    have hp1 : 1 < p := hp.1
    rcases dvd_fact (N + 1) p (by omega) hle with ⟨t, ht⟩
    have h4pt : p * (4 * t) = p * k + 1 := by
      have h1 : 4 * fact (N + 1) = M + 1 := by unfold M; omega
      rw [ht] at h1
      have h2 : 4 * (p * t) = p * (4 * t) := by ac_rfl
      rw [h2, hk] at h1
      exact h1
    have hkl : k + 1 ≤ 4 * t := by
      if hlt : k < 4 * t then exact hlt
      else
        have hle' : 4 * t ≤ k := by omega
        have hm := nat_mul_le_left p hle'
        omega
    have hm := nat_mul_le_left p hkl
    rw [Nat.mul_succ] at hm
    omega
  else omega

/-- Extended Hodge-Bridge transition relation crossing Euclidean K=2 moats via inert primes. -/
def InertHodgeStep (z w : GInt) : Prop :=
  (z = ⟨1, 1⟩ ∧ w = ⟨3, 0⟩) ∨
  (z.im = 0 ∧ w.im = 0 ∧ 0 < z.re ∧ z.re < w.re)

theorem hodge_step_2_has_bridge :
    Nonempty (EdgeBridgeData (HodgeEdge 2 InertHodgeStep)) := by
  let InZone : GInt → Prop := fun z =>
    z = ⟨1, 1⟩ ∨ (z.im = 0 ∧ ∃ p : Nat, NatPrime p ∧ p % 4 = 3 ∧ z.re = Int.ofNat p)
  have h11_prime : IsGaussianPrime ⟨1, 1⟩ :=
    isGaussianPrime_of_NatPrime_normSq ⟨1, 1⟩ (isNatPrime_sound 2 (by decide))
  refine ⟨{
    InZone := InZone
    anchor := ⟨⟨1, 1⟩, h11_prime, Or.inl rfl⟩
    stitch := fun z => by
      have hz := z.inZone
      if h11 : z.pt = ⟨1, 1⟩ then
        refine {
          seg := [⟨3, 0⟩]
          dest := ⟨⟨3, 0⟩, prime_3_0_inert, Or.inr ⟨rfl, 3, isNatPrime_sound 3 (by decide), rfl, rfl⟩⟩
          chain := ?_
          normInc := by rw [h11]; decide
        }
        exact .single z.pt ⟨3, 0⟩ z.prime prime_3_0_inert (Or.inr (Or.inl ⟨h11, rfl⟩))
      else
        have htail : z.pt.im = 0 ∧ ∃ p : Nat, NatPrime p ∧ p % 4 = 3 ∧ z.pt.re = Int.ofNat p := by
          rcases hz with h | h
          · exact absurd h h11
          · exact h
        let q := Classical.choose htail.2
        have hq := Classical.choose_spec htail.2
        have hnext := next_inert_prime_gt q
        let p := Classical.choose hnext
        have hp := Classical.choose_spec hnext
        have hp_gprime : IsGaussianPrime ⟨Int.ofNat p, 0⟩ := by
          apply isGaussianPrime_of_inert_three_mod_four
          · change NatPrime ((Int.ofNat p).natAbs + (0 : Int).natAbs)
            have hsum : (Int.ofNat p).natAbs + (0 : Int).natAbs = p := rfl
            rw [hsum]; exact hp.2.1
          · change ((Int.ofNat p).natAbs + (0 : Int).natAbs) % 4 = 3
            have hsum : (Int.ofNat p).natAbs + (0 : Int).natAbs = p := rfl
            rw [hsum]; exact hp.2.2
          · exact Or.inr rfl
        have hedge : InertHodgeStep z.pt ⟨Int.ofNat p, 0⟩ := by
          right
          refine ⟨htail.1, rfl, ?_, ?_⟩
          · rw [hq.2.2]
            have hq1 : 1 < q := hq.1.1
            change 0 < (q : Int)
            omega
          · rw [hq.2.2]
            have hqp : q < p := hp.1
            change (q : Int) < (p : Int)
            omega
        have hnorm : normSq z.pt < normSq ⟨Int.ofNat p, 0⟩ := by
          have hz_norm : normSq z.pt = q * q := by
            unfold normSq
            rw [htail.1, hq.2.2]
            change q * q + 0 * 0 = q * q
            omega
          have hp_norm : normSq ⟨Int.ofNat p, 0⟩ = p * p := by
            unfold normSq
            change p * p + 0 * 0 = p * p
            omega
          rw [hz_norm, hp_norm]
          have hqp : q < p := hp.1
          have hq_le : q + 1 ≤ p := hqp
          have hm1 := nat_mul_le_left q hq_le
          have hm2 := nat_mul_le_left p hq_le
          rw [Nat.mul_succ] at hm1
          rw [Nat.mul_comm p (q + 1), Nat.succ_mul] at hm2
          have hq1 : 1 < q := hq.1.1
          omega
        exact {
          seg := [⟨Int.ofNat p, 0⟩]
          dest := ⟨⟨Int.ofNat p, 0⟩, hp_gprime, Or.inr ⟨rfl, p, hp.2.1, hp.2.2, rfl⟩⟩
          chain := .single z.pt ⟨Int.ofNat p, 0⟩ z.prime hp_gprime (Or.inr hedge)
          normInc := hnorm
        }
  }⟩

theorem hodge_step_2_resolves :
    EdgeResolution (HodgeEdge 2 InertHodgeStep) := by
  rcases hodge_step_2_has_bridge with ⟨hb⟩
  exact edge_bridge_implies_resolution hb

/-- R_ZFC amputation of the Hodge/Uraeus bridge relation reduces HodgeEdge to EuclideanEdge. -/
theorem rZFC_amputation_iff_euclidean (K : Nat) :
    EdgeResolution (EuclideanEdge K) ↔ EdgeResolution (HodgeEdge K (fun _ _ => False)) := by
  constructor
  · exact edge_resolution_mono (fun _ _ h => Or.inl h)
  · exact edge_resolution_mono (fun _ _ h => by
      rcases h with h1 | h2
      · exact h1
      · exact False.elim h2)

/-- Conditional Bridge Theorem:
    any BridgeRel with uniformly bounded distSq on Gaussian prime pairs turns
    EdgeResolution (HodgeEdge K0 BridgeRel) into GaussianMoatResolution. -/
theorem hodge_edge_bounded_implies_moat_resolution
    {K0 K1 : Nat} {BridgeRel : GInt → GInt → Prop}
    (hbound : ∀ z w : GInt, IsGaussianPrime z → IsGaussianPrime w →
      BridgeRel z w → distSq z w ≤ K1)
    (hres : EdgeResolution (HodgeEdge K0 BridgeRel)) :
    GaussianMoatResolution := by
  let K := if K0 ≤ K1 then K1 else K0
  rw [gaussianMoat_iff_euclideanEdge]
  refine ⟨K, ?_⟩
  rcases hres with ⟨f, hwalk, hesc⟩
  refine ⟨f, ?_, hesc⟩
  intro n
  refine ⟨(hwalk n).1, ?_⟩
  rcases (hwalk n).2 with hK0 | hRel
  · unfold EuclideanEdge
    dsimp only [K]
    split <;> omega
  · have hK1 : distSq (f n) (f (n + 1)) ≤ K1 :=
      hbound (f n) (f (n + 1)) (hwalk n).1 (hwalk (n + 1)).1 hRel
    unfold EuclideanEdge
    dsimp only [K]
    split <;> omega

/-- Pure inclusion variant via EuclideanEdge. -/
theorem hodge_edge_sub_euclidean_implies_moat_resolution
    {K0 K1 : Nat} {BridgeRel : GInt → GInt → Prop}
    (hsub : ∀ z w : GInt, BridgeRel z w → EuclideanEdge K1 z w)
    (hres : EdgeResolution (HodgeEdge K0 BridgeRel)) :
    GaussianMoatResolution :=
  hodge_edge_bounded_implies_moat_resolution (fun z w _ _ h => hsub z w h) hres

/-- Refutation of uniform boundedness for InertHodgeStep, even restricted to Gaussian primes. -/
theorem inertHodgeStep_prime_unbounded :
    ∀ K : Nat, ∃ z w : GInt,
      IsGaussianPrime z ∧ IsGaussianPrime w ∧
      InertHodgeStep z w ∧ ¬ EuclideanEdge K z w := by
  intro K
  rcases next_inert_prime_gt (K + 3) with ⟨p, hp_gt, hp_prime, hp_mod⟩
  have hw_prime : IsGaussianPrime ⟨Int.ofNat p, 0⟩ := by
    apply isGaussianPrime_of_inert_three_mod_four
    · change NatPrime ((Int.ofNat p).natAbs + (0 : Int).natAbs)
      have hsum : (Int.ofNat p).natAbs + (0 : Int).natAbs = p := rfl
      rw [hsum]; exact hp_prime
    · change ((Int.ofNat p).natAbs + (0 : Int).natAbs) % 4 = 3
      have hsum : (Int.ofNat p).natAbs + (0 : Int).natAbs = p := rfl
      rw [hsum]; exact hp_mod
    · exact Or.inr rfl
  refine ⟨⟨3, 0⟩, ⟨Int.ofNat p, 0⟩, prime_3_0_inert, hw_prime, ?_, ?_⟩
  · right
    refine ⟨rfl, rfl, by decide, ?_⟩
    change (3 : Int) < (p : Int)
    omega
  · intro hle
    unfold EuclideanEdge distSq normSq at hle
    change ((3 : Int) - Int.ofNat p).natAbs * ((3 : Int) - Int.ofNat p).natAbs +
           ((0 : Int) - 0).natAbs * ((0 : Int) - 0).natAbs ≤ K at hle
    cases hdiff : ((3 : Int) - Int.ofNat p) with
    | ofNat n =>
      have h1 : (3 : Int) - (p : Int) = (n : Int) := hdiff
      omega
    | negSucc n =>
      rw [hdiff] at hle
      have hn : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
      have h1 : (3 : Int) - (p : Int) = -((n + 1 : Nat) : Int) := by
        rw [← hn]; exact hdiff
      have hnat : (Int.negSucc n).natAbs = n + 1 := rfl
      have hz : ((0 : Int) - 0).natAbs = 0 := rfl
      rw [hnat, hz, Nat.mul_succ, Nat.zero_mul] at hle
      omega

theorem hodge_edge_prime_not_contained_in_euclidean :
    ∀ K : Nat, ∃ z w : GInt,
      IsGaussianPrime z ∧ IsGaussianPrime w ∧
      HodgeEdge 2 InertHodgeStep z w ∧ ¬ EuclideanEdge K z w := by
  intro K
  rcases inertHodgeStep_prime_unbounded K with ⟨z, w, hzp, hwp, hstep, hnot⟩
  exact ⟨z, w, hzp, hwp, Or.inr hstep, hnot⟩

theorem inertHodgeStep_fails_bounded_bridge_hyp :
    ¬ ∃ K1 : Nat, ∀ z w : GInt, IsGaussianPrime z → IsGaussianPrime w →
      InertHodgeStep z w → distSq z w ≤ K1 := by
  rintro ⟨K1, hbound⟩
  rcases inertHodgeStep_prime_unbounded K1 with ⟨z, w, hzp, hwp, hstep, hnot⟩
  exact hnot (hbound z w hzp hwp hstep)

/-- Arbitrarily wide composite bands on the positive real axis:
    4 * (K + 2)! + j is composite in Z[i] for every 2 ≤ j ≤ K + 2. -/
theorem real_axis_composite_gap (K : Nat) :
    ∀ j : Nat, 2 ≤ j → j ≤ K + 2 →
      ¬ IsGaussianPrime ⟨((4 * fact (K + 2) + j : Nat) : Int), 0⟩ := by
  intro j hj2 hjle
  rcases dvd_fact (K + 2) j (by omega) hjle with ⟨t, ht⟩
  have hfact_pos : 0 < fact (K + 2) := fact_pos (K + 2)
  have ht_pos : 0 < t := by
    cases t with
    | zero => rw [Nat.mul_zero] at ht; omega
    | succ _ => omega
  let a : GInt := ⟨(j : Int), 0⟩
  let b : GInt := ⟨((4 * t + 1 : Nat) : Int), 0⟩
  have hmul : (⟨((4 * fact (K + 2) + j : Nat) : Int), 0⟩ : GInt) = a * b := by
    apply ext
    · change ((4 * fact (K + 2) + j : Nat) : Int) =
             (j : Int) * ((4 * t + 1 : Nat) : Int) - 0 * 0
      rw [Int.zero_mul, Int.sub_zero]
      have hnat : 4 * fact (K + 2) + j = j * (4 * t + 1) := by
        rw [ht, Nat.left_distrib, Nat.mul_one]
        have ha : 4 * (j * t) = j * (4 * t) := by ac_rfl
        rw [ha]
      exact congrArg (fun n : Nat => (n : Int)) hnat
    · change (0 : Int) = (j : Int) * 0 + 0 * ((4 * t + 1 : Nat) : Int)
      rw [Int.mul_zero, Int.zero_mul, Int.add_zero]
  have ha_gt1 : 1 < normSq a := by
    unfold normSq
    change 1 < j * j + 0 * 0
    have hj1 : j = (j - 1) + 1 := by omega
    have hmul_j : j * j = j * (j - 1) + j := by
      calc j * j = j * ((j - 1) + 1) := by rw [← hj1]
        _ = j * (j - 1) + j := Nat.mul_succ j (j - 1)
    rw [hmul_j]
    omega
  have hb_gt1 : 1 < normSq b := by
    unfold normSq
    change 1 < (4 * t + 1) * (4 * t + 1) + 0 * 0
    rw [Nat.mul_succ]
    omega
  exact not_isGaussianPrime_of_factor hmul ha_gt1 hb_gt1

private theorem le_fact : ∀ m : Nat, m ≤ fact m
  | 0 => by decide
  | m + 1 => by
    have hpos := fact_pos m
    unfold fact
    cases hf : fact m with
    | zero => omega
    | succ k => rw [Nat.mul_succ]; omega

private theorem nat_sq_le_implies_le {d M : Nat} (h : d * d ≤ M) : d ≤ M := by
  if hle : d ≤ M then exact hle
  else
    have hlt : M + 1 ≤ d := by omega
    have hm1 := nat_mul_le_left (M + 1) hlt
    have hm2 := nat_mul_le_left d hlt
    rw [Nat.mul_comm d (M + 1)] at hm2
    have hsq : (M + 1) * (M + 1) ≤ d * d := Nat.le_trans hm1 hm2
    rw [Nat.mul_succ] at hsq
    omega

/-- No bounded-step Gaussian prime walk restricted to the positive real axis can escape. -/
theorem no_real_axis_bounded_escape (K : Nat) (f : Nat → GInt)
    (haxis : ∀ n : Nat, (f n).im = 0 ∧ 0 ≤ (f n).re)
    (hwalk : BoundedStepWalk K f) : ¬ Escapes f := by
  intro hesc
  let M : Nat := (f 0).re.natAbs + K
  let B : Nat := 4 * fact (M + 2)
  have hbound : ∀ n : Nat, (f n).re ≤ ((B + 1 : Nat) : Int) := by
    intro n
    induction n with
    | zero =>
      have h0 : 0 ≤ (f 0).re := (haxis 0).2
      have hle_M : M ≤ fact (M + 2) := Nat.le_trans (by omega : M ≤ M + 2) (le_fact (M + 2))
      cases hz : (f 0).re with
      | ofNat a =>
        have ha : (f 0).re.natAbs = a := by rw [hz]; rfl
        have hM : a ≤ M := by dsimp only [M]; rw [ha]; omega
        have hB : a ≤ B + 1 := by dsimp only [B]; omega
        change (a : Int) ≤ ((B + 1 : Nat) : Int)
        omega
      | negSucc a =>
        have hn : Int.negSucc a = -((a + 1 : Nat) : Int) := rfl
        rw [hz, hn] at h0
        omega
    | succ n ih =>
      have hstep := (hwalk n).2
      have hdist : ((f n).re - (f (n + 1)).re).natAbs ≤ M := by
        have hsq : ((f n).re - (f (n + 1)).re).natAbs *
                   ((f n).re - (f (n + 1)).re).natAbs ≤ M := by
          unfold distSq normSq at hstep
          change ((f n).re - (f (n + 1)).re).natAbs * ((f n).re - (f (n + 1)).re).natAbs +
                 ((f n).im - (f (n + 1)).im).natAbs * ((f n).im - (f (n + 1)).im).natAbs ≤ K at hstep
          have hM : K ≤ M := by dsimp only [M]; omega
          omega
        exact nat_sq_le_implies_le hsq
      have hnext_ge : 0 ≤ (f (n + 1)).re := (haxis (n + 1)).2
      have hdiff_le : (f (n + 1)).re - (f n).re ≤ (M : Int) := by
        cases hdf : ((f n).re - (f (n + 1)).re) with
        | ofNat a =>
          have h1 : (f n).re - (f (n + 1)).re = (a : Int) := hdf
          omega
        | negSucc a =>
          have hn : Int.negSucc a = -((a + 1 : Nat) : Int) := rfl
          have h1 : (f n).re - (f (n + 1)).re = -((a + 1 : Nat) : Int) := by
            rw [← hn]; exact hdf
          have ha : ((f n).re - (f (n + 1)).re).natAbs = a + 1 := by rw [hdf]; rfl
          omega
      cases hnext : (f (n + 1)).re with
      | negSucc a =>
        have hn : Int.negSucc a = -((a + 1 : Nat) : Int) := rfl
        rw [hnext, hn] at hnext_ge
        omega
      | ofNat a =>
        rw [hnext] at hdiff_le
        change (a : Int) - (f n).re ≤ (M : Int) at hdiff_le
        if ha_le : a ≤ B + 1 then
          change (a : Int) ≤ ((B + 1 : Nat) : Int)
          omega
        else
          exfalso
          have ha_ge : B + 2 ≤ a := by omega
          have ha_upper : a ≤ B + 1 + M := by omega
          let j : Nat := a - B
          have hj2 : 2 ≤ j := by dsimp only [j]; omega
          have hjle : j ≤ M + 2 := by dsimp only [j]; omega
          have hgap := real_axis_composite_gap M j hj2 hjle
          have hpt : f (n + 1) = ⟨((B + j : Nat) : Int), 0⟩ := by
            apply ext
            · have hBj : a = B + j := by dsimp only [j]; omega
              rw [hnext, hBj]
              rfl
            · exact (haxis (n + 1)).1
          rw [← hpt] at hgap
          exact hgap (hwalk (n + 1)).1
  rcases hesc ((B + 1) * (B + 1)) with ⟨n, hn⟩
  have hre := hbound n
  have hge := (haxis n).2
  have him := (haxis n).1
  cases hfn : (f n).re with
  | negSucc a =>
    have hneg : Int.negSucc a = -((a + 1 : Nat) : Int) := rfl
    rw [hfn, hneg] at hge
    omega
  | ofNat a =>
    rw [hfn] at hre
    change (a : Int) ≤ ((B + 1 : Nat) : Int) at hre
    have ha_le : a ≤ B + 1 := by omega
    have hnorm : normSq (f n) ≤ (B + 1) * (B + 1) := by
      unfold normSq
      have hre_abs : (f n).re.natAbs = a := by rw [hfn]; rfl
      have him_abs : (f n).im.natAbs = 0 := by rw [him]; rfl
      rw [hre_abs, him_abs, Nat.zero_mul, Nat.add_zero]
      have hm1 := nat_mul_le_left a ha_le
      have hm2 := nat_mul_le_left (B + 1) ha_le
      rw [Nat.mul_comm (B + 1) a] at hm2
      exact Nat.le_trans hm1 hm2
    omega

/-- Minimal real-axis Hodge transition: jumps only to the immediate next real-axis Gaussian prime. -/
def NextInertStep (z w : GInt) : Prop :=
  (z = ⟨1, 1⟩ ∧ w = ⟨3, 0⟩) ∨
  (z.im = 0 ∧ w.im = 0 ∧ 0 < z.re ∧ z.re < w.re ∧
    ∀ u : Int, z.re < u → u < w.re → ¬ IsGaussianPrime ⟨u, 0⟩)

/-- Symmetrized Hodge edge adjacency on Z[i]. -/
def SymHodgeEdge (z w : GInt) : Prop :=
  HodgeEdge 2 NextInertStep z w ∨ HodgeEdge 2 NextInertStep w z

/-- Non-Euclidean Hodge path distance relation on Z[i]. -/
inductive HodgePath : Nat → GInt → GInt → Prop where
  | refl (z : GInt) : HodgePath 0 z z
  | step {L : Nat} {z u w : GInt} :
      SymHodgeEdge z u → HodgePath L u w → HodgePath (L + 1) z w

theorem hodgePath_trans {L1 L2 : Nat} {z u w : GInt}
    (h1 : HodgePath L1 z u) (h2 : HodgePath L2 u w) :
    HodgePath (L1 + L2) z w := by
  revert h2
  induction h1 with
  | refl _ =>
    intro h2
    rw [Nat.zero_add]
    exact h2
  | step he _ ih =>
    intro h2
    rw [Nat.succ_add]
    exact HodgePath.step he (ih h2)

private theorem symHodgeEdge_symm {z w : GInt} (h : SymHodgeEdge z w) : SymHodgeEdge w z := by
  rcases h with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

theorem hodgePath_symm {L : Nat} {z w : GInt} (h : HodgePath L z w) :
    HodgePath L w z := by
  induction h with
  | refl _ => exact HodgePath.refl _
  | step he _ ih =>
    exact hodgePath_trans ih (HodgePath.step (symHodgeEdge_symm he) (HodgePath.refl _))

private theorem symHodgeEdge_unit_re (x y : Int) :
    SymHodgeEdge ⟨x, y⟩ ⟨x + 1, y⟩ := by
  left; left
  unfold distSq normSq
  change (x - (x + 1)).natAbs * (x - (x + 1)).natAbs +
         (y - y).natAbs * (y - y).natAbs ≤ 2
  have hx : x - (x + 1) = -1 := by omega
  have hy : y - y = 0 := by omega
  rw [hx, hy]
  decide

private theorem symHodgeEdge_unit_im (x y : Int) :
    SymHodgeEdge ⟨x, y⟩ ⟨x, y + 1⟩ := by
  left; left
  unfold distSq normSq
  change (x - x).natAbs * (x - x).natAbs +
         (y - (y + 1)).natAbs * (y - (y + 1)).natAbs ≤ 2
  have hx : x - x = 0 := by omega
  have hy : y - (y + 1) = -1 := by omega
  rw [hx, hy]
  decide

private theorem hodgePath_re_nat (y : Int) :
    ∀ n : Nat, HodgePath n ⟨0, y⟩ ⟨(n : Int), y⟩
  | 0 => HodgePath.refl _
  | n + 1 =>
    have ih := hodgePath_re_nat y n
    have hstep : SymHodgeEdge ⟨(n : Int), y⟩ ⟨((n + 1 : Nat) : Int), y⟩ := by
      have heq : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [heq]
      exact symHodgeEdge_unit_re (n : Int) y
    hodgePath_trans ih (HodgePath.step hstep (HodgePath.refl _))

private theorem hodgePath_re_neg (y : Int) :
    ∀ n : Nat, HodgePath (n + 1) ⟨Int.negSucc n, y⟩ ⟨0, y⟩
  | 0 =>
    have hstep : SymHodgeEdge ⟨Int.negSucc 0, y⟩ ⟨0, y⟩ := by
      have h0 : (0 : Int) = Int.negSucc 0 + 1 := by decide
      rw [h0]
      exact symHodgeEdge_unit_re (Int.negSucc 0) y
    HodgePath.step hstep (HodgePath.refl _)
  | n + 1 =>
    have ih := hodgePath_re_neg y n
    have hstep : SymHodgeEdge ⟨Int.negSucc (n + 1), y⟩ ⟨Int.negSucc n, y⟩ := by
      have heq : Int.negSucc n = Int.negSucc (n + 1) + 1 := by
        have h1 : Int.negSucc (n + 1) = -((n + 2 : Nat) : Int) := rfl
        have h2 : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
        rw [h1, h2]; omega
      rw [heq]
      exact symHodgeEdge_unit_re (Int.negSucc (n + 1)) y
    HodgePath.step hstep ih

private theorem hodgePath_im_nat (x : Int) :
    ∀ n : Nat, HodgePath n ⟨x, 0⟩ ⟨x, (n : Int)⟩
  | 0 => HodgePath.refl _
  | n + 1 =>
    have ih := hodgePath_im_nat x n
    have hstep : SymHodgeEdge ⟨x, (n : Int)⟩ ⟨x, ((n + 1 : Nat) : Int)⟩ := by
      have heq : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [heq]
      exact symHodgeEdge_unit_im x (n : Int)
    hodgePath_trans ih (HodgePath.step hstep (HodgePath.refl _))

private theorem hodgePath_im_neg (x : Int) :
    ∀ n : Nat, HodgePath (n + 1) ⟨x, Int.negSucc n⟩ ⟨x, 0⟩
  | 0 =>
    have hstep : SymHodgeEdge ⟨x, Int.negSucc 0⟩ ⟨x, 0⟩ := by
      have h0 : (0 : Int) = Int.negSucc 0 + 1 := by decide
      rw [h0]
      exact symHodgeEdge_unit_im x (Int.negSucc 0)
    HodgePath.step hstep (HodgePath.refl _)
  | n + 1 =>
    have ih := hodgePath_im_neg x n
    have hstep : SymHodgeEdge ⟨x, Int.negSucc (n + 1)⟩ ⟨x, Int.negSucc n⟩ := by
      have heq : Int.negSucc n = Int.negSucc (n + 1) + 1 := by
        have h1 : Int.negSucc (n + 1) = -((n + 2 : Nat) : Int) := rfl
        have h2 : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
        rw [h1, h2]; omega
      rw [heq]
      exact symHodgeEdge_unit_im x (Int.negSucc (n + 1))
    HodgePath.step hstep ih

private theorem hodgePath_from_zero (z : GInt) :
    ∃ L : Nat, HodgePath L 0 z := by
  have hx : ∃ Lx : Nat, HodgePath Lx ⟨0, 0⟩ ⟨z.re, 0⟩ := by
    cases hre : z.re with
    | ofNat n => exact ⟨n, hodgePath_re_nat 0 n⟩
    | negSucc n => exact ⟨n + 1, hodgePath_symm (hodgePath_re_neg 0 n)⟩
  have hy : ∃ Ly : Nat, HodgePath Ly ⟨z.re, 0⟩ ⟨z.re, z.im⟩ := by
    cases him : z.im with
    | ofNat n => exact ⟨n, hodgePath_im_nat z.re n⟩
    | negSucc n => exact ⟨n + 1, hodgePath_symm (hodgePath_im_neg z.re n)⟩
  rcases hx with ⟨Lx, hpx⟩
  rcases hy with ⟨Ly, hpy⟩
  have hz : (⟨z.re, z.im⟩ : GInt) = z := by cases z; rfl
  have h0 : (⟨0, 0⟩ : GInt) = 0 := rfl
  rw [h0] at hpx
  rw [hz] at hpy
  exact ⟨Lx + Ly, hodgePath_trans hpx hpy⟩

/-- Every pair in Z[i] has a finite Hodge path length. -/
theorem hodgePath_connected (z w : GInt) :
    ∃ L : Nat, HodgePath L z w := by
  rcases hodgePath_from_zero z with ⟨Lz, hpz⟩
  rcases hodgePath_from_zero w with ⟨Lw, hpw⟩
  exact ⟨Lz + Lw, hodgePath_trans (hodgePath_symm hpz) hpw⟩

/-- Count of positive real-axis Gaussian primes up to k. -/
noncomputable def inertCount : Nat → Nat
  | 0 => 0
  | k + 1 =>
    inertCount k +
      @ite Nat (IsGaussianPrime ⟨Int.ofNat (k + 1), 0⟩)
        (Classical.propDecidable _) 1 0

private theorem inertCount_succ (k : Nat) :
    inertCount (k + 1) =
      inertCount k + @ite Nat (IsGaussianPrime ⟨Int.ofNat (k + 1), 0⟩)
        (Classical.propDecidable _) 1 0 := rfl

private theorem not_prime_1_0 : ¬ IsGaussianPrime ⟨1, 0⟩ :=
  not_isGaussianPrime_of_unit (by rfl)

private theorem not_prime_2_0 : ¬ IsGaussianPrime ⟨2, 0⟩ :=
  not_isGaussianPrime_of_factor (a := ⟨1, 1⟩) (b := ⟨1, -1⟩) (by rfl) (by decide) (by decide)

private theorem inertCount_1 : inertCount 1 = 0 := by
  change inertCount (0 + 1) = 0
  rw [inertCount_succ]
  change inertCount 0 + @ite Nat (IsGaussianPrime ⟨1, 0⟩) (Classical.propDecidable _) 1 0 = 0
  rw [if_neg not_prime_1_0]
  rfl

private theorem inertCount_2 : inertCount 2 = 0 := by
  change inertCount (1 + 1) = 0
  rw [inertCount_succ]
  change inertCount 1 + @ite Nat (IsGaussianPrime ⟨2, 0⟩) (Classical.propDecidable _) 1 0 = 0
  rw [if_neg not_prime_2_0, inertCount_1]

private theorem inertCount_3 : inertCount 3 = 1 := by
  change inertCount (2 + 1) = 1
  rw [inertCount_succ]
  change inertCount 2 + @ite Nat (IsGaussianPrime ⟨3, 0⟩) (Classical.propDecidable _) 1 0 = 1
  rw [if_pos prime_3_0_inert, inertCount_2]

private theorem inertCount_mono : ∀ (a b : Nat), a ≤ b → inertCount a ≤ inertCount b
  | a, 0, hab => by
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl 0
  | a, b + 1, hab => by
    if heq : a = b + 1 then
      subst heq; exact Nat.le_refl _
    else
      have ih := inertCount_mono a b (by omega)
      rw [inertCount_succ b]
      omega

private theorem inertCount_succ_le (k : Nat) :
    inertCount (k + 1) ≤ inertCount k + 1 := by
  rw [inertCount_succ k]
  split <;> omega

private theorem inertCount_eq_of_no_prime (a : Nat) :
    ∀ (b : Nat), a ≤ b →
      (∀ u : Nat, a < u → u ≤ b → ¬ IsGaussianPrime ⟨Int.ofNat u, 0⟩) →
      inertCount b = inertCount a := by
  intro b
  induction b with
  | zero =>
    intro hab _
    have ha : a = 0 := by omega
    subst ha; rfl
  | succ b ih =>
    intro hab hno
    if heq : a = b + 1 then
      subst heq; rfl
    else
      have hle : a ≤ b := by omega
      have ihb := ih hle (fun u hu1 hu2 => hno u hu1 (by omega))
      rw [inertCount_succ b]
      have hnp : ¬ IsGaussianPrime ⟨Int.ofNat (b + 1), 0⟩ :=
        hno (b + 1) (by omega) (Nat.le_refl (b + 1))
      rw [if_neg hnp, ihb, Nat.add_zero]

private theorem inertCount_next_le (a b : Nat) (hab : a < b)
    (hno : ∀ u : Nat, a < u → u < b → ¬ IsGaussianPrime ⟨Int.ofNat u, 0⟩) :
    inertCount b ≤ inertCount a + 1 := by
  have hb1 : b = (b - 1) + 1 := by omega
  have heq : inertCount (b - 1) = inertCount a :=
    inertCount_eq_of_no_prime a (b - 1) (by omega) (fun u hu1 hu2 => hno u hu1 (by omega))
  have hstep := inertCount_succ_le (b - 1)
  rw [← hb1, heq] at hstep
  exact hstep

private theorem inertCount_next_eq (a b : Nat) (hab : a < b)
    (hb : IsGaussianPrime ⟨Int.ofNat b, 0⟩)
    (hno : ∀ u : Nat, a < u → u < b → ¬ IsGaussianPrime ⟨Int.ofNat u, 0⟩) :
    inertCount b = inertCount a + 1 := by
  have hb1 : b = (b - 1) + 1 := by omega
  have heq : inertCount (b - 1) = inertCount a :=
    inertCount_eq_of_no_prime a (b - 1) (by omega) (fun u hu1 hu2 => hno u hu1 (by omega))
  conv => lhs; rw [hb1]
  rw [inertCount_succ (b - 1), ← hb1, if_pos hb, heq]

private theorem hodgeEdge_nextInert_inertCount_diff {z w : GInt}
    (h : HodgeEdge 2 NextInertStep z w) :
    inertCount z.re.natAbs ≤ inertCount w.re.natAbs + 1 ∧
    inertCount w.re.natAbs ≤ inertCount z.re.natAbs + 1 := by
  rcases h with hdist | hstep
  · unfold distSq normSq at hdist
    have hxy := nat_sq_add_sq_le_two hdist
    have hr := int_natAbs_sub_le_one z.re w.re hxy.1
    constructor
    · have h1 := inertCount_mono z.re.natAbs (w.re.natAbs + 1) hr.1
      have h2 := inertCount_succ_le w.re.natAbs
      omega
    · have h1 := inertCount_mono w.re.natAbs (z.re.natAbs + 1) hr.2
      have h2 := inertCount_succ_le z.re.natAbs
      omega
  · rcases hstep with ⟨hz, hw⟩ | ⟨hzim, hwim, hzpos, hzw, hno⟩
    · subst hz; subst hw
      have h1 : (⟨1, 1⟩ : GInt).re.natAbs = 1 := rfl
      have h3 : (⟨3, 0⟩ : GInt).re.natAbs = 3 := rfl
      rw [h1, h3, inertCount_1, inertCount_3]
      decide
    · cases hzr : z.re with
      | negSucc a =>
        have hn : Int.negSucc a = -((a + 1 : Nat) : Int) := rfl
        rw [hzr, hn] at hzpos
        omega
      | ofNat a =>
        cases hwr : w.re with
        | negSucc b =>
          have hn : Int.negSucc b = -((b + 1 : Nat) : Int) := rfl
          rw [hzr, hwr, hn] at hzw
          omega
        | ofNat b =>
          change inertCount a ≤ inertCount b + 1 ∧ inertCount b ≤ inertCount a + 1
          rw [hzr] at hzpos hzw hno
          rw [hwr] at hzw hno
          change (0 : Int) < (a : Int) at hzpos
          change (a : Int) < (b : Int) at hzw
          have hab : a < b := by omega
          constructor
          · have hm := inertCount_mono a b (by omega)
            omega
          · refine inertCount_next_le a b hab ?_
            intro u hu1 hu2
            apply hno (Int.ofNat u)
            · change (a : Int) < (u : Int); omega
            · change (u : Int) < (b : Int); omega

private theorem symHodgeEdge_inertCount_diff {z w : GInt}
    (h : SymHodgeEdge z w) :
    inertCount z.re.natAbs ≤ inertCount w.re.natAbs + 1 ∧
    inertCount w.re.natAbs ≤ inertCount z.re.natAbs + 1 := by
  rcases h with h1 | h2
  · exact hodgeEdge_nextInert_inertCount_diff h1
  · have hs := hodgeEdge_nextInert_inertCount_diff h2
    exact ⟨hs.2, hs.1⟩

theorem hodgePath_inertCount_bound {L : Nat} {z w : GInt} (h : HodgePath L z w) :
    inertCount w.re.natAbs ≤ inertCount z.re.natAbs + L := by
  induction h with
  | refl _ => omega
  | step he _ ih =>
    have hd := (symHodgeEdge_inertCount_diff he).2
    omega

private theorem exists_least_above_aux (P : Nat → Prop) (q : Nat) :
    ∀ (fuel n : Nat), n ≤ fuel → q < n → P n →
      ∃ m : Nat, q < m ∧ P m ∧ ∀ u : Nat, q < u → u < m → ¬ P u
  | 0, n, hle, hqn, _ => by omega
  | fuel + 1, n, hle, hqn, hPn =>
    match Classical.em (∃ u : Nat, q < u ∧ u < n ∧ P u) with
    | Or.inl ⟨u, hqu, hun, hPu⟩ =>
      exists_least_above_aux P q fuel u (by omega) hqu hPu
    | Or.inr hno =>
      ⟨n, hqn, hPn, fun u hqu hun hPu => hno ⟨u, hqu, hun, hPu⟩⟩

private structure InertSeqNode (n : Nat) where
  pt    : GInt
  prime : IsGaussianPrime pt
  geN   : n ≤ pt.re.natAbs
  count : inertCount pt.re.natAbs = n
  spine : (n = 0 ∧ pt = ⟨1, 1⟩) ∨ (0 < n ∧ pt.im = 0 ∧ 0 < pt.re)

private noncomputable def stepInertSeqNode :
    (n : Nat) → (prev : InertSeqNode n) →
    { nx : InertSeqNode (n + 1) // NextInertStep prev.pt nx.pt }
  | 0, prev =>
    have h11 : prev.pt = ⟨1, 1⟩ := by
      rcases prev.spine with ⟨_, h⟩ | ⟨hgt, _⟩
      · exact h
      · omega
    ⟨ { pt := ⟨3, 0⟩
        prime := prime_3_0_inert
        geN := by decide
        count := inertCount_3
        spine := Or.inr ⟨by decide, rfl, by decide⟩ }
    , Or.inl ⟨h11, rfl⟩ ⟩
  | k + 1, prev =>
    have hsp : prev.pt.im = 0 ∧ 0 < prev.pt.re := by
      rcases prev.spine with ⟨hk, _⟩ | ⟨_, him, hpos⟩
      · omega
      · exact ⟨him, hpos⟩
    let q : Nat := prev.pt.re.natAbs
    have hq_eq : prev.pt.re = Int.ofNat q := by
      cases hre : prev.pt.re with
      | ofNat a =>
        have ha : q = a := by dsimp only [q]; rw [hre]; rfl
        rw [ha]
      | negSucc a =>
        have hn : Int.negSucc a = -((a + 1 : Nat) : Int) := rfl
        have hpos := hsp.2
        rw [hre, hn] at hpos
        omega
    have hex_p := next_inert_prime_gt q
    let p := Classical.choose hex_p
    have hp := Classical.choose_spec hex_p
    have hp_gprime : IsGaussianPrime ⟨Int.ofNat p, 0⟩ := by
      apply isGaussianPrime_of_inert_three_mod_four
      · change NatPrime ((Int.ofNat p).natAbs + (0 : Int).natAbs)
        have hsum : (Int.ofNat p).natAbs + (0 : Int).natAbs = p := rfl
        rw [hsum]; exact hp.2.1
      · change ((Int.ofNat p).natAbs + (0 : Int).natAbs) % 4 = 3
        have hsum : (Int.ofNat p).natAbs + (0 : Int).natAbs = p := rfl
        rw [hsum]; exact hp.2.2
      · exact Or.inr rfl
    have hmin := exists_least_above_aux (fun u => IsGaussianPrime ⟨Int.ofNat u, 0⟩) q p p
      (Nat.le_refl p) hp.1 hp_gprime
    let m := Classical.choose hmin
    have hm := Classical.choose_spec hmin
    have hm_count : inertCount m = k + 2 := by
      have hc := inertCount_next_eq q m hm.1 hm.2.1 hm.2.2
      have hqc : inertCount q = k + 1 := prev.count
      rw [hqc] at hc
      exact hc
    have hm_ge : k + 2 ≤ m := by
      have h1 : k + 1 ≤ q := prev.geN
      have h2 := hm.1
      omega
    have hm_pos : (0 : Int) < Int.ofNat m := by
      have h2 := hm.1
      change (0 : Int) < (m : Int)
      omega
    have hstep : NextInertStep prev.pt ⟨Int.ofNat m, 0⟩ := by
      right
      refine ⟨hsp.1, rfl, hsp.2, ?_, ?_⟩
      · rw [hq_eq]
        have h2 := hm.1
        change (q : Int) < (m : Int)
        omega
      · intro u hu1 hu2
        rw [hq_eq] at hu1
        revert hu1 hu2
        cases u with
        | negSucc a =>
          intro hu1 _
          have hn : Int.negSucc a = -((a + 1 : Nat) : Int) := rfl
          rw [hn] at hu1
          change (q : Int) < -((a + 1 : Nat) : Int) at hu1
          omega
        | ofNat a =>
          intro hu1 hu2
          change (q : Int) < (a : Int) at hu1
          change (a : Int) < (m : Int) at hu2
          exact hm.2.2 a (by omega) (by omega)
    ⟨ { pt := ⟨Int.ofNat m, 0⟩
        prime := hm.2.1
        geN := hm_ge
        count := hm_count
        spine := Or.inr ⟨by omega, rfl, hm_pos⟩ }
    , hstep ⟩

private noncomputable def inertSeqNode : (n : Nat) → InertSeqNode n
  | 0 =>
    { pt := ⟨1, 1⟩
      prime := isGaussianPrime_of_NatPrime_normSq ⟨1, 1⟩ (isNatPrime_sound 2 (by decide))
      geN := by decide
      count := inertCount_1
      spine := Or.inl ⟨rfl, rfl⟩ }
  | n + 1 => (stepInertSeqNode n (inertSeqNode n)).val

/-- Non-Euclidean Resolution: an infinite nearest-inert-prime walk resolves HodgeEdge 2 NextInertStep. -/
theorem nextInert_step_2_resolves :
    EdgeResolution (HodgeEdge 2 NextInertStep) := by
  let f : Nat → GInt := fun n => (inertSeqNode n).pt
  refine ⟨f, ?_, ?_⟩
  · intro n
    exact ⟨(inertSeqNode n).prime, Or.inr (stepInertSeqNode n (inertSeqNode n)).property⟩
  · intro R
    refine ⟨R + 1, ?_⟩
    have hge : R + 1 ≤ (f (R + 1)).re.natAbs := (inertSeqNode (R + 1)).geN
    have hle1 : 1 ≤ (f (R + 1)).re.natAbs := by omega
    have hmul := nat_mul_le_left (f (R + 1)).re.natAbs hle1
    rw [Nat.mul_one] at hmul
    unfold normSq
    omega

theorem nextInert_step_2_has_bridge :
    Nonempty (EdgeBridgeData (HodgeEdge 2 NextInertStep)) :=
  (edge_resolution_iff_bridge (HodgeEdge 2 NextInertStep)).mp nextInert_step_2_resolves

/-- Complete Non-Euclidean Bounded-Step Escape Theorem:
    There exists an infinite Gaussian prime walk f with unit Hodge step (HodgePath 1),
    unbounded escape in the Hodge metric itself (every path from 0 to f n has length ≥ n),
    and unbounded escape in Euclidean normSq. -/
theorem non_euclidean_hodge_bounded_walk_resolves :
    ∃ f : Nat → GInt,
      (∀ n : Nat, IsGaussianPrime (f n)) ∧
      (∀ n : Nat, HodgePath 1 (f n) (f (n + 1))) ∧
      (∀ n L : Nat, HodgePath L 0 (f n) → n ≤ L) ∧
      Escapes f := by
  let f : Nat → GInt := fun n => (inertSeqNode n).pt
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (inertSeqNode n).prime
  · intro n
    exact HodgePath.step (Or.inl (Or.inr (stepInertSeqNode n (inertSeqNode n)).property)) (HodgePath.refl _)
  · intro n L hpath
    have hb := hodgePath_inertCount_bound hpath
    have h0 : (0 : GInt).re.natAbs = 0 := rfl
    have h0c : inertCount 0 = 0 := rfl
    have hfn : inertCount (f n).re.natAbs = n := (inertSeqNode n).count
    rw [h0, h0c, Nat.zero_add, hfn] at hb
    exact hb
  · intro R
    refine ⟨R + 1, ?_⟩
    have hge : R + 1 ≤ (f (R + 1)).re.natAbs := (inertSeqNode (R + 1)).geN
    have hle1 : 1 ≤ (f (R + 1)).re.natAbs := by omega
    have hmul := nat_mul_le_left (f (R + 1)).re.natAbs hle1
    rw [Nat.mul_one] at hmul
    unfold normSq
    omega

-- ============================================================================
-- PART VIII: Finite-Prime CRT vs. Unbounded Column Density (Obstruction Gap)
-- ============================================================================

private def extGcd : (a b : Nat) → { r : Nat × Int × Int //
    r.1 ∣ a ∧ r.1 ∣ b ∧ (a : Int) * r.2.1 + (b : Int) * r.2.2 = (r.1 : Int) }
  | a, 0 => ⟨(a, 1, 0), ⟨1, (Nat.mul_one a).symm⟩, ⟨0, (Nat.mul_zero a).symm⟩, by
      change (a : Int) * 1 + (0 : Int) * 0 = (a : Int)
      rw [Int.mul_one, Int.mul_zero, Int.add_zero]⟩
  | a, b + 1 =>
    let res := extGcd (b + 1) (a % (b + 1))
    let d := res.val.1
    let u := res.val.2.1
    let v := res.val.2.2
    have hd1 : d ∣ b + 1 := res.property.1
    have hd2 : d ∣ a % (b + 1) := res.property.2.1
    have hbez : ((b + 1 : Nat) : Int) * u + ((a % (b + 1) : Nat) : Int) * v = (d : Int) :=
      res.property.2.2
    have hdiv : a = (b + 1) * (a / (b + 1)) + a % (b + 1) := (Nat.div_add_mod a (b + 1)).symm
    have hda : d ∣ a := by
      rcases hd1 with ⟨k1, hk1⟩
      rcases hd2 with ⟨k2, hk2⟩
      refine ⟨k1 * (a / (b + 1)) + k2, ?_⟩
      rw [Nat.left_distrib]
      have hassoc : d * (k1 * (a / (b + 1))) = (d * k1) * (a / (b + 1)) := by ac_rfl
      rw [hassoc, ← hk1, ← hk2, ← hdiv]
    have hbez' : (a : Int) * v + ((b + 1 : Nat) : Int) * (u - ((a / (b + 1) : Nat) : Int) * v) = (d : Int) := by
      have ha_int : (a : Int) = ((b + 1 : Nat) : Int) * ((a / (b + 1) : Nat) : Int) + ((a % (b + 1) : Nat) : Int) := by
        have h := congrArg (fun x : Nat => (x : Int)) hdiv
        change (a : Int) = Int.ofNat ((b + 1) * (a / (b + 1)) + a % (b + 1)) at h
        exact h
      rw [ha_int]
      simp only [Int.add_mul, Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_assoc]
      omega
    ⟨(d, v, u - ((a / (b + 1) : Nat) : Int) * v), hda, hd1, hbez'⟩
termination_by _ b => b
decreasing_by exact Nat.mod_lt a (Nat.succ_pos b)

def GIntDvd (q z : GInt) : Prop :=
  ∃ w : GInt, z = q * w

theorem gintDvd_implies_normSq_dvd {q z : GInt} (h : GIntDvd q z) :
    normSq q ∣ normSq z := by
  rcases h with ⟨w, rfl⟩
  exact ⟨normSq w, normSq_mul q w⟩

private theorem not_dvd_both_zero_one (p : Nat) (hp : 1 < p) (x : Int) :
    ¬ (p ∣ normSq ⟨x, 0⟩ ∧ p ∣ normSq ⟨x, 1⟩) := by
  rintro ⟨⟨k0, hk0⟩, ⟨k1, hk1⟩⟩
  have h0 : normSq ⟨x, 0⟩ = x.natAbs * x.natAbs := by
    unfold normSq; change x.natAbs * x.natAbs + 0 * 0 = _; omega
  have h1 : normSq ⟨x, 1⟩ = x.natAbs * x.natAbs + 1 := by
    unfold normSq; change x.natAbs * x.natAbs + 1 * 1 = _; omega
  rw [h0] at hk0
  rw [h1] at hk1
  have hle : k0 + 1 ≤ k1 := by
    if h : k0 < k1 then exact h
    else
      have hk : k1 ≤ k0 := by omega
      have hm := nat_mul_le_left p hk
      omega
  have hm := nat_mul_le_left p hle
  rw [Nat.mul_add, Nat.mul_one] at hm
  omega

private theorem nat_dvd_of_int_mul {p a : Nat} {t : Int} (hp : 0 < p)
    (h : Int.ofNat a = (p : Int) * t) : p ∣ a := by
  cases t with
  | ofNat k => exact ⟨k, Int.ofNat.inj h⟩
  | negSucc k =>
    have hneg : (p : Int) * Int.negSucc k = -Int.ofNat (p * (k + 1)) := by
      have hn : Int.negSucc k = -Int.ofNat (k + 1) := rfl
      rw [hn, Int.mul_neg]; rfl
    rw [hneg] at h
    have hlt : 0 < p * (k + 1) := by
      cases p with | zero => omega | succ p' => rw [Nat.succ_mul]; omega
    have h' : (a : Int) = -((p * (k + 1) : Nat) : Int) := h
    omega

private theorem normSq_im_shift_avoid (p : Nat) (hp : 0 < p) (x r y m : Int)
    (hy : y = r + (p : Int) * m) (havoid : ¬ (p ∣ normSq ⟨x, r⟩)) :
    ¬ (p ∣ normSq ⟨x, y⟩) := by
  rintro ⟨k, hk⟩
  apply havoid
  have hy' : y * y = r * r + (p : Int) * (r * m + r * m + (p : Int) * (m * m)) := by
    rw [hy]
    simp only [Int.add_mul, Int.mul_add, Int.mul_assoc]
    have h1 : r * ((p : Int) * m) = (p : Int) * (r * m) := by ac_rfl
    have h2 : (p : Int) * (m * ((p : Int) * m)) = (p : Int) * ((p : Int) * (m * m)) := by ac_rfl
    have h3 : (p : Int) * (m * r) = (p : Int) * (r * m) := by rw [Int.mul_comm m r]
    rw [h1, h2, h3]
    omega
  have hL := normSq_coe ⟨x, y⟩
  have hR := normSq_coe ⟨x, r⟩
  change Int.ofNat (normSq ⟨x, y⟩) = x * x + y * y at hL
  change Int.ofNat (normSq ⟨x, r⟩) = x * x + r * r at hR
  have hL' : Int.ofNat (normSq ⟨x, y⟩) = (p : Int) * (k : Int) := congrArg Int.ofNat hk
  have hsub : x * x + r * r = (x * x + y * y) - (p : Int) * (r * m + r * m + (p : Int) * (m * m)) := by
    rw [hy']; omega
  have hy_eq : Int.ofNat (normSq ⟨x, r⟩) =
      (p : Int) * ((k : Int) - (r * m + r * m + (p : Int) * (m * m))) := by
    rw [hR, hsub, ← hL, hL']
    rw [Int.mul_sub]
  exact nat_dvd_of_int_mul hp hy_eq

private theorem crt_col_avoid :
    ∀ (P : List Nat), (∀ p : Nat, bIn p P = true → NatPrime p) →
      ∀ (x : Int), ∃ (y0 : Int) (M : Nat),
        0 < M ∧
        (∀ p : Nat, bIn p P = true → p ∣ M) ∧
        (∀ r : Nat, NatPrime r → r ∣ M → bIn r P = true) ∧
        (∀ p : Nat, bIn p P = true → ¬ (p ∣ normSq ⟨x, y0⟩))
  | [], _, _ => by
    refine ⟨0, 1, by decide, ?_, ?_, ?_⟩
    · intro _ hp; cases hp
    · intro r hr h1
      rcases h1 with ⟨k, hk⟩
      have := (nat_mul_eq_one hk.symm).1
      have := hr.1; omega
    · intro _ hp; cases hp
  | p :: rest, hP, x => by
    have hrest : ∀ q : Nat, bIn q rest = true → NatPrime q := by
      intro q hq
      apply hP q
      change (if q = p then true else bIn q rest) = true
      if heq : q = p then rw [if_pos heq] else rw [if_neg heq]; exact hq
    have hp : NatPrime p := by
      apply hP p
      change (if p = p then true else bIn p rest) = true
      rw [if_pos rfl]
    rcases crt_col_avoid rest hrest x with ⟨y_rest, M_rest, hM_pos, hM_dvd, hM_only, hM_avoid⟩
    cases hpin : bIn p rest
    · have hndvd : ¬ (p ∣ M_rest) := by
        intro hd
        have hmem := hM_only p hp hd
        rw [hmem] at hpin
        cases hpin
      let eg := extGcd M_rest p
      let d := eg.val.1
      let u := eg.val.2.1
      let v := eg.val.2.2
      have hd1 : d ∣ M_rest := eg.property.1
      have hd2 : d ∣ p := eg.property.2.1
      have hd_eq1 : d = 1 := by
        rcases hp.2 d hd2 with h1 | hdp
        · exact h1
        · exfalso; rw [hdp] at hd1; exact hndvd hd1
      have hbez : (M_rest : Int) * u + (p : Int) * v = 1 := by
        have hb := eg.property.2.2
        change (M_rest : Int) * u + (p : Int) * v = (d : Int) at hb
        rw [hd_eq1] at hb
        exact hb
      let b : Nat := if normSq ⟨x, 0⟩ % p == 0 then 1 else 0
      have hb_avoid : ¬ (p ∣ normSq ⟨x, (b : Int)⟩) := by
        dsimp only [b]
        split
        · next hmod0 =>
          have hzero : normSq ⟨x, 0⟩ % p = 0 := by
            cases hm : normSq ⟨x, 0⟩ % p with
            | zero => rfl
            | succ _ => rw [hm] at hmod0; cases hmod0
          have hp0 : 0 < p := by have := hp.1; omega
          have hd0 : p ∣ normSq ⟨x, 0⟩ := dvd_of_mod_zero hp0 hzero
          intro hd1'
          exact not_dvd_both_zero_one p hp.1 x ⟨hd0, hd1'⟩
        · next hmod_ne =>
          intro ⟨k, hk⟩
          have hzero : normSq ⟨x, 0⟩ % p = 0 := by
            change normSq ⟨x, 0⟩ = p * k at hk
            rw [hk]; exact mul_mod_zero p k
          apply hmod_ne
          rw [hzero]; rfl
      let D : Int := (b : Int) - y_rest
      let y : Int := y_rest + D * ((M_rest : Int) * u)
      let M : Nat := M_rest * p
      have hp0 : 0 < p := by have := hp.1; omega
      have hM_gt0 : 0 < M := Nat.mul_pos hM_pos hp0
      refine ⟨y, M, hM_gt0, ?_, ?_, ?_⟩
      · intro q hq
        change (if q = p then true else bIn q rest) = true at hq
        if heq : q = p then
          subst heq; exact ⟨M_rest, by change M_rest * q = q * M_rest; rw [Nat.mul_comm]⟩
        else
          rw [if_neg heq] at hq
          rcases hM_dvd q hq with ⟨t, ht⟩
          exact ⟨t * p, by change M_rest * p = q * (t * p); rw [ht]; ac_rfl⟩
      · intro r hr hrdvd
        change (if r = p then true else bIn r rest) = true
        rcases natPrime_dvd_mul hr hrdvd with hrm | hrp
        · have hmem := hM_only r hr hrm
          if heq : r = p then rw [if_pos heq]
          else rw [if_neg heq]; exact hmem
        · rcases hp.2 r hrp with hr1 | heq
          · have := hr.1; omega
          · rw [if_pos heq]
      · intro q hq
        change (if q = p then true else bIn q rest) = true at hq
        if heq : q = p then
          have h1 : D * ((M_rest : Int) * u) + D * ((p : Int) * v) = D := by
            have hb := congrArg (fun t => D * t) hbez
            simp only [Int.mul_add, Int.mul_one] at hb
            exact hb
          have h2 : D * ((p : Int) * v) = (p : Int) * (D * v) := by ac_rfl
          have hneg : (p : Int) * (-(D * v)) = - ((p : Int) * (D * v)) := by rw [Int.mul_neg]
          rw [h2] at h1
          have hy_p : y = (b : Int) + (p : Int) * (-(D * v)) := by
            change y_rest + D * ((M_rest : Int) * u) = (b : Int) + (p : Int) * (-(D * v))
            rw [hneg]
            have hD_def : (b : Int) = y_rest + D := by
              change (b : Int) = y_rest + ((b : Int) - y_rest)
              omega
            rw [hD_def]
            omega
          have h_avoid_p : ¬ (p ∣ normSq ⟨x, y⟩) :=
            normSq_im_shift_avoid p hp0 x (b : Int) y (-(D * v)) hy_p hb_avoid
          intro hdvd
          apply h_avoid_p
          rw [heq] at hdvd
          exact hdvd
        else
          rw [if_neg heq] at hq
          rcases hM_dvd q hq with ⟨t, ht⟩
          have hq0 : 0 < q := by have := (hrest q hq).1; omega
          have ht_int : (M_rest : Int) = (q : Int) * (t : Int) := congrArg Int.ofNat ht
          have hy_q : y = y_rest + (q : Int) * ((t : Int) * (D * u)) := by
            have hcomm : D * ((q : Int) * ((t : Int) * u)) = (q : Int) * ((t : Int) * (D * u)) := by ac_rfl
            dsimp only [y]
            rw [ht_int]
            simp only [Int.mul_assoc]
            rw [hcomm]
          exact normSq_im_shift_avoid q hq0 x y_rest y ((t : Int) * (D * u)) hy_q (hM_avoid q hq)
    · refine ⟨y_rest, M_rest, hM_pos, ?_, ?_, ?_⟩
      · intro q hq
        change (if q = p then true else bIn q rest) = true at hq
        if heq : q = p then subst heq; exact hM_dvd q hpin
        else rw [if_neg heq] at hq; exact hM_dvd q hq
      · intro r hr hrdvd
        change (if r = p then true else bIn r rest) = true
        if heq : r = p then rw [if_pos heq]
        else rw [if_neg heq]; exact hM_only r hr hrdvd
      · intro q hq
        change (if q = p then true else bIn q rest) = true at hq
        if heq : q = p then subst heq; exact hM_avoid q hpin
        else rw [if_neg heq] at hq; exact hM_avoid q hq

private def primeFactorsOfGInts : List GInt → List Nat
  | [] => []
  | q :: qs => leastPrimeFactor (normSq q) :: primeFactorsOfGInts qs

private theorem primeFactorsOfGInts_primes :
    ∀ (Q : List GInt), (∀ q : GInt, bIn q Q = true → IsGaussianPrime q) →
      ∀ p : Nat, bIn p (primeFactorsOfGInts Q) = true → NatPrime p
  | [], _, p, hp => by cases hp
  | q :: qs, hQ, p, hp => by
    have hq_prime : IsGaussianPrime q := by
      apply hQ q
      change (if q = q then true else bIn q qs) = true
      rw [if_pos rfl]
    have hq_gt1 : 1 < normSq q := by
      cases hn : normSq q with
      | zero => exact absurd ((normSq_eq_zero_iff q).mp hn) hq_prime.2.1
      | succ n =>
        cases n with
        | zero => exact absurd ((isUnit_iff_normSq_eq_one q).mpr hn) hq_prime.1
        | succ _ => omega
    have hlpf := leastPrimeFactor_spec (normSq q) hq_gt1
    change (if p = leastPrimeFactor (normSq q) then true else bIn p (primeFactorsOfGInts qs)) = true at hp
    if heq : p = leastPrimeFactor (normSq q) then subst heq; exact hlpf.1
    else
      rw [if_neg heq] at hp
      refine primeFactorsOfGInts_primes qs ?_ p hp
      intro r hr
      apply hQ r
      change (if r = q then true else bIn r qs) = true
      if heqr : r = q then rw [if_pos heqr]
      else rw [if_neg heqr]; exact hr

private theorem primeFactorsOfGInts_mem :
    ∀ (Q : List GInt) (q : GInt), bIn q Q = true →
      bIn (leastPrimeFactor (normSq q)) (primeFactorsOfGInts Q) = true
  | [], _, hq => by cases hq
  | a :: as, q, hq => by
    change (if q = a then true else bIn q as) = true at hq
    change (if leastPrimeFactor (normSq q) = leastPrimeFactor (normSq a) then true else bIn (leastPrimeFactor (normSq q)) (primeFactorsOfGInts as)) = true
    if heq : q = a then subst heq; rw [if_pos rfl]
    else
      rw [if_neg heq] at hq
      if heqp : leastPrimeFactor (normSq q) = leastPrimeFactor (normSq a) then
        rw [if_pos heqp]
      else
        rw [if_neg heqp]
        exact primeFactorsOfGInts_mem as q hq

theorem finite_primes_never_cover_column
    (Q : List GInt) (hQ : ∀ q : GInt, bIn q Q = true → IsGaussianPrime q) (x : Int) :
    ∃ (y0 : Int) (M : Nat), 0 < M ∧
      ∀ (k : Int) (q : GInt), bIn q Q = true → ¬ GIntDvd q ⟨x, y0 + (M : Int) * k⟩ := by
  let P := primeFactorsOfGInts Q
  have hP := primeFactorsOfGInts_primes Q hQ
  rcases crt_col_avoid P hP x with ⟨y0, M, hM_pos, hM_dvd, _, h_avoid⟩
  refine ⟨y0, M, hM_pos, ?_⟩
  intro k q hq hdvd
  have hq_prime := hQ q hq
  have hq_gt1 : 1 < normSq q := by
    cases hn : normSq q with
    | zero => exact absurd ((normSq_eq_zero_iff q).mp hn) hq_prime.2.1
    | succ n =>
      cases n with
      | zero => exact absurd ((isUnit_iff_normSq_eq_one q).mpr hn) hq_prime.1
      | succ _ => omega
  let p := leastPrimeFactor (normSq q)
  have hp_spec := leastPrimeFactor_spec (normSq q) hq_gt1
  have hp_mem : bIn p P = true := primeFactorsOfGInts_mem Q q hq
  rcases hM_dvd p hp_mem with ⟨t, ht⟩
  have hshift : y0 + (M : Int) * k = y0 + (p : Int) * ((t : Int) * k) := by
    have hM_int : (M : Int) = (p : Int) * (t : Int) := congrArg Int.ofNat ht
    rw [hM_int, Int.mul_assoc]
  have hp0 : 0 < p := by have := hp_spec.1.1; omega
  have hp_avoid := normSq_im_shift_avoid p hp0 x y0 (y0 + (M : Int) * k) ((t : Int) * k) hshift (h_avoid p hp_mem)
  rcases gintDvd_implies_normSq_dvd hdvd with ⟨a, ha⟩
  rcases hp_spec.2 with ⟨b, hb⟩
  have hp_eq : leastPrimeFactor (normSq q) = p := rfl
  have hprod : normSq ⟨x, y0 + (M : Int) * k⟩ = p * (b * a) := by
    rw [ha, hb, hp_eq]
    ac_rfl
  exact hp_avoid ⟨b * a, hprod⟩

theorem uncovered_column_unbounded
    (Q : List GInt) (hQ : ∀ q : GInt, bIn q Q = true → IsGaussianPrime q)
    (x : Int) (R : Nat) :
    ∃ y : Int, R < normSq ⟨x, y⟩ ∧ ∀ q : GInt, bIn q Q = true → ¬ GIntDvd q ⟨x, y⟩ := by
  rcases finite_primes_never_cover_column Q hQ x with ⟨y0, M, hM_pos, h_avoid⟩
  let k : Nat := R + y0.natAbs + 1
  let y : Int := y0 + (M : Int) * (k : Int)
  refine ⟨y, ?_, h_avoid (k : Int)⟩
  have hy_ge : ((R + 1 : Nat) : Int) ≤ y := by
    have hy0 : -((y0.natAbs : Nat) : Int) ≤ y0 := neg_natAbs_le y0
    have hMk : (k : Int) ≤ (M : Int) * (k : Int) := by
      have h1 : k ≤ M * k := by
        cases M with | zero => omega | succ m' => rw [Nat.succ_mul]; omega
      change (k : Int) ≤ ((M * k : Nat) : Int)
      omega
    dsimp only [y, k] at *
    omega
  have hy_nat : R + 1 ≤ y.natAbs := by
    cases hyc : y with
    | ofNat n =>
      rw [hyc] at hy_ge
      change ((R + 1 : Nat) : Int) ≤ (n : Int) at hy_ge
      change R + 1 ≤ n
      omega
    | negSucc n =>
      rw [hyc] at hy_ge
      have hn : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
      rw [hn] at hy_ge
      omega
  have hsq : R + 1 ≤ y.natAbs * y.natAbs := by
    have hle1 : 1 ≤ y.natAbs := by omega
    have hmul := nat_mul_le_left y.natAbs hle1
    rw [Nat.mul_one] at hmul
    omega
  have hsq_le : y.natAbs * y.natAbs ≤ normSq ⟨x, y⟩ := by
    unfold normSq
    dsimp only
    omega
  have hR_lt : R < y.natAbs * y.natAbs := by omega
  exact Nat.lt_of_lt_of_le hR_lt hsq_le

def allDistinct : List Nat → Bool
  | [] => true
  | a :: as => !(bIn a as) && allDistinct as

private theorem crt_1d_list :
    ∀ (conds : List (Int × Nat)),
      (∀ c : Int × Nat, bIn c conds = true → NatPrime c.2) →
      allDistinct (conds.map Prod.snd) = true →
      ∃ (x0 : Int) (M : Nat),
        0 < M ∧
        (∀ c : Int × Nat, bIn c conds = true → c.2 ∣ M) ∧
        (∀ r : Nat, NatPrime r → r ∣ M → bIn r (conds.map Prod.snd) = true) ∧
        (∀ c : Int × Nat, bIn c conds = true → ∃ k : Int, x0 + c.1 = (c.2 : Int) * k)
  | [], _, _ => by
    refine ⟨0, 1, by decide, ?_, ?_, ?_⟩
    · intro _ hc; cases hc
    · intro r hr h1
      rcases h1 with ⟨k, hk⟩
      have := (nat_mul_eq_one hk.symm).1
      have := hr.1; omega
    · intro _ hc; cases hc
  | c :: rest, hconds, hdist => by
    have hrest : ∀ c' : Int × Nat, bIn c' rest = true → NatPrime c'.2 := by
      intro c' hc'
      apply hconds c'
      change (if c' = c then true else bIn c' rest) = true
      if heq : c' = c then rw [if_pos heq] else rw [if_neg heq]; exact hc'
    have hc_prime : NatPrime c.2 := by
      apply hconds c
      change (if c = c then true else bIn c rest) = true
      rw [if_pos rfl]
    change (!(bIn c.2 (rest.map Prod.snd)) && allDistinct (rest.map Prod.snd)) = true at hdist
    cases hnotin : bIn c.2 (rest.map Prod.snd)
    · rw [hnotin] at hdist
      change allDistinct (rest.map Prod.snd) = true at hdist
      rcases crt_1d_list rest hrest hdist with ⟨x_rest, M_rest, hM_pos, hM_dvd, hM_only, hM_sol⟩
      have hndvd : ¬ (c.2 ∣ M_rest) := by
        intro hd
        have hmem := hM_only c.2 hc_prime hd
        rw [hmem] at hnotin
        cases hnotin
      let eg := extGcd M_rest c.2
      let d := eg.val.1
      let u := eg.val.2.1
      let v := eg.val.2.2
      have hd1 : d ∣ M_rest := eg.property.1
      have hd2 : d ∣ c.2 := eg.property.2.1
      have hd_eq1 : d = 1 := by
        rcases hc_prime.2 d hd2 with h1 | hdp
        · exact h1
        · exfalso; rw [hdp] at hd1; exact hndvd hd1
      have hbez : (M_rest : Int) * u + (c.2 : Int) * v = 1 := by
        have hb := eg.property.2.2
        change (M_rest : Int) * u + (c.2 : Int) * v = (d : Int) at hb
        rw [hd_eq1] at hb
        exact hb
      let D : Int := (-c.1) - x_rest
      let x0 : Int := x_rest + D * ((M_rest : Int) * u)
      let M : Nat := M_rest * c.2
      have hc_pos : 0 < c.2 := by have := hc_prime.1; omega
      have hM_gt0 : 0 < M := Nat.mul_pos hM_pos hc_pos
      refine ⟨x0, M, hM_gt0, ?_, ?_, ?_⟩
      · intro c' hc'
        change (if c' = c then true else bIn c' rest) = true at hc'
        if heqc : c' = c then
          subst heqc; exact ⟨M_rest, by change M_rest * c'.2 = c'.2 * M_rest; rw [Nat.mul_comm]⟩
        else
          rw [if_neg heqc] at hc'
          rcases hM_dvd c' hc' with ⟨t, ht⟩
          exact ⟨t * c.2, by change M_rest * c.2 = c'.2 * (t * c.2); rw [ht]; ac_rfl⟩
      · intro r hr hrdvd
        change (if r = c.2 then true else bIn r (rest.map Prod.snd)) = true
        rcases natPrime_dvd_mul hr hrdvd with hrm | hrp
        · have hmem := hM_only r hr hrm
          if heq : r = c.2 then rw [if_pos heq]
          else rw [if_neg heq]; exact hmem
        · rcases hc_prime.2 r hrp with hr1 | heq
          · have := hr.1; omega
          · rw [if_pos heq]
      · intro c' hc'
        change (if c' = c then true else bIn c' rest) = true at hc'
        if heqc : c' = c then
          refine ⟨-(D * v), ?_⟩
          have h1 : D * ((M_rest : Int) * u) + D * ((c.2 : Int) * v) = D := by
            have hb := congrArg (fun t => D * t) hbez
            simp only [Int.mul_add, Int.mul_one] at hb
            exact hb
          have h2 : D * ((c.2 : Int) * v) = (c.2 : Int) * (D * v) := by ac_rfl
          have hneg : (c.2 : Int) * (-(D * v)) = - ((c.2 : Int) * (D * v)) := by rw [Int.mul_neg]
          have heq1 : c'.1 = c.1 := congrArg Prod.fst heqc
          have heq2 : (c'.2 : Int) = (c.2 : Int) := congrArg (fun n : Nat => (n : Int)) (congrArg Prod.snd heqc)
          rw [h2] at h1
          change (x_rest + D * ((M_rest : Int) * u)) + c'.1 = (c'.2 : Int) * (-(D * v))
          rw [heq1, heq2, hneg]
          have hD_def : c.1 = -x_rest - D := by
            change c.1 = -x_rest - ((-c.1) - x_rest)
            omega
          rw [hD_def]
          omega
        else
          rw [if_neg heqc] at hc'
          rcases hM_sol c' hc' with ⟨k', hk'⟩
          rcases hM_dvd c' hc' with ⟨t, ht⟩
          refine ⟨k' + t * (D * u), ?_⟩
          have ht_int : (M_rest : Int) = (c'.2 : Int) * (t : Int) := congrArg Int.ofNat ht
          have hD_t : D * ((M_rest : Int) * u) = (c'.2 : Int) * ((t : Int) * (D * u)) := by
            rw [ht_int]
            simp only [Int.mul_assoc]
            have : D * ((c'.2 : Int) * ((t : Int) * u)) = (c'.2 : Int) * ((t : Int) * (D * u)) := by ac_rfl
            exact this
          dsimp only [x0]
          rw [hD_t, Int.mul_add]
          omega
    · rw [hnotin] at hdist; cases hdist

private theorem bIn_map_re :
    ∀ (pairs : List (GInt × Nat)) (pr : GInt × Nat), bIn pr pairs = true →
      bIn (pr.1.re, pr.2) (pairs.map (fun q => (q.1.re, q.2))) = true
  | [], _, h => by cases h
  | a :: as, pr, h => by
    change (if pr = a then true else bIn pr as) = true at h
    change (if (pr.1.re, pr.2) = (a.1.re, a.2) then true else bIn (pr.1.re, pr.2) (as.map (fun q => (q.1.re, q.2)))) = true
    if heq : pr = a then subst heq; rw [if_pos rfl]
    else
      rw [if_neg heq] at h
      if heqp : (pr.1.re, pr.2) = (a.1.re, a.2) then rw [if_pos heqp]
      else rw [if_neg heqp]; exact bIn_map_re as pr h

private theorem bIn_map_im :
    ∀ (pairs : List (GInt × Nat)) (pr : GInt × Nat), bIn pr pairs = true →
      bIn (pr.1.im, pr.2) (pairs.map (fun q => (q.1.im, q.2))) = true
  | [], _, h => by cases h
  | a :: as, pr, h => by
    change (if pr = a then true else bIn pr as) = true at h
    change (if (pr.1.im, pr.2) = (a.1.im, a.2) then true else bIn (pr.1.im, pr.2) (as.map (fun q => (q.1.im, q.2)))) = true
    if heq : pr = a then subst heq; rw [if_pos rfl]
    else
      rw [if_neg heq] at h
      if heqp : (pr.1.im, pr.2) = (a.1.im, a.2) then rw [if_pos heqp]
      else rw [if_neg heqp]; exact bIn_map_im as pr h

private theorem map_snd_re :
    ∀ (pairs : List (GInt × Nat)),
      (pairs.map (fun q => (q.1.re, q.2))).map Prod.snd = pairs.map Prod.snd
  | [] => rfl
  | _ :: as => by
    change _ :: (as.map (fun q => (q.1.re, q.2))).map Prod.snd = _ :: as.map Prod.snd
    rw [map_snd_re as]

private theorem map_snd_im :
    ∀ (pairs : List (GInt × Nat)),
      (pairs.map (fun q => (q.1.im, q.2))).map Prod.snd = pairs.map Prod.snd
  | [] => rfl
  | _ :: as => by
    change _ :: (as.map (fun q => (q.1.im, q.2))).map Prod.snd = _ :: as.map Prod.snd
    rw [map_snd_im as]

private theorem reConds_primes :
    ∀ (pairs : List (GInt × Nat)),
      (∀ pr : GInt × Nat, bIn pr pairs = true → NatPrime pr.2) →
      ∀ c : Int × Nat, bIn c (pairs.map (fun q => (q.1.re, q.2))) = true → NatPrime c.2
  | [], _, _, hc => by cases hc
  | a :: as, hp, c, hc => by
    change (if c = (a.1.re, a.2) then true else bIn c (as.map (fun q => (q.1.re, q.2)))) = true at hc
    if heq : c = (a.1.re, a.2) then
      rw [heq]
      apply hp a
      change (if a = a then true else bIn a as) = true
      rw [if_pos rfl]
    else
      rw [if_neg heq] at hc
      refine reConds_primes as ?_ c hc
      intro r hr
      apply hp r
      change (if r = a then true else bIn r as) = true
      if heqr : r = a then rw [if_pos heqr]
      else rw [if_neg heqr]; exact hr

private theorem imConds_primes :
    ∀ (pairs : List (GInt × Nat)),
      (∀ pr : GInt × Nat, bIn pr pairs = true → NatPrime pr.2) →
      ∀ c : Int × Nat, bIn c (pairs.map (fun q => (q.1.im, q.2))) = true → NatPrime c.2
  | [], _, _, hc => by cases hc
  | a :: as, hp, c, hc => by
    change (if c = (a.1.im, a.2) then true else bIn c (as.map (fun q => (q.1.im, q.2)))) = true at hc
    if heq : c = (a.1.im, a.2) then
      rw [heq]
      apply hp a
      change (if a = a then true else bIn a as) = true
      rw [if_pos rfl]
    else
      rw [if_neg heq] at hc
      refine imConds_primes as ?_ c hc
      intro r hr
      apply hp r
      change (if r = a then true else bIn r as) = true
      if heqr : r = a then rw [if_pos heqr]
      else rw [if_neg heqr]; exact hr

private def maxReList : List (GInt × Nat) → Nat
  | [] => 0
  | a :: as => natMax a.1.re.natAbs (maxReList as)

private theorem le_maxReList :
    ∀ (pairs : List (GInt × Nat)) (pr : GInt × Nat),
      bIn pr pairs = true → pr.1.re.natAbs ≤ maxReList pairs
  | [], _, h => by cases h
  | a :: as, pr, h => by
    change (if pr = a then true else bIn pr as) = true at h
    unfold maxReList natMax
    if heq : pr = a then subst heq; split <;> omega
    else
      rw [if_neg heq] at h
      have ih := le_maxReList as pr h
      split <;> omega

private def maxPrimeList : List (GInt × Nat) → Nat
  | [] => 0
  | a :: as => natMax a.2 (maxPrimeList as)

private theorem le_maxPrimeList :
    ∀ (pairs : List (GInt × Nat)) (pr : GInt × Nat),
      bIn pr pairs = true → pr.2 ≤ maxPrimeList pairs
  | [], _, h => by cases h
  | a :: as, pr, h => by
    change (if pr = a then true else bIn pr as) = true at h
    unfold maxPrimeList natMax
    if heq : pr = a then subst heq; split <;> omega
    else
      rw [if_neg heq] at h
      have ih := le_maxPrimeList as pr h
      split <;> omega

/-- Local CRT Moat Pattern: any finite set of lattice offsets paired with distinct
    primes can be shifted simultaneously into composite Gaussian integers. -/
theorem crt_kills_finite_pattern
    (pairs : List (GInt × Nat))
    (hPrimes : ∀ pr : GInt × Nat, bIn pr pairs = true → NatPrime pr.2)
    (hDist : allDistinct (pairs.map Prod.snd) = true) :
    ∃ z0 : GInt, ∀ pr : GInt × Nat, bIn pr pairs = true → ¬ IsGaussianPrime (z0 + pr.1) := by
  let reConds := pairs.map (fun q => (q.1.re, q.2))
  let imConds := pairs.map (fun q => (q.1.im, q.2))
  have hReDist : allDistinct (reConds.map Prod.snd) = true := by
    dsimp only [reConds]; rw [map_snd_re]; exact hDist
  have hImDist : allDistinct (imConds.map Prod.snd) = true := by
    dsimp only [imConds]; rw [map_snd_im]; exact hDist
  rcases crt_1d_list reConds (reConds_primes pairs hPrimes) hReDist with ⟨x0, Mx, hMx_pos, hMx_dvd, _, hx_sol⟩
  rcases crt_1d_list imConds (imConds_primes pairs hPrimes) hImDist with ⟨y0, My, _, _, _, hy_sol⟩
  let S : Nat := maxReList pairs + x0.natAbs + maxPrimeList pairs + 1
  let z0 : GInt := ⟨x0 + ((S * Mx : Nat) : Int), y0⟩
  refine ⟨z0, ?_⟩
  intro pr hpr
  have hp : NatPrime pr.2 := hPrimes pr hpr
  have hre_mem := bIn_map_re pairs pr hpr
  have him_mem := bIn_map_im pairs pr hpr
  rcases hx_sol (pr.1.re, pr.2) hre_mem with ⟨kx, hkx⟩
  rcases hy_sol (pr.1.im, pr.2) him_mem with ⟨ky, hky⟩
  rcases hMx_dvd (pr.1.re, pr.2) hre_mem with ⟨t, ht⟩
  let pG : GInt := ⟨(pr.2 : Int), 0⟩
  let w : GInt := ⟨kx + (S : Int) * (t : Int), ky⟩
  have hmul : z0 + pr.1 = pG * w := by
    apply ext
    · change (x0 + ((S * Mx : Nat) : Int)) + pr.1.re =
             (pr.2 : Int) * (kx + (S : Int) * (t : Int)) - 0 * ky
      have hMx_int : ((S * Mx : Nat) : Int) = (S : Int) * ((pr.2 : Int) * (t : Int)) := by
        have h1 : S * Mx = S * (pr.2 * t) := by rw [ht]
        have h2 := congrArg (fun n : Nat => (n : Int)) h1
        exact h2
      rw [hMx_int, Int.zero_mul, Int.sub_zero, Int.mul_add]
      have hassoc : (S : Int) * ((pr.2 : Int) * (t : Int)) = (pr.2 : Int) * ((S : Int) * (t : Int)) := by ac_rfl
      rw [hassoc]
      have hx' : x0 + pr.1.re = (pr.2 : Int) * kx := hkx
      omega
    · change y0 + pr.1.im = (pr.2 : Int) * ky + 0 * (kx + (S : Int) * (t : Int))
      rw [Int.zero_mul, Int.add_zero]
      exact hky
  have hp_norm : normSq pG = pr.2 * pr.2 := by
    unfold normSq; change pr.2 * pr.2 + 0 * 0 = pr.2 * pr.2; omega
  have hp_gt1 : 1 < normSq pG := by rw [hp_norm]; exact nat_sq_gt_one hp.1
  have hz_re_ge : ((pr.2 + 1 : Nat) : Int) ≤ (z0 + pr.1).re := by
    have hx0_ge : -((x0.natAbs : Nat) : Int) ≤ x0 := neg_natAbs_le x0
    have hpre_ge : -((pr.1.re.natAbs : Nat) : Int) ≤ pr.1.re := neg_natAbs_le pr.1.re
    have hSMx : S ≤ S * Mx := by
      cases Mx with | zero => omega | succ m' => rw [Nat.mul_succ]; omega
    have hle1 : pr.1.re.natAbs ≤ maxReList pairs := le_maxReList pairs pr hpr
    have hle2 : pr.2 ≤ maxPrimeList pairs := le_maxPrimeList pairs pr hpr
    change ((pr.2 + 1 : Nat) : Int) ≤ (x0 + ((S * Mx : Nat) : Int)) + pr.1.re
    have hSMx_int : (S : Int) ≤ ((S * Mx : Nat) : Int) := by omega
    dsimp only [S] at *
    omega
  have hz_re_nat : pr.2 + 1 ≤ (z0 + pr.1).re.natAbs := by
    cases hzc : (z0 + pr.1).re with
    | ofNat n =>
      rw [hzc] at hz_re_ge
      change ((pr.2 + 1 : Nat) : Int) ≤ (n : Int) at hz_re_ge
      change pr.2 + 1 ≤ n
      omega
    | negSucc n =>
      rw [hzc] at hz_re_ge
      have hn : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
      rw [hn] at hz_re_ge
      omega
  have hnorm_gt : pr.2 * pr.2 < normSq (z0 + pr.1) := by
    have hsq_le : (pr.2 + 1) * (pr.2 + 1) ≤ (z0 + pr.1).re.natAbs * (z0 + pr.1).re.natAbs := by
      have hm1 := nat_mul_le_left (pr.2 + 1) hz_re_nat
      have hm2 := nat_mul_le_left (z0 + pr.1).re.natAbs hz_re_nat
      rw [Nat.mul_comm (z0 + pr.1).re.natAbs (pr.2 + 1)] at hm2
      exact Nat.le_trans hm1 hm2
    have hsucc : (pr.2 + 1) * (pr.2 + 1) = pr.2 * pr.2 + pr.2 + pr.2 + 1 := by
      rw [Nat.mul_succ, Nat.succ_mul]; omega
    unfold normSq
    omega
  have hw_gt1 : 1 < normSq w := by
    have hnm : normSq (z0 + pr.1) = normSq pG * normSq w := by rw [hmul, normSq_mul]
    rw [hp_norm] at hnm
    cases hw : normSq w with
    | zero => rw [hw, Nat.mul_zero] at hnm; omega
    | succ w' =>
      cases w' with
      | zero => rw [hw, Nat.mul_one] at hnm; omega
      | succ _ => omega
  exact not_isGaussianPrime_of_factor hmul hp_gt1 hw_gt1

end ImscribingMoat

-- Axiom verification checks (Parts VII & VIII)
#print axioms ImscribingMoat.edge_bridge_implies_resolution
#print axioms ImscribingMoat.edge_resolution_iff_bridge
#print axioms ImscribingMoat.next_inert_prime_gt
#print axioms ImscribingMoat.hodge_step_2_has_bridge
#print axioms ImscribingMoat.hodge_step_2_resolves
#print axioms ImscribingMoat.finite_primes_never_cover_column
#print axioms ImscribingMoat.uncovered_column_unbounded
#print axioms ImscribingMoat.crt_kills_finite_pattern
#print axioms ImscribingMoat.rZFC_amputation_iff_euclidean
#print axioms ImscribingMoat.hodge_edge_bounded_implies_moat_resolution
#print axioms ImscribingMoat.inertHodgeStep_prime_unbounded
#print axioms ImscribingMoat.inertHodgeStep_fails_bounded_bridge_hyp
#print axioms ImscribingMoat.real_axis_composite_gap
#print axioms ImscribingMoat.no_real_axis_bounded_escape
#print axioms ImscribingMoat.hodgePath_connected
#print axioms ImscribingMoat.nextInert_step_2_resolves
#print axioms ImscribingMoat.non_euclidean_hodge_bounded_walk_resolves
