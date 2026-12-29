import Imscribing.Primitives.Core
import Imscribing.Primitives.Imscription

/-!
  A kernel-checked audit of the five lattice constructs. This module reuses the
  canonical Imscription, codec, tier, and SIXTEEN_3 carriers already defined in
  the Imscribing framework.
-/

namespace Imscribing.FiveLatticeFrameworkAudit

open Imscribing.Primitives

def drank : Dimensionality → Nat
  | .dead => 0 | .ash => 1 | .array => 2 | .if' => 3
def trank : Topology → Nat
  | .judge => 0 | .eat => 1 | .mime => 2 | .oil => 3 | .are => 4
def rrank : Relational → Nat
  | .ado => 0 | .tot => 1 | .ear => 2 | .ian => 3
def prank : Polarity → Nat
  | .church => 0 | .yew => 1 | .out => 2 | .nun => 3 | .or' => 4
def frank : Fidelity → Nat
  | .age => 0 | .they => 1 | .peep => 2
def krank : KineticChar → Nat
  | .yea => 0 | .loll => 1 | .egg => 2 | .on => 3 | .air => 4
def grank : Granularity → Nat
  | .bib => 0 | .thigh => 1 | .ice => 2
def mrank : Grammar → Nat
  | .vow => 0 | .gag => 1 | .measure => 2 | .ooze => 3
def crank : Criticality → Nat
  | .woe => 0 | .monad => 1 | .roar => 2 | .err => 3 | .haha => 4
def hrank : Chirality → Nat
  | .fee => 0 | .kick => 1 | .sure => 2 | .wool => 3
def srank : Stoichiometry → Nat
  | .hung => 0 | .so => 1 | .up => 2
def wrank : Protection → Nat
  | .awe => 0 | .oak => 1 | .ah => 2 | .zoo => 3

def encode (i : Imscription) : Nat :=
  let f3 := frank i.fid * 9 + grank i.gran * 3 + srank i.stoi
  let f4 := drank i.dim * 256 + rrank i.rel * 64 + mrank i.gram * 16 +
    hrank i.chir * 4 + wrank i.prot
  let f5 := trank i.top * 125 + prank i.pol * 25 + crank i.crit * 5 + krank i.kin
  f3 + 27 * f4 + 27648 * f5

def imscriptiveTopology (i : Imscription) : Bool :=
  !(i.top == .are) || (i.dim == .if')

def windingNeedsChirality (i : Imscription) : Bool :=
  (!(wrank i.prot ≥ 1) || (hrank i.chir ≥ 1)) &&
  (!(wrank i.prot ≥ 2) || (hrank i.chir ≥ 2))

def imscriptiveClosure (i : Imscription) : Bool :=
  !(i.dim == .if' && i.top == .are && wrank i.prot ≥ 2) ||
    (i.pol == .or')

def tier (i : Imscription) : OuroboricityTier := imscriptionTier i

def lcaaCatalog : Imscription :=
  ⟨.if', .are, .ado, .church, .peep, .egg, .thigh, .vow,
    .monad, .sure, .so, .awe⟩

def lcaaRepaired : Imscription :=
  ⟨.if', .are, .ado, .or', .peep, .egg, .thigh, .vow,
    .monad, .sure, .so, .ah⟩

def tclbgAligned : Imscription :=
  ⟨.if', .are, .ear, .or', .peep, .egg, .ice, .ooze,
    .monad, .sure, .so, .zoo⟩

def troq : Imscription :=
  ⟨.if', .are, .ear, .or', .peep, .egg, .ice, .vow,
    .monad, .sure, .so, .ah⟩

def clinkL8 : Imscription :=
  ⟨.if', .are, .ian, .or', .peep, .egg, .ice, .ooze,
    .monad, .wool, .up, .zoo⟩

def clinkL9 : Imscription :=
  ⟨.dead, .mime, .tot, .out, .peep, .on, .thigh, .vow,
    .monad, .wool, .up, .ah⟩

def afmcLattice : Imscription :=
  ⟨.array, .oil, .ian, .church, .peep, .air, .ice, .measure,
    .monad, .sure, .up, .oak⟩

def afmcOriginalSketch : Imscription :=
  ⟨.array, .are, .ado, .church, .peep, .air, .ice, .measure,
    .monad, .sure, .up, .oak⟩

def drda : Imscription :=
  ⟨.array, .oil, .ian, .or', .they, .egg, .ice, .measure,
    .monad, .sure, .up, .ah⟩

theorem lcaaCatalog_address : encode lcaaCatalog = 14038510 := rfl
theorem lcaaCatalog_tier : tier lcaaCatalog = .O₁ := rfl
theorem lcaaCatalog_valid :
    imscriptiveTopology lcaaCatalog = true ∧
    windingNeedsChirality lcaaCatalog = true ∧
    imscriptiveClosure lcaaCatalog = true := by
  decide

theorem lcaaRepaired_address : encode lcaaRepaired = 16803364 := rfl
theorem lcaaRepaired_tier : tier lcaaRepaired = .O_inf := rfl
theorem lcaaRepaired_valid :
    imscriptiveTopology lcaaRepaired = true ∧
    windingNeedsChirality lcaaRepaired = true ∧
    imscriptiveClosure lcaaRepaired = true := by
  decide

def hamming (a b : Imscription) : Nat :=
  (if a.dim == b.dim then 0 else 1) + (if a.top == b.top then 0 else 1) +
  (if a.rel == b.rel then 0 else 1) + (if a.pol == b.pol then 0 else 1) +
  (if a.fid == b.fid then 0 else 1) + (if a.kin == b.kin then 0 else 1) +
  (if a.gran == b.gran then 0 else 1) + (if a.gram == b.gram then 0 else 1) +
  (if a.crit == b.crit then 0 else 1) + (if a.chir == b.chir then 0 else 1) +
  (if a.stoi == b.stoi then 0 else 1) + (if a.prot == b.prot then 0 else 1)

theorem lcaa_repair_distance : hamming lcaaCatalog lcaaRepaired = 2 := rfl

theorem tclbgAligned_address : encode tclbgAligned = 16808146 := rfl
theorem tclbgAligned_tier : tier tclbgAligned = .O_inf := rfl
theorem tclbgAligned_valid :
    imscriptiveTopology tclbgAligned = true ∧
    windingNeedsChirality tclbgAligned = true ∧
    imscriptiveClosure tclbgAligned = true := by
  decide

theorem troq_address : encode troq = 16806823 := rfl
theorem troq_tier : tier troq = .O_inf := rfl

theorem clinkL8_address : encode clinkL8 = 16809983 := rfl
theorem clinkL8_tier : tier clinkL8 = .O_inf := rfl
theorem clinkL9_address : encode clinkL9 = 8517713 := rfl
theorem clinkL9_tier : tier clinkL9 = .O_inf_dag := rfl

theorem afmcLattice_address : encode afmcLattice = 10636973 := rfl
theorem afmcLattice_constraints :
    imscriptiveTopology afmcLattice = true ∧
    windingNeedsChirality afmcLattice = true ∧
    imscriptiveClosure afmcLattice = true := by
  decide
theorem afmcLattice_tier : tier afmcLattice = .O₂dag := rfl
theorem afmcOriginalSketch_topology_false :
    imscriptiveTopology afmcOriginalSketch = false := rfl

theorem drda_address : encode drda = 13346495 := rfl
theorem drda_tier : tier drda = .O_inf := rfl
theorem drda_constraints :
    imscriptiveTopology drda = true ∧
    windingNeedsChirality drda = true ∧
    imscriptiveClosure drda = true := by
  decide

/-! ## LCAA defect charge: the nontrivial local coefficient action -/

def xorB : Bool → Bool → Bool
  | false, b => b
  | true, b => !b

/-- An explicit charge law and its `Z₂` sign action. The semidirect-product
    proof below is parameterized by these operations and laws. -/
structure AdditiveInvolutionAction (C : Type) where
  add : C → C → C
  act : Bool → C → C
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  act_add : ∀ s a b, act s (add a b) = add (act s a) (act s b)
  act_comp : ∀ s t a, act s (act t a) = act (xorB s t) a

structure RP2Charge (C : Type) where
  sheet : Bool
  charge : C

theorem RP2Charge.ext {C : Type} {a b : RP2Charge C}
    (hs : a.sheet = b.sheet) (hq : a.charge = b.charge) : a = b := by
  cases a
  cases b
  cases hs
  cases hq
  rfl

def fuseRP2 {C : Type} (G : AdditiveInvolutionAction C)
    (a b : RP2Charge C) : RP2Charge C :=
  ⟨xorB a.sheet b.sheet, G.add a.charge (G.act a.sheet b.charge)⟩

theorem fuseRP2_assoc {C : Type} (G : AdditiveInvolutionAction C)
    (a b c : RP2Charge C) :
    fuseRP2 G (fuseRP2 G a b) c = fuseRP2 G a (fuseRP2 G b c) := by
  rcases a with ⟨sa, qa⟩
  rcases b with ⟨sb, qb⟩
  rcases c with ⟨sc, qc⟩
  apply RP2Charge.ext
  · cases sa <;> cases sb <;> cases sc <;> rfl
  · change G.add (G.add qa (G.act sa qb))
      (G.act (xorB sa sb) qc) =
      G.add qa (G.act sa (G.add qb (G.act sb qc)))
    rw [G.act_add, G.act_comp]
    exact G.add_assoc qa (G.act sa qb) (G.act (xorB sa sb) qc)

/-! ## TROQ: quantale laws and the right-module endomorphism representation -/

structure UnitalQuantale (Q : Type) where
  le : Q → Q → Prop
  join : Q → Q → Q
  mul : Q → Q → Q
  one : Q
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  join_ub_left : ∀ a b, le a (join a b)
  join_ub_right : ∀ a b, le b (join a b)
  join_lub : ∀ a b c, le a c → le b c → le (join a b) c
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  join_distrib_left : ∀ a b c, mul a (join b c) = join (mul a b) (mul a c)
  join_distrib_right : ∀ a b c, mul (join a b) c = join (mul a c) (mul b c)

structure TripleRamifiedQuantale (Q : Type) extends UnitalQuantale Q where
  sectorA : Q → Prop
  sectorB : Q → Prop
  sectorC : Q → Prop
  sectorA_join : ∀ {x y}, sectorA x → sectorA y → sectorA (join x y)
  sectorA_mul : ∀ {x y}, sectorA x → sectorA y → sectorA (mul x y)
  sectorB_join : ∀ {x y}, sectorB x → sectorB y → sectorB (join x y)
  sectorB_mul : ∀ {x y}, sectorB x → sectorB y → sectorB (mul x y)
  sectorC_join : ∀ {x y}, sectorC x → sectorC y → sectorC (join x y)
  sectorC_mul : ∀ {x y}, sectorC x → sectorC y → sectorC (mul x y)
  alpha : {x : Q // sectorA x} → {y : Q // sectorB y}
  beta : {y : Q // sectorB y} → {z : Q // sectorC z}
  gamma : {z : Q // sectorC z} → {x : Q // sectorA x}
  alpha_mul : ∀ x₁ x₂,
    (alpha ⟨mul x₁.1 x₂.1, sectorA_mul x₁.2 x₂.2⟩).1 = mul (alpha x₁).1 (alpha x₂).1
  beta_mul : ∀ y₁ y₂,
    (beta ⟨mul y₁.1 y₂.1, sectorB_mul y₁.2 y₂.2⟩).1 = mul (beta y₁).1 (beta y₂).1
  gamma_mul : ∀ z₁ z₂,
    (gamma ⟨mul z₁.1 z₂.1, sectorC_mul z₁.2 z₂.2⟩).1 = mul (gamma z₁).1 (gamma z₂).1
  cycleA : ∀ x, gamma (beta (alpha x)) = x
  cycleB : ∀ y, alpha (gamma (beta y)) = y
  cycleC : ∀ z, beta (alpha (gamma z)) = z

structure RightModuleEnd (Q : Type) (U : UnitalQuantale Q) where
  fn : Q → Q
  pres_join : ∀ x y, fn (U.join x y) = U.join (fn x) (fn y)
  pres_right_action : ∀ x y, fn (U.mul x y) = U.mul (fn x) y

def leftMulEnd {Q : Type} (U : UnitalQuantale Q) (a : Q) : RightModuleEnd Q U :=
  ⟨fun x => U.mul a x,
   fun x y => U.join_distrib_left a x y,
   fun x y => (U.mul_assoc a x y).symm⟩

def evalOne {Q : Type} {U : UnitalQuantale Q} (f : RightModuleEnd Q U) : Q :=
  f.fn U.one

theorem leftMulEnd_evalOne {Q : Type} (U : UnitalQuantale Q) (a : Q) :
    evalOne (leftMulEnd U a) = a := U.mul_one a

theorem evalOne_leftMulEnd {Q : Type} (U : UnitalQuantale Q)
    (f : RightModuleEnd Q U) (x : Q) :
    (leftMulEnd U (evalOne f)).fn x = f.fn x := by
  change U.mul (f.fn U.one) x = f.fn x
  rw [← f.pres_right_action, U.one_mul]

/-! ## SIXTEEN_3 dynamics: strict information growth and totality -/

structure State where
  hasN : Bool
  hasT : Bool
  hasF : Bool
  hasB : Bool
  deriving DecidableEq, Repr

def joinI (a b : State) : State :=
  ⟨a.hasN || b.hasN, a.hasT || b.hasT, a.hasF || b.hasF, a.hasB || b.hasB⟩
def empty : State := ⟨false, false, false, false⟩
def total : State := ⟨true, true, true, true⟩
def onlyTrue : State := ⟨false, true, false, false⟩
def onlyFalse : State := ⟨false, false, true, false⟩

def inc (a b : State) : State :=
  ⟨b.hasN, a.hasT, b.hasF, true⟩

theorem inc_noncommutative : inc onlyTrue onlyFalse ≠ inc onlyFalse onlyTrue := by
  decide

theorem inc_total_fixed : inc total total = total := rfl

def wind (s : State) : State :=
  if s.hasN = false then joinI s ⟨true, false, false, false⟩
  else if s.hasT = false then joinI s onlyTrue
  else if s.hasF = false then joinI s onlyFalse
  else if s.hasB = false then joinI s ⟨false, false, false, true⟩
  else s

theorem wind_four_reaches_total (s : State) : wind (wind (wind (wind s))) = total := by
  rcases s with ⟨t, f, st, sf⟩
  cases t <;> cases f <;> cases st <;> cases sf <;> decide

def delta (s : State) : State × State × State :=
  (⟨s.hasN, false, false, false⟩,
   ⟨false, s.hasT, false, s.hasB⟩,
   ⟨false, false, s.hasF, s.hasB⟩)

def mu (parts : State × State × State) : State :=
  ⟨parts.1.hasN, parts.2.1.hasT, parts.2.2.hasF,
    parts.2.1.hasB && parts.2.2.hasB⟩

theorem mu_delta_identity (s : State) : mu (delta s) = s := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

def leI (a b : State) : Bool :=
  (!a.hasN || b.hasN) && (!a.hasT || b.hasT) &&
    (!a.hasF || b.hasF) && (!a.hasB || b.hasB)

theorem wind_information_monotone (s : State) : leI s (wind s) = true := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> decide

theorem wind_strict_before_total (s : State) (h : s ≠ total) : wind s ≠ s := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;>
    first | (exfalso; exact h rfl) | decide

/-! ## TCLBG and AFMC categorical signatures -/

structure DaggerGroupoid (Obj : Type) (Hom : Obj → Obj → Type) where
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  dag : {X Y : Obj} → Hom X Y → Hom Y X
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  dag_involutive : ∀ {X Y} (f : Hom X Y), dag (dag f) = f
  dag_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    dag (comp g f) = comp (dag f) (dag g)
  inv_left : ∀ {X Y} (f : Hom X Y), comp (dag f) f = id X
  inv_right : ∀ {X Y} (f : Hom X Y), comp f (dag f) = id Y

inductive BraidWord (Obj : Type) : Obj → Obj → Type where
  | identity : (X : Obj) → BraidWord Obj X X
  | generator : (X : Obj) → Nat → Bool → BraidWord Obj X X
  | compose : {X Y Z : Obj} → BraidWord Obj Y Z → BraidWord Obj X Y → BraidWord Obj X Z

inductive BraidEq {Obj : Type} : {X Y : Obj} → BraidWord Obj X Y → BraidWord Obj X Y → Prop where
  | refl : ∀ {X Y} (f : BraidWord Obj X Y), BraidEq f f
  | symm : ∀ {X Y} {f g : BraidWord Obj X Y}, BraidEq f g → BraidEq g f
  | trans : ∀ {X Y} {f g h : BraidWord Obj X Y},
      BraidEq f g → BraidEq g h → BraidEq f h
  | compose_congr : ∀ {X Y Z} {g₁ g₂ : BraidWord Obj Y Z} {f₁ f₂ : BraidWord Obj X Y},
      BraidEq g₁ g₂ → BraidEq f₁ f₂ → BraidEq (.compose g₁ f₁) (.compose g₂ f₂)
  | id_left : ∀ {X Y} (f : BraidWord Obj X Y),
      BraidEq (.compose (.identity Y) f) f
  | id_right : ∀ {X Y} (f : BraidWord Obj X Y),
      BraidEq (.compose f (.identity X)) f
  | assoc : ∀ {W X Y Z} (h : BraidWord Obj Y Z)
      (g : BraidWord Obj X Y) (f : BraidWord Obj W X),
      BraidEq (.compose (.compose h g) f) (.compose h (.compose g f))
  | inverse_left : ∀ (X : Obj) (i : Nat),
      BraidEq (.compose (.generator X i true) (.generator X i false)) (.identity X)
  | inverse_right : ∀ (X : Obj) (i : Nat),
      BraidEq (.compose (.generator X i false) (.generator X i true)) (.identity X)
  | yang_baxter : ∀ (X : Obj) (i : Nat),
      BraidEq
        (.compose (.generator X i false)
          (.compose (.generator X (i + 1) false) (.generator X i false)))
        (.compose (.generator X (i + 1) false)
          (.compose (.generator X i false) (.generator X (i + 1) false)))
  | far_commute : ∀ (X : Obj) (i j : Nat), i + 2 ≤ j →
      BraidEq (.compose (.generator X i false) (.generator X j false))
        (.compose (.generator X j false) (.generator X i false))

structure SmallCategory (Obj : Type) (Hom : Obj → Obj → Type) where
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

structure MonadOn {Obj : Type} {Hom : Obj → Obj → Type} (C : SmallCategory Obj Hom) where
  T : Obj → Obj
  map : {X Y : Obj} → Hom X Y → Hom (T X) (T Y)
  eta : (X : Obj) → Hom X (T X)
  mu : (X : Obj) → Hom (T (T X)) (T X)
  map_id : ∀ X, map (C.id X) = C.id (T X)
  map_comp : ∀ {X Y Z} (g : Hom Y Z) (f : Hom X Y),
    map (C.comp g f) = C.comp (map g) (map f)
  eta_natural : ∀ {X Y} (f : Hom X Y),
    C.comp (map f) (eta X) = C.comp (eta Y) f
  mu_natural : ∀ {X Y} (f : Hom X Y),
    C.comp (map f) (mu X) = C.comp (mu Y) (map (map f))
  eta_mu_left : ∀ X, C.comp (mu X) (eta (T X)) = C.id (T X)
  eta_mu_right : ∀ X, C.comp (mu X) (map (eta X)) = C.id (T X)
  mu_associative : ∀ X, C.comp (mu X) (mu (T X)) = C.comp (mu X) (map (mu X))

structure TAlgebra {Obj : Type} {Hom : Obj → Obj → Type}
    {C : SmallCategory Obj Hom} (M : MonadOn C) (X : Obj) where
  action : Hom (M.T X) X
  unit_law : C.comp action (M.eta X) = C.id X
  multiplication_law : C.comp action (M.mu X) = C.comp action (M.map action)

/-! ## DRDA: a concrete double-ramified Frobenius algebra -/

structure DR2 where
  x0 : Bool
  x1 : Bool
  y0 : Bool
  y1 : Bool
  deriving DecidableEq, Repr

def DR2.zero : DR2 := ⟨false, false, false, false⟩
def DR2.one : DR2 := ⟨true, false, true, false⟩

def DR2.mul (a b : DR2) : DR2 :=
  ⟨a.x0 && b.x0,
   xor (a.x0 && b.x1) (a.x1 && b.x0),
   a.y0 && b.y0,
   xor (a.y0 && b.y1) (a.y1 && b.y0)⟩

def DR2.counit (a : DR2) : Bool := xor a.x1 a.y1
def DR2.pair (a b : DR2) : Bool := DR2.counit (DR2.mul a b)

theorem DR2.mul_assoc (a b c : DR2) :
    DR2.mul (DR2.mul a b) c = DR2.mul a (DR2.mul b c) := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rcases b with ⟨b0, b1, b2, b3⟩
  rcases c with ⟨c0, c1, c2, c3⟩
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> rfl

theorem DR2.one_mul (a : DR2) : DR2.mul DR2.one a = a := by
  rcases a with ⟨a0, a1, a2, a3⟩
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> rfl

theorem DR2.mul_one (a : DR2) : DR2.mul a DR2.one = a := by
  rcases a with ⟨a0, a1, a2, a3⟩
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> rfl

theorem DR2.pair_associative (a b c : DR2) :
    DR2.pair (DR2.mul a b) c = DR2.pair a (DR2.mul b c) := by
  simp only [DR2.pair, DR2.mul_assoc]

theorem DR2.pair_nondegenerate (a : DR2) :
    DR2.pair a ⟨false, true, false, false⟩ = false →
    DR2.pair a ⟨true, false, false, false⟩ = false →
    DR2.pair a ⟨false, false, false, true⟩ = false →
    DR2.pair a ⟨false, false, true, false⟩ = false →
    a = DR2.zero := by
  rcases a with ⟨a0, a1, a2, a3⟩
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> decide

structure FrobeniusAlgebra (R K : Type) where
  mul : R → R → R
  one : R
  counit : R → K
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  pairing_associative : ∀ a b c,
    counit (mul (mul a b) c) = counit (mul a (mul b c))

def dr2Frobenius : FrobeniusAlgebra DR2 Bool where
  mul := DR2.mul
  one := DR2.one
  counit := DR2.counit
  mul_assoc := DR2.mul_assoc
  one_mul := DR2.one_mul
  mul_one := DR2.mul_one
  pairing_associative := fun a b c => congrArg DR2.counit (DR2.mul_assoc a b c)

#print axioms lcaaCatalog_address
#print axioms lcaaRepaired_address
#print axioms tclbgAligned_address
#print axioms troq_address
#print axioms clinkL8_address
#print axioms clinkL9_address
#print axioms fuseRP2_assoc
#print axioms leftMulEnd_evalOne
#print axioms evalOne_leftMulEnd
#print axioms inc_noncommutative
#print axioms wind_four_reaches_total
#print axioms wind_strict_before_total
#print axioms mu_delta_identity
#print axioms DR2.mul_assoc
#print axioms DR2.pair_nondegenerate

end Imscribing.FiveLatticeFrameworkAudit
