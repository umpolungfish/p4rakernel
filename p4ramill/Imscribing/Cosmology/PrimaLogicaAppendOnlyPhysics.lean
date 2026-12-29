import Init

/-!
# Prima Logica & Grammar Physics Derivation (`Init`-Only)

Standalone formalization importing only `Init`.
The `#print axioms` results at the end are the kernel-reported dependencies for
each named theorem.
-/

namespace PrimaLogicaAppendOnlyPhysics

/-! ## §1. Carrier, Three Orders, Re-entry, Split/Fuse, and Information Walk -/

structure Sixteen3 where
  hasN : Bool
  hasT : Bool
  hasF : Bool
  hasB : Bool
  deriving Inhabited, BEq, DecidableEq, Repr

def state (n t f b : Bool) : Sixteen3 := ⟨n, t, f, b⟩

def void  : Sixteen3 := state false false false false
def onlyN : Sixteen3 := state true  false false false
def onlyT : Sixteen3 := state false true  false false
def onlyF : Sixteen3 := state false false true  false
def onlyB : Sixteen3 := state false false false true
def total : Sixteen3 := state true  true  true  true

def joinI (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN || y.hasN, x.hasT || y.hasT,
   x.hasF || y.hasF, x.hasB || y.hasB⟩

def leI (x y : Sixteen3) : Bool :=
  (!x.hasN || y.hasN) && (!x.hasT || y.hasT) &&
    (!x.hasF || y.hasF) && (!x.hasB || y.hasB)

def leTruth (x y : Sixteen3) : Bool :=
  (!x.hasB || y.hasB) && (!x.hasT || y.hasT) &&
    (!y.hasF || x.hasF) && (!y.hasN || x.hasN)

def leConstructivity (x y : Sixteen3) : Bool :=
  (!x.hasB || y.hasB) && (!x.hasF || y.hasF) &&
    (!y.hasT || x.hasT) && (!y.hasN || x.hasN)

theorem leI_refl (x : Sixteen3) : leI x x = true := by
  rcases x with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem leI_trans {x y z : Sixteen3} (hxy : leI x y = true)
    (hyz : leI y z = true) : leI x z = true := by
  rcases x with ⟨xn, xt, xf, xb⟩
  rcases y with ⟨yn, yt, yf, yb⟩
  rcases z with ⟨zn, zt, zf, zb⟩
  cases xn <;> cases xt <;> cases xf <;> cases xb <;>
    cases yn <;> cases yt <;> cases yf <;> cases yb <;>
    cases zn <;> cases zt <;> cases zf <;> cases zb <;>
    cases hxy <;> cases hyz <;> rfl

def inc (a b : Sixteen3) : Sixteen3 :=
  ⟨b.hasN, a.hasT, b.hasF, true⟩

def delta (x : Sixteen3) : Sixteen3 × Sixteen3 × Sixteen3 :=
  (state x.hasN false false false,
   state false x.hasT false x.hasB,
   state false false x.hasF x.hasB)

def mu (parts : Sixteen3 × Sixteen3 × Sixteen3) : Sixteen3 :=
  state parts.1.hasN parts.2.1.hasT parts.2.2.hasF
    (parts.2.1.hasB && parts.2.2.hasB)

theorem mu_delta (x : Sixteen3) : mu (delta x) = x := by
  rcases x with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem inc_noncommutative : inc onlyT onlyF ≠ inc onlyF onlyT := by
  decide

theorem inc_total_fixed : inc total total = total := rfl

def wind (x : Sixteen3) : Sixteen3 :=
  if x.hasN = false then joinI x onlyN
  else if x.hasT = false then joinI x onlyT
  else if x.hasF = false then joinI x onlyF
  else if x.hasB = false then joinI x onlyB
  else x

theorem wind_information_monotone (x : Sixteen3) : leI x (wind x) = true := by
  rcases x with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> decide

theorem wind_four_to_total (x : Sixteen3) :
    wind (wind (wind (wind x))) = total := by
  rcases x with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

inductive Clone : (Sixteen3 → Sixteen3) → Prop where
  | identity : Clone (fun x => x)
  | constant (c : Sixteen3) : Clone (fun _ => c)
  | join {f g} : Clone f → Clone g → Clone (fun x => joinI (f x) (g x))

theorem clone_TF_determined {f : Sixteen3 → Sixteen3} (hf : Clone f) :
    ∀ x y, x.hasT = y.hasT → x.hasF = y.hasF →
      (f x).hasT = (f y).hasT ∧ (f x).hasF = (f y).hasF := by
  induction hf with
  | identity => intro x y ht hF; exact ⟨ht, hF⟩
  | constant c => intro x y _ _; exact ⟨rfl, rfl⟩
  | join =>
      rename_i f g hf hg ihf ihg
      intro x y ht hF
      rcases ihf x y ht hF with ⟨ft, ff⟩
      rcases ihg x y ht hF with ⟨gt, gf⟩
      constructor
      · change ((f x).hasT || (g x).hasT) = ((f y).hasT || (g y).hasT)
        rw [ft, gt]
      · change ((f x).hasF || (g x).hasF) = ((f y).hasF || (g y).hasF)
        rw [ff, gf]

theorem wind_not_in_clone : ¬ Clone wind := by
  intro h
  have hdet := (clone_TF_determined h void onlyN rfl rfl).1
  change false = true at hdet
  cases hdet

/-! ## §2. Append-Only Winding State & Histories -/

inductive WindingPhase | p00 | p10 | p01 | p11 deriving DecidableEq, Repr

def nextPhase : WindingPhase → WindingPhase
  | .p00 => .p10
  | .p10 => .p01
  | .p01 => .p11
  | .p11 => .p00

def completesWinding : WindingPhase → Bool
  | .p00 => false
  | .p10 => false
  | .p01 => false
  | .p11 => true

structure WindingState where
  phase : WindingPhase
  completed : Nat
  deriving DecidableEq, Repr

def windingStep (w : WindingState) : WindingState :=
  ⟨nextPhase w.phase, w.completed + if completesWinding w.phase then 1 else 0⟩

theorem winding_count_monotone (w : WindingState) :
    w.completed ≤ (windingStep w).completed := by
  cases w with
  | mk phase completed =>
      cases phase <;>
        change completed ≤ completed + (if completesWinding _ then 1 else 0) <;>
        (first | exact Nat.le_refl completed | exact Nat.le_succ completed)

def windingRun : Nat → WindingState → WindingState
  | 0, w => w
  | n + 1, w => windingStep (windingRun n w)

structure Frame where
  phase : WindingPhase
  source : Sixteen3
  split : Sixteen3 × Sixteen3 × Sixteen3
  deriving DecidableEq, Repr

def unfoldFrame (phase : WindingPhase) (x : Sixteen3) : Frame :=
  ⟨phase, x, delta x⟩

theorem frame_reassembles (phase : WindingPhase) (x : Sixteen3) :
    mu (unfoldFrame phase x).split = x := mu_delta x

inductive Prefix {α : Type} : List α → List α → Prop where
  | nil (ys : List α) : Prefix [] ys
  | cons (x : α) {xs ys : List α} : Prefix xs ys → Prefix (x :: xs) (x :: ys)

theorem prefix_append_one {α : Type} (xs : List α) (a : α) :
    Prefix xs (xs ++ [a]) := by
  induction xs with
  | nil => exact Prefix.nil _
  | cons x xs ih =>
      change Prefix (x :: xs) (x :: (xs ++ [a]))
      exact Prefix.cons x ih

theorem prefix_refl {α : Type} : ∀ xs : List α, Prefix xs xs
  | [] => Prefix.nil []
  | x :: xs => Prefix.cons x (prefix_refl xs)

theorem prefix_trans {α : Type} {xs ys zs : List α}
    (hxy : Prefix xs ys) (hyz : Prefix ys zs) : Prefix xs zs := by
  cases hxy with
  | nil => exact Prefix.nil _
  | cons x hxy =>
      cases hyz with
      | cons _ hyz => exact Prefix.cons x (prefix_trans hxy hyz)

structure ProcessState where
  carrier : Sixteen3
  winding : WindingState
  history : List Frame
  deriving DecidableEq, Repr

def ProcessLe (p q : ProcessState) : Prop :=
  leI p.carrier q.carrier = true ∧ Prefix p.history q.history

theorem processLe_refl (p : ProcessState) : ProcessLe p p :=
  ⟨leI_refl p.carrier, prefix_refl p.history⟩

theorem processLe_trans {p q r : ProcessState}
    (hpq : ProcessLe p q) (hqr : ProcessLe q r) : ProcessLe p r :=
  ⟨leI_trans hpq.1 hqr.1, prefix_trans hpq.2 hqr.2⟩

def advance (p : ProcessState) : ProcessState :=
  ⟨wind p.carrier, windingStep p.winding,
    p.history ++ [unfoldFrame p.winding.phase p.carrier]⟩

theorem advance_preserves_information (p : ProcessState) :
    ProcessLe p (advance p) :=
  ⟨wind_information_monotone p.carrier,
   prefix_append_one p.history (unfoldFrame p.winding.phase p.carrier)⟩

theorem list_length_append_one {α : Type} (xs : List α) (a : α) :
    (xs ++ [a]).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change (xs ++ [a]).length + 1 = xs.length + 1 + 1
      rw [ih]

theorem advance_ne_self (p : ProcessState) : advance p ≠ p := by
  intro h
  have hh : (advance p).history = p.history := congrArg ProcessState.history h
  have hl : (p.history ++ [unfoldFrame p.winding.phase p.carrier]).length = p.history.length := by
    calc
      (p.history ++ [unfoldFrame p.winding.phase p.carrier]).length =
          (advance p).history.length := rfl
      _ = p.history.length := congrArg List.length hh
  have hl' : p.history.length + 1 = p.history.length := by
    calc
      p.history.length + 1 =
          (p.history ++ [unfoldFrame p.winding.phase p.carrier]).length :=
        (list_length_append_one p.history (unfoldFrame p.winding.phase p.carrier)).symm
      _ = p.history.length := hl
  have hs : Nat.succ p.history.length = p.history.length := by
    calc
      Nat.succ p.history.length = p.history.length + 1 := (Nat.add_one _).symm
      _ = p.history.length := hl'
  exact (Nat.succ_ne_self p.history.length) hs

def run : Nat → ProcessState → ProcessState
  | 0, p => p
  | n + 1, p => advance (run n p)

theorem run_winding_projection (n : Nat) (p : ProcessState) :
    (run n p).winding = windingRun n p.winding := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change windingStep (run n p).winding = windingStep (windingRun n p.winding)
      exact congrArg windingStep ih

theorem run_four_starts_new_winding (p : ProcessState)
    (hphase : p.winding.phase = .p00) :
    (run 4 p).winding = ⟨.p00, p.winding.completed + 1⟩ := by
  cases p with
  | mk carrier winding history =>
      cases winding with
      | mk phase completed =>
          change phase = .p00 at hphase
          calc
            (run 4 ⟨carrier, ⟨phase, completed⟩, history⟩).winding =
                windingRun 4 ⟨phase, completed⟩ := run_winding_projection 4 _
            _ = ⟨.p00, completed + 1⟩ := by rw [hphase]; rfl

theorem run_history_length (n : Nat) (p : ProcessState) :
    (run n p).history.length = p.history.length + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (advance (run n p)).history.length = p.history.length + (n + 1)
      calc
        (advance (run n p)).history.length = (run n p).history.length + 1 :=
          list_length_append_one _ _
        _ = (p.history.length + n) + 1 := congrArg (fun m => m + 1) ih
        _ = p.history.length + (n + 1) := rfl

theorem run_four_carrier_total (p : ProcessState) :
    (run 4 p).carrier = total := by
  change wind (wind (wind (wind p.carrier))) = total
  exact wind_four_to_total p.carrier

def start : ProcessState := ⟨void, ⟨.p00, 0⟩, []⟩

/-! ## §3. 12-Slot Grammar, Probe Coupling Theorem, & `𐑼` Escalation Program -/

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
  match Nat.decLe a.val b.val with
  | isTrue _ => a
  | isFalse _ => b

def finMax {n : Nat} (a b : Fin n) : Fin n :=
  match Nat.decLe a.val b.val with
  | isTrue _ => b
  | isFalse _ => a

def tensorProduct (a b : Imscription) : Imscription :=
  { dim         := finMax a.dim b.dim
    boundary    := finMax a.boundary b.boundary
    functor     := finMax a.functor b.functor
    parity      := finMin a.parity b.parity
    fidelity    := finMin a.fidelity b.fidelity
    kinetics    := finMax a.kinetics b.kinetics
    granularity := finMax a.granularity b.granularity
    composition := finMax a.composition b.composition
    criticality := finMax a.criticality b.criticality
    chirality   := finMax a.chirality b.chirality
    stoich      := finMax a.stoich b.stoich
    winding     := finMax a.winding b.winding }

def theGrammar : Imscription :=
  { dim         := ⟨2, by decide⟩
    boundary    := ⟨1, by decide⟩
    functor     := ⟨1, by decide⟩
    parity      := ⟨4, by decide⟩
    fidelity    := ⟨2, by decide⟩
    kinetics    := ⟨2, by decide⟩
    granularity := ⟨1, by decide⟩
    composition := ⟨2, by decide⟩
    criticality := ⟨3, by decide⟩
    chirality   := ⟨3, by decide⟩
    stoich      := ⟨0, by decide⟩
    winding     := ⟨2, by decide⟩ }

theorem grammar_self_reentry :
    tensorProduct theGrammar theGrammar = theGrammar := by
  rfl

private theorem finMin_top {n : Nat} (p : Fin (n + 1)) :
    finMin ⟨n, Nat.lt_succ_self n⟩ p = p := by
  unfold finMin
  cases Nat.decLe n p.val with
  | isTrue h => exact Fin.ext (Nat.le_antisymm h (Nat.le_of_lt_succ p.isLt))
  | isFalse _ => rfl

private theorem finMax_bot {n : Nat} (p : Fin (n + 1)) :
    finMax ⟨0, Nat.zero_lt_succ n⟩ p = p := by
  unfold finMax
  cases Nat.decLe 0 p.val with
  | isTrue _ => rfl
  | isFalse h => exact False.elim (h (Nat.zero_le p.val))

private theorem finMax_top {n : Nat} (p : Fin (n + 1)) :
    finMax ⟨n, Nat.lt_succ_self n⟩ p = ⟨n, Nat.lt_succ_self n⟩ := by
  unfold finMax
  cases Nat.decLe n p.val with
  | isTrue h => exact Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ p.isLt) h)
  | isFalse _ => rfl

theorem theGrammar_probe_coupling (P : Imscription) :
    (tensorProduct theGrammar P).chirality = theGrammar.chirality ∧
    (tensorProduct theGrammar P).parity    = P.parity ∧
    (tensorProduct theGrammar P).fidelity  = P.fidelity ∧
    (tensorProduct theGrammar P).stoich    = P.stoich :=
  ⟨finMax_top P.chirality, finMin_top P.parity, finMin_top P.fidelity, finMax_bot P.stoich⟩

def axisArities : List Nat := [4, 5, 4, 5, 3, 5, 3, 4, 5, 4, 3, 4]

theorem grammar_partition_counts :
    axisArities.length = 12 ∧
    axisArities.foldl (· + ·) 0 = 49 ∧
    axisArities.foldl (· * ·) 1 = 17280000 := by
  decide

inductive Opcode where
  | VINIT | TANCH | AFWD | AREV | CLINK | IMSCRIB
  | FSPLIT | FFUSE | EVALT | EVALF | EVALI | IFIX
  deriving DecidableEq, Repr

open Opcode in
def rankEscalationProgram : List Opcode :=
  [ VINIT, FSPLIT, EVALT, AFWD, CLINK, IMSCRIB, IFIX
  , CLINK, IFIX, CLINK, IFIX, AREV, EVALF, FFUSE, EVALI, TANCH ]

def countOp (op : Opcode) (p : List Opcode) : Nat :=
  (p.filter (· == op)).length

theorem rankEscalation_counts :
    rankEscalationProgram.length = 16 ∧
    countOp .FSPLIT rankEscalationProgram = 1 ∧
    countOp .FFUSE rankEscalationProgram = 1 ∧
    countOp .CLINK rankEscalationProgram = 3 ∧
    countOp .IFIX rankEscalationProgram = 3 ∧
    countOp .IMSCRIB rankEscalationProgram = 1 := by
  decide

/-! ## §4. Basis Uniqueness `(k, d, b) = (3, 7, 4)`, Exterior Tower `Λ^L(ℂ⁸)`, & Compiler -/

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
    (h3 : (2 * (d - 1)) * (2 * (d - 1)) - d = 2 ^ b * (2 ^ b + 1) / 2 + 1) :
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
  let m := 2 * k
  have hsq : d * d - 1 = m * (m + 2) := by
    have ha : (m + 1) * (m + 1) = m * (m + 2) + 1 := by
      calc
        (m + 1) * (m + 1)
          = (m + 1) * m + (m + 1) * 1 := Nat.mul_add (m + 1) m 1
        _ = (m * m + 1 * m) + (m + 1) := by rw [Nat.add_mul, Nat.mul_one]
        _ = (m * m + m) + (m + 1) := by rw [Nat.one_mul]
        _ = ((m * m + m) + m) + 1 := (Nat.add_assoc (m * m + m) m 1).symm
        _ = (m * m + (m + m)) + 1 := by rw [Nat.add_assoc (m * m) m m]
        _ = (m * m + m * 2) + 1 := by rw [← Nat.mul_two]
        _ = m * (m + 2) + 1 := by rw [← Nat.mul_add]
    rw [hd_eq, ha, Nat.add_sub_cancel]
  rw [hsq, hd_sub] at h1
  have h2m : m + 2 = 2 * (k + 1) := by
    calc
      m + 2 = 2 * k + 2 * 1 := rfl
      _ = 2 * (k + 1) := (Nat.mul_add 2 k 1).symm
  have hlhs : k * (m * (m + 2)) = (4 * (k * k)) * (k + 1) := by
    calc
      k * (m * (m + 2))
        = k * ((2 * k) * (2 * (k + 1))) := by rw [h2m]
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
      (2 * (2 * k)) * (2 * (2 * k))
        = (4 * k) * (4 * k) := by rw [← Nat.mul_assoc 2 2 k]
      _ = 4 * (k * (4 * k)) := Nat.mul_assoc 4 k (4 * k)
      _ = 4 * ((k * 4) * k) := by rw [← Nat.mul_assoc k 4 k]
      _ = 4 * ((4 * k) * k) := by rw [Nat.mul_comm k 4]
      _ = 4 * (4 * (k * k)) := by rw [Nat.mul_assoc 4 k k]
      _ = (4 * (k * k)) * 4 := Nat.mul_comm 4 (4 * (k * k))
  rw [hlhs, hrhs] at h1
  have hpos : 0 < 4 * (k * k) := Nat.mul_pos (by decide) (Nat.mul_pos hk hk)
  have hk1 : k + 1 = 4 := Nat.eq_of_mul_eq_mul_left hpos h1
  have hk3 : k = 3 := Nat.add_right_cancel hk1
  have hd7 : d = 7 := by rw [hd_eq, hk3]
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
        have hmul : 1 * 2 ^ 5 ≤ 2 ^ t * 2 ^ 5 := Nat.mul_le_mul_right (2 ^ 5) (one_le_pow2 t)
        rw [Nat.one_mul] at hmul
        exact hmul
      have hprod : 32 * 33 ≤ 2 ^ (t + 5) * (2 ^ (t + 5) + 1) :=
        Nat.mul_le_mul hpow (Nat.add_le_add_right hpow 1)
      have hdiv0 : 528 ≤ 2 ^ (t + 5) * (2 ^ (t + 5) + 1) / 2 := by
        calc
          528 = (32 * 33) / 2 := by decide
          _ ≤ 2 ^ (t + 5) * (2 ^ (t + 5) + 1) / 2 :=
            Nat.div_le_div_right (c := 2) hprod
      have hdiv : 529 ≤ 2 ^ (t + 5) * (2 ^ (t + 5) + 1) / 2 + 1 := by
        calc
          529 = 528 + 1 := rfl
          _ ≤ 2 ^ (t + 5) * (2 ^ (t + 5) + 1) / 2 + 1 :=
            Nat.add_le_add_right hdiv0 1
      rw [← h3] at hdiv
      exact absurd hdiv (by decide)
  exact ⟨hk3, hd7, hb4⟩

def binom : Nat → Nat → Nat
  | _,     0     => 1
  | 0,     _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem exterior_three_eq_recon_iff (d : Nat) (hd : 0 < d) :
    (d + 1) * d * (d - 1) = 6 * (d * (d + 1)) ↔ d = 7 := by
  constructor
  · intro h
    have hpos : 0 < d * (d + 1) := Nat.mul_pos hd (Nat.succ_pos d)
    have h1 : (d * (d + 1)) * (d - 1) = (d * (d + 1)) * 6 := by
      calc
        (d * (d + 1)) * (d - 1)
          = (d + 1) * d * (d - 1) := by rw [Nat.mul_comm d (d + 1)]
        _ = 6 * (d * (d + 1)) := h
        _ = (d * (d + 1)) * 6 := Nat.mul_comm 6 (d * (d + 1))
    have hsub : d - 1 = 6 := Nat.eq_of_mul_eq_mul_left hpos h1
    calc
      d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
      _ = 6 + 1 := by rw [hsub]
  · intro h
    subst h
    decide

theorem exterior_tower_at_seven :
    binom 8 0 = 1 ∧ binom 8 1 = 8 ∧ binom 8 2 = 28 ∧ binom 8 3 = 56 ∧
    8 = 2 * 4 ∧ 28 = 4 * 7 ∧ 56 = 7 * 8 ∧ 3 * binom 8 3 = 168 := by
  decide

structure ForcedBasis where
  k : Nat
  d : Nat
  b : Nat

def derivedAxes      (B : ForcedBasis) : Nat := 2 * (B.d - 1)
def derivedFrob      (B : ForcedBasis) : Nat := B.d - 1
def derivedAmplify   (B : ForcedBasis) : Nat := B.d + 1
def derivedRecon     (B : ForcedBasis) : Nat := B.d * (B.d + 1)
def derivedSixteen3  (B : ForcedBasis) : Nat := 2 ^ B.b
def derivedBareAlpha (B : ForcedBasis) : Nat := (derivedAxes B) ^ 2 - B.d
def derivedFano      (B : ForcedBasis) : Nat := B.k * derivedRecon B

inductive SectorOutput where
  | bareInverseCoupling   (val : Nat)
  | rationalBranching     (num den : Nat)
  | invSqrtChannel        (orders rad : Nat)
  | spectralVolumeFactor  (prefactor piPow rad fano : Nat)
  | weakMixing            (num den sixteen : Nat)
  deriving DecidableEq, Repr

inductive SectorQuery where
  | fineStructureBare
  | higgsOverElectronPrefactor
  | vevOverElectronPrefactor
  | higgsOverVevTree
  | strongCouplingMZ
  | protonOverElectron
  | weakMixingMZ
  deriving DecidableEq, Repr

def compileSector (B : ForcedBasis) : SectorQuery → SectorOutput
  | .fineStructureBare          => .bareInverseCoupling (derivedBareAlpha B)
  | .higgsOverElectronPrefactor => .rationalBranching B.b (B.d * derivedFrob B)
  | .vevOverElectronPrefactor   => .rationalBranching B.k (derivedSixteen3 B)
  | .higgsOverVevTree           => .rationalBranching (2 * derivedSixteen3 B) (B.d * B.k ^ 2)
  | .strongCouplingMZ           => .invSqrtChannel B.k (derivedAmplify B)
  | .protonOverElectron         => .spectralVolumeFactor (B.k * 2) (B.k + 2) (derivedAmplify B) (derivedFano B)
  | .weakMixingMZ               => .weakMixing B.k (derivedAxes B + 1) (derivedSixteen3 B)

theorem compiler_outputs_at_unique_basis :
    let B : ForcedBasis := ⟨3, 7, 4⟩
    compileSector B .fineStructureBare          = .bareInverseCoupling 137 ∧
    compileSector B .higgsOverElectronPrefactor = .rationalBranching 4 42 ∧
    compileSector B .vevOverElectronPrefactor   = .rationalBranching 3 16 ∧
    compileSector B .higgsOverVevTree           = .rationalBranching 32 63 ∧
    compileSector B .strongCouplingMZ           = .invSqrtChannel 3 8 ∧
    compileSector B .protonOverElectron         = .spectralVolumeFactor 6 5 8 168 ∧
    compileSector B .weakMixingMZ               = .weakMixing 3 13 16 := by
  decide

/-! ## §5. Horn Torus, Embedded Bloch Sphere `{B, N, T, F}`, & Spinor Cover over `ℤ` -/

def onHornTorusMeridian (r R z : Int) : Prop :=
  (R - r) * (R - r) + z * z = r * r

def onBlochSphereMeridian (r R z : Int) : Prop :=
  R * R + z * z = r * r

def onBlochSphere3D (r x y z : Int) : Prop :=
  x * x + y * y + z * z = r * r

private theorem zero_add_neg_sq (r : Int) : 0 * 0 + 0 * 0 + (-r) * (-r) = r * r := by
  calc
    0 * 0 + 0 * 0 + (-r) * (-r)
      = (-r) * (-r) := Int.zero_add ((-r) * (-r))
    _ = -(r * (-r)) := Int.neg_mul r (-r)
    _ = -(-(r * r)) := by rw [Int.mul_neg r r]
    _ = r * r := Int.neg_neg (r * r)

theorem belnap_poles_on_bloch_sphere (r : Int) :
    onBlochSphere3D r 0 0 r ∧
    onBlochSphere3D r 0 0 (-r) ∧
    onBlochSphere3D r r 0 0 ∧
    onBlochSphere3D r (-r) 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Int.zero_add (r * r)
  · exact zero_add_neg_sq r
  · calc
      r * r + 0 * 0 + 0 * 0 = r * r + 0 := Int.add_zero (r * r + 0)
      _ = r * r := Int.add_zero (r * r)
  · calc
      (-r) * (-r) + 0 * 0 + 0 * 0 = ((-r) * (-r) + 0) + 0 := rfl
      _ = (-r) * (-r) + 0 := Int.add_zero _
      _ = (-r) * (-r) := Int.add_zero _
      _ = -(r * (-r)) := Int.neg_mul r (-r)
      _ = -(-(r * r)) := by rw [Int.mul_neg r r]
      _ = r * r := Int.neg_neg (r * r)

theorem pinch_point_on_horn_torus (r : Int) : onHornTorusMeridian r 0 0 := by
  unfold onHornTorusMeridian
  calc
    (0 - r) * (0 - r) + 0 * 0
      = (-r) * (-r) + 0 := by rw [Int.zero_sub r]; rfl
    _ = (-r) * (-r) := Int.add_zero _
    _ = -(r * (-r)) := Int.neg_mul r (-r)
    _ = -(-(r * r)) := by rw [Int.mul_neg r r]
    _ = r * r := Int.neg_neg (r * r)

theorem horn_torus_bloch_intersection
    (r R z : Int) (hr : r ≠ 0)
    (hT : onHornTorusMeridian r R z)
    (hS : onBlochSphereMeridian r R z) :
    (2 * R = r) ∧
    (4 * (z * z) = 3 * (r * r)) ∧
    (2 * (R * (R - r) + z * z) = r * r) := by
  unfold onHornTorusMeridian at hT
  unfold onBlochSphereMeridian at hS
  let d := R - r
  have hR : R = d + r := (Int.sub_add_cancel R r).symm
  have hEq : d * d = R * R := by
    have hcancel : z * z + d * d = z * z + R * R := by
      calc
        z * z + d * d = d * d + z * z := Int.add_comm _ _
        _ = R * R + z * z := hT.trans hS.symm
        _ = z * z + R * R := Int.add_comm _ _
    exact Int.add_left_cancel hcancel
  have hexp : R * R = d * d + r * (d + R) := by
    calc
      R * R = (d + r) * (d + r) := by rw [← hR]
      _ = (d + r) * d + (d + r) * r := Int.mul_add (d + r) d r
      _ = (d * d + r * d) + (d * r + r * r) := by rw [Int.add_mul, Int.add_mul]
      _ = d * d + (r * d + (r * d + r * r)) := by rw [Int.mul_comm d r, Int.add_assoc]
      _ = d * d + r * (d + (d + r)) := by
            rw [← Int.mul_add r d r, ← Int.mul_add r d (d + r)]
      _ = d * d + r * (d + R) := by rw [← hR]
  have hzero : 0 = r * (d + R) := by
    have h1 : d * d + 0 = d * d + r * (d + R) := by
      calc
        d * d + 0 = d * d := Int.add_zero (d * d)
        _ = R * R := hEq
        _ = d * d + r * (d + R) := hexp
    exact Int.add_left_cancel h1
  have hsum : 0 = d + R :=
    Int.eq_of_mul_eq_mul_left hr ((Int.mul_zero r).trans hzero)
  have hr2 : r = 2 * R := by
    calc
      r = 0 + r := (Int.zero_add r).symm
      _ = (d + R) + r := by rw [← hsum]
      _ = (d + r) + R := by rw [Int.add_assoc, Int.add_comm R r, ← Int.add_assoc]
      _ = R + R := by rw [← hR]
      _ = 2 * R := (Int.two_mul R).symm
  have hzz : z * z = 3 * (R * R) := by
    have h1 : R * R + z * z = R * R + 3 * (R * R) := by
      calc
        R * R + z * z = r * r := hS
        _ = (2 * R) * (2 * R) := by rw [hr2]
        _ = (2 * 2) * (R * R) := by
              rw [Int.mul_assoc 2 R (2 * R), Int.mul_comm R (2 * R),
                  Int.mul_assoc 2 R R, ← Int.mul_assoc 2 2 (R * R)]
        _ = (1 + 3) * (R * R) := rfl
        _ = 1 * (R * R) + 3 * (R * R) := Int.add_mul 1 3 (R * R)
        _ = R * R + 3 * (R * R) := by rw [Int.one_mul]
    exact Int.add_left_cancel h1
  have h4z : 4 * (z * z) = 3 * (r * r) := by
    calc
      4 * (z * z) = 4 * (3 * (R * R)) := by rw [hzz]
      _ = 3 * (4 * (R * R)) := Int.mul_left_comm 4 3 (R * R)
      _ = 3 * ((2 * R) * (2 * R)) := by
            rw [show (4 : Int) = 2 * 2 from rfl, Int.mul_assoc 2 2 (R * R),
                ← Int.mul_assoc 2 R R, Int.mul_comm (2 * R) R,
                ← Int.mul_assoc 2 R (2 * R)]
      _ = 3 * (r * r) := by rw [← hr2]
  have hRd : R * d + R * R = 0 := by
    rw [← Int.mul_add, ← hsum, Int.mul_zero]
  have hdot : R * d + z * z = 2 * (R * R) := by
    have h1 : (R * d + z * z) + R * R = 2 * (R * R) + R * R := by
      calc
        (R * d + z * z) + R * R
          = (R * d + R * R) + z * z := by
              rw [Int.add_assoc, Int.add_comm (z * z) (R * R), ← Int.add_assoc]
        _ = 0 + z * z := by rw [hRd]
        _ = 3 * (R * R) := by rw [Int.zero_add, hzz]
        _ = (2 + 1) * (R * R) := rfl
        _ = 2 * (R * R) + 1 * (R * R) := Int.add_mul 2 1 (R * R)
        _ = 2 * (R * R) + R * R := by rw [Int.one_mul]
    have h1' : R * R + (R * d + z * z) = R * R + (2 * (R * R)) := by
      calc
        R * R + (R * d + z * z) = (R * d + z * z) + R * R := Int.add_comm _ _
        _ = 2 * (R * R) + R * R := h1
        _ = R * R + 2 * (R * R) := Int.add_comm _ _
    exact Int.add_left_cancel h1'
  have hangle : 2 * (R * d + z * z) = r * r := by
    calc
      2 * (R * d + z * z) = 2 * (2 * (R * R)) := by rw [hdot]
      _ = 2 * ((2 * R) * R) := by rw [← Int.mul_assoc 2 R R]
      _ = 2 * (R * (2 * R)) := by rw [Int.mul_comm (2 * R) R]
      _ = (2 * R) * (2 * R) := (Int.mul_assoc 2 R (2 * R)).symm
      _ = r * r := by rw [← hr2]
  exact ⟨hr2.symm, h4z, hangle⟩

theorem minimal_mean_curvature_at_intersection (r R : Int) (h : 2 * R = r) :
    r + 2 * (R - r) = 0 := by
  have hsum : (r + 2 * (R - r)) + 2 * r = 0 + 2 * r := by
    calc
      (r + 2 * (R - r)) + 2 * r
        = r + (2 * (R - r) + 2 * r) := Int.add_assoc r (2 * (R - r)) (2 * r)
      _ = r + 2 * ((R - r) + r) := by rw [← Int.mul_add]
      _ = r + 2 * R := by rw [Int.sub_add_cancel]
      _ = r + r := by rw [h]
      _ = 2 * r := (Int.two_mul r).symm
      _ = 0 + 2 * r := (Int.zero_add (2 * r)).symm
  have hsum' : 2 * r + (r + 2 * (R - r)) = 2 * r + 0 := by
    calc
      2 * r + (r + 2 * (R - r)) = (r + 2 * (R - r)) + 2 * r :=
        Int.add_comm _ _
      _ = 0 + 2 * r := hsum
      _ = 2 * r + 0 := Int.add_comm _ _
  exact Int.add_left_cancel hsum'

/-- Pure `Int` spinor double-cover identity via stereographic half-angle `t = tan(v / 2)`:
    `R_num = 2r`, `z_num = 2rt`, `D = 1 + t²` satisfies the exact horn-torus equation
    `(R_num - r * D)² + z_num² = (r * D)²` and `R_num² + z_num² = 4 r² D`. -/
theorem horn_weierstrass_spinor_identity (r t : Int) :
    let D := 1 + t * t
    let Rnum := 2 * r
    let znum := 2 * r * t
    ((Rnum - r * D) * (Rnum - r * D) + znum * znum = (r * D) * (r * D)) ∧
    (Rnum * Rnum + znum * znum = 4 * (r * r) * D) ∧
    (Rnum * t = znum) := by
  intro D Rnum znum
  have hD : D = 1 + t * t := rfl
  have h3 : Rnum * t = znum := rfl
  have h2 : Rnum * Rnum + znum * znum = 4 * (r * r) * D := by
    have hR2 : Rnum * Rnum = 4 * (r * r) * 1 := by
      calc
        (2 * r) * (2 * r)
          = 2 * (r * (2 * r)) := Int.mul_assoc 2 r (2 * r)
        _ = 2 * ((2 * r) * r) := by rw [Int.mul_comm r (2 * r)]
        _ = 2 * (2 * (r * r)) := by rw [Int.mul_assoc 2 r r]
        _ = (2 * 2) * (r * r) := (Int.mul_assoc 2 2 (r * r)).symm
        _ = 4 * (r * r) * 1 := (Int.mul_one (4 * (r * r))).symm
    have hz2 : znum * znum = 4 * (r * r) * (t * t) := by
      calc
        (2 * r * t) * (2 * r * t)
          = (Rnum * t) * (Rnum * t) := rfl
        _ = Rnum * (t * (Rnum * t)) := Int.mul_assoc Rnum t (Rnum * t)
        _ = Rnum * ((Rnum * t) * t) := by rw [Int.mul_comm t (Rnum * t)]
        _ = Rnum * (Rnum * (t * t)) := by rw [Int.mul_assoc Rnum t t]
        _ = (Rnum * Rnum) * (t * t) := (Int.mul_assoc Rnum Rnum (t * t)).symm
        _ = (4 * (r * r)) * (t * t) := by
              rw [hR2, Int.mul_one]
    calc
      Rnum * Rnum + znum * znum
        = 4 * (r * r) * 1 + 4 * (r * r) * (t * t) := by rw [hR2, hz2]
      _ = 4 * (r * r) * (1 + t * t) := (Int.mul_add (4 * (r * r)) 1 (t * t)).symm
      _ = 4 * (r * r) * D := rfl
  have h1 : (Rnum - r * D) * (Rnum - r * D) + znum * znum = (r * D) * (r * D) := by
    have hsub : Rnum - r * D = r * (1 - t * t) := by
      have htmp : r * (1 - t * t) + r * D = Rnum := by
        calc
          r * (1 - t * t) + r * (1 + t * t)
            = r * ((1 - t * t) + (1 + t * t)) := (Int.mul_add r _ _).symm
          _ = r * (((1 - t * t) + t * t) + 1) := by
                rw [Int.add_comm 1 (t * t), Int.add_assoc (1 - t * t) (t * t) 1]
          _ = r * (1 + 1) := by rw [Int.sub_add_cancel]
          _ = (1 + 1) * r := Int.mul_comm r 2
          _ = 2 * r := rfl
      have htmp2 : (Rnum - r * D) + r * D = r * (1 - t * t) + r * D :=
        (Int.sub_add_cancel Rnum (r * D)).trans htmp.symm
      have htmp2' : r * D + (Rnum - r * D) = r * D + r * (1 - t * t) := by
        calc
          r * D + (Rnum - r * D) = (Rnum - r * D) + r * D := Int.add_comm _ _
          _ = r * (1 - t * t) + r * D := htmp2
          _ = r * D + r * (1 - t * t) := Int.add_comm _ _
      exact Int.add_left_cancel htmp2'
    have hsq1 : (1 - t * t) * (1 - t * t) + 4 * (t * t) = (1 + t * t) * (1 + t * t) := by
      let u := t * t
      have hsum : (1 - u) * (1 - u) + 4 * u = (1 + u) * (1 + u) := by
        have hid : (1 - u) + 2 * u = 1 + u := by
          calc
            (1 - u) + 2 * u = (1 - u) + (u + u) := by rw [Int.two_mul]
            _ = ((1 - u) + u) + u := (Int.add_assoc (1 - u) u u).symm
            _ = 1 + u := by rw [Int.sub_add_cancel]
        have hsqd : (1 + u) * (1 + u) - (1 - u) * (1 - u) = 4 * u := by
          calc
            (1 + u) * (1 + u) - (1 - u) * (1 - u)
              = ((1 - u) + 2 * u) * ((1 - u) + 2 * u) - (1 - u) * (1 - u) := by rw [← hid]
            _ = (((1 - u) + 2 * u) * (1 - u) + ((1 - u) + 2 * u) * (2 * u)) - (1 - u) * (1 - u) := by
                  rw [Int.mul_add]
            _ = (((1 - u) * (1 - u) + 2 * u * (1 - u)) + ((1 - u) * (2 * u) + 2 * u * (2 * u))) - (1 - u) * (1 - u) := by
                  rw [Int.add_mul, Int.add_mul]
            _ = ((1 - u) * (1 - u) + (2 * u * (1 - u) + ((1 - u) * (2 * u) + 2 * u * (2 * u)))) - (1 - u) * (1 - u) := by
                  rw [Int.add_assoc]
            _ = (2 * u * (1 - u) + ((1 - u) * (2 * u) + 2 * u * (2 * u))) := by
                  rw [Int.add_comm ((1 - u) * (1 - u)), Int.add_sub_cancel]
            _ = (2 * u) * ((1 - u) + ((1 - u) + 2 * u)) := by
                  rw [Int.mul_comm (1 - u) (2 * u), ← Int.mul_add (2 * u) (1 - u) (2 * u), ← Int.mul_add (2 * u)]
            _ = (2 * u) * ((1 - u) + (1 + u)) := by rw [hid]
            _ = (2 * u) * 2 := by
                  have hsumU : (1 - u) + (1 + u) = 2 := by
                    calc
                      (1 - u) + (1 + u) = (1 - u) + (u + 1) := by rw [Int.add_comm 1 u]
                      _ = ((1 - u) + u) + 1 := (Int.add_assoc (1 - u) u 1).symm
                      _ = 1 + 1 := by rw [Int.sub_add_cancel]
                      _ = 2 := rfl
                  rw [hsumU]
            _ = 4 * u := by
                  rw [Int.mul_comm (2 * u) 2, ← Int.mul_assoc 2 2 u]
                  rfl
        calc
          (1 - u) * (1 - u) + 4 * u =
              (1 - u) * (1 - u) + ((1 + u) * (1 + u) - (1 - u) * (1 - u)) := by
                rw [← hsqd]
          _ = ((1 + u) * (1 + u) - (1 - u) * (1 - u)) +
                (1 - u) * (1 - u) := Int.add_comm _ _
          _ = (1 + u) * (1 + u) := Int.sub_add_cancel _ _
      exact hsum
    have hz_rew : znum * znum = (r * r) * (4 * (t * t)) := by
      calc
        znum * znum = (2 * r * t) * (2 * r * t) := rfl
        _ = 4 * (r * r) * (t * t) := by
              have hR2 : (2 * r) * (2 * r) = 4 * (r * r) := by
                calc
                  (2 * r) * (2 * r)
                    = 2 * (r * (2 * r)) := Int.mul_assoc 2 r (2 * r)
                  _ = 2 * ((2 * r) * r) := by rw [Int.mul_comm r (2 * r)]
                  _ = 2 * (2 * (r * r)) := by rw [Int.mul_assoc 2 r r]
                  _ = (2 * 2) * (r * r) := (Int.mul_assoc 2 2 (r * r)).symm
              calc
                (2 * r * t) * (2 * r * t)
                  = (2 * r) * (t * ((2 * r) * t)) := Int.mul_assoc (2 * r) t ((2 * r) * t)
                _ = (2 * r) * (((2 * r) * t) * t) := by rw [Int.mul_comm t ((2 * r) * t)]
                _ = (2 * r) * ((2 * r) * (t * t)) := by rw [Int.mul_assoc (2 * r) t t]
                _ = ((2 * r) * (2 * r)) * (t * t) := (Int.mul_assoc (2 * r) (2 * r) (t * t)).symm
                _ = 4 * (r * r) * (t * t) := by rw [hR2]
        _ = (r * r) * (4 * (t * t)) := by
              rw [Int.mul_comm 4 (r * r), Int.mul_assoc (r * r) 4 (t * t)]
    have hD2 : (r * D) * (r * D) = (r * r) * (D * D) := by
      calc
        (r * D) * (r * D) = r * (D * (r * D)) := Int.mul_assoc r D (r * D)
        _ = r * ((r * D) * D) := by rw [Int.mul_comm D (r * D)]
        _ = r * (r * (D * D)) := by rw [Int.mul_assoc r D D]
        _ = (r * r) * (D * D) := (Int.mul_assoc r r (D * D)).symm
    have hsub2 : (Rnum - r * D) * (Rnum - r * D) = (r * r) * ((1 - t * t) * (1 - t * t)) := by
      rw [hsub]
      calc
        (r * (1 - t * t)) * (r * (1 - t * t))
          = r * ((1 - t * t) * (r * (1 - t * t))) := Int.mul_assoc r _ _
        _ = r * ((r * (1 - t * t)) * (1 - t * t)) := by rw [Int.mul_comm (1 - t * t) (r * (1 - t * t))]
        _ = r * (r * ((1 - t * t) * (1 - t * t))) := by rw [Int.mul_assoc r (1 - t * t) (1 - t * t)]
        _ = (r * r) * ((1 - t * t) * (1 - t * t)) := (Int.mul_assoc r r _).symm
    rw [hsub2, hz_rew, hD2, ← Int.mul_add, hsq1]
  exact ⟨h1, h2, h3⟩

/-! ## §6. Lichnerowicz Algebraic Signs (`+1, -1, +1`) -/

theorem lichnerowicz_a2_sign (R : Int) :
    6 * (-R) + 4 * R = -2 * R := by
  calc
    6 * (-R) + 4 * R = (-6) * R + 4 * R := by rw [Int.mul_neg, Int.neg_mul]
    _ = (-6 + 4) * R := (Int.add_mul (-6) 4 R).symm
    _ = -2 * R := rfl

theorem lichnerowicz_a4_gauge_sign :
    180 * 1 - 30 * 2 = 2 * 60 := by
  decide

theorem lichnerowicz_2d_R2_coeff :
    60 * (-4 : Int) + 180 * 1 + 30 * (-2 : Int) + 16 * (5 - 1 + 2) = -24 := by
  decide

/-! ## §7. Exact Constructive 12-Digit Machin `π` Certificate (Zero Rounding Loss) -/

def D5   : Nat := 14549535 * 5^21
def D239 : Nat := 315 * 239^9

def sumPos5 : Nat :=
  D5 / (1 * 5^1) + D5 / (5 * 5^5) + D5 / (9 * 5^9) + D5 / (13 * 5^13) + D5 / (17 * 5^17)

def sumNeg5 : Nat :=
  D5 / (3 * 5^3) + D5 / (7 * 5^7) + D5 / (11 * 5^11) + D5 / (15 * 5^15) + D5 / (19 * 5^19)

def rem5 : Nat := D5 / (21 * 5^21)

def sumPos239 : Nat := D239 / (1 * 239^1) + D239 / (5 * 239^5)
def sumNeg239 : Nat := D239 / (3 * 239^3) + D239 / (7 * 239^7)
def rem239    : Nat := D239 / (9 * 239^9)

def pLo12 : Nat := 3141592653589
def pHi12 : Nat := 3141592653590

/-- Exact rational Machin enclosure proving `pLo12 / 10¹² < π < pHi12 / 10¹²`
    directly from `16 * arctan(1/5) - 4 * arctan(1/239) = π` (`N=10`, `N=4`). -/
theorem machin_pi_12digit_bounds :
    (pLo12 * D5 * D239 + 10^12 * (16 * sumNeg5 * D239 + 4 * (sumPos239 + rem239) * D5) <
      10^12 * (16 * sumPos5 * D239 + 4 * sumNeg239 * D5)) ∧
    (10^12 * (16 * (sumPos5 + rem5) * D239 + 4 * sumNeg239 * D5) <
      pHi12 * D5 * D239 + 10^12 * (16 * sumNeg5 * D239 + 4 * sumPos239 * D5)) := by
  decide

/-! ## §8. Coupled `PhysicsProcessState`: 4-Step `wind` + `loopMap` Contraction + CODATA/PDG -/

/-- Exact constructive interval step for `F(x) = 137 + π²/(2x) - π/(14x²) + 1/(3x³)`
    scaled by `10¹²`, using the Machin 12-digit `π` enclosure `[pLo12, pHi12] / 10¹²`. -/
def loopStepLo (xLo xHi : Nat) : Nat :=
  137 * 10^12 + pLo12^2 / (2 * xHi) + 10^48 / (3 * xHi^3) -
    (pHi12 * 10^24 + 14 * xLo^2 - 1) / (14 * xLo^2)

def loopStepHi (xLo xHi : Nat) : Nat :=
  137 * 10^12 + (pHi12^2 + 2 * xLo - 1) / (2 * xLo) +
    (10^48 + 3 * xLo^3 - 1) / (3 * xLo^3) -
    (pLo12 * 10^24) / (14 * xHi^2)

structure PhysicsProcessState where
  pl  : ProcessState
  xLo : Nat
  xHi : Nat
  deriving DecidableEq, Repr

def physicsAdvance (p : PhysicsProcessState) : PhysicsProcessState :=
  ⟨advance p.pl, loopStepLo p.xLo p.xHi, loopStepHi p.xLo p.xHi⟩

def physicsRun : Nat → PhysicsProcessState → PhysicsProcessState
  | 0, p => p
  | n + 1, p => physicsAdvance (physicsRun n p)

def physicsStart : PhysicsProcessState :=
  ⟨start, 137 * 10^12, 137 * 10^12⟩

theorem physicsAdvance_preserves_information (p : PhysicsProcessState) :
    ProcessLe p.pl (physicsAdvance p).pl :=
  advance_preserves_information p.pl

theorem physics_four_completes_prima_logica :
    (physicsRun 4 physicsStart).pl.carrier = total ∧
    (physicsRun 4 physicsStart).pl.winding = ⟨.p00, 1⟩ ∧
    (physicsRun 4 physicsStart).pl.history.length = 4 := by
  decide

def boxLo12 : Nat := 137035999171000
def boxHi12 : Nat := 137035999172000

/-- Synchronized 4-step `wind` convergence:
    1. After 4 steps from bare `137`, the coupling interval lands strictly inside `[boxLo12, boxHi12]`
    2. `loopStep` maps `[boxLo12, boxHi12]` strictly into itself (`100×` single-step contraction `≤ 10`)
    3. `[boxLo12, boxHi12]` lies strictly inside the CODATA 2022 `1σ` band `[137.035999156, 137.035999198]` -/
theorem physics_four_contraction_and_codata :
    (boxLo12 ≤ (physicsRun 4 physicsStart).xLo ∧ (physicsRun 4 physicsStart).xHi ≤ boxHi12) ∧
    (boxLo12 ≤ loopStepLo boxLo12 boxHi12 ∧ loopStepHi boxLo12 boxHi12 ≤ boxHi12) ∧
    (loopStepHi boxLo12 boxHi12 - loopStepLo boxLo12 boxHi12 ≤ 10) ∧
    (137035999156000 ≤ boxLo12 ∧ boxHi12 ≤ 137035999198000) := by
  decide

/-! ### Complete Empirical Validation & Divisor Isolation Suite -/

def absDiff (x y : Nat) : Nat :=
  if x ≤ y then y - x else x - y

def scanL1 : List Nat :=
  (List.range 65).filter fun m =>
    0 < m && decide (absDiff (4 * 98696044 * 100) (35999 * m * 137036) ≤ 100 * m * 137036)

def scanL2 : List Nat :=
  (List.range 129).filter fun m =>
    0 < m &&
    decide (absDiff
      (314159265 * 314159265 * m * 137035999 - 4 * 10^14 * 314159265)
      (20 * 35999177 * m * 137035999 * 137035999)
      ≤ 4000 * m * 137035999 * 137035999)

def meNum  : Nat := 51099895069
def kLo6   : Nat := 137035999
def kHi6   : Nat := 137036000
def piLo8  : Nat := 314159265
def piHi8  : Nat := 314159266
def vevNum : Nat := 24621965
def qLo9   : Nat := 2828427124
def qHi9   : Nat := 2828427125
def aLo9   : Nat := 137035999040
def aHi9   : Nat := 137035999200
def muLo9  : Nat := 1836152673394
def muHi9  : Nat := 1836152673458
def s72Lo8 : Nat := 848528137
def s72Hi8 : Nat := 848528138

def sumNineQ2 : Nat → Nat
  | 3 => 3 * (4 + 1 + 1)
  | 4 => 3 * (4 + 1 + 1 + 4)
  | 5 => 3 * (4 + 1 + 1 + 4 + 1)
  | 6 => 3 * (4 + 1 + 1 + 4 + 1 + 4)
  | _ => 0

theorem master_all_empirical_certificates :
    (scanL1 = [8] ∧ scanL2 = [28]) ∧
    (200 * 1370360109 * 360109 < 314159265 * 314159265 ∧
     314159266 * 314159266 < 200 * 1370360111 * 360111) ∧
    (1400 * 1370359990 * 1370359990 * 359990 + 10^15 * 314159265 <
      7 * 314159265 * 314159265 * 1370359990 ∧
     7 * 314159266 * 314159266 * 1370359991 <
      1400 * 1370359991 * 1370359991 * 359991 + 10^15 * 314159266) ∧
    ((8^4 * (2^4 * 120)) * 3^7 = (2^19 * 5) * 9^4) ∧
    (12509 * 21 * 10^12 ≤ 2 * 137^3 * meNum ∧ 2 * 137^3 * meNum ≤ 12531 * 21 * 10^12) ∧
    (12509 * 21 * 10^24 ≤ 2 * 137 * kLo6^2 * meNum ∧ 2 * 137 * kHi6^2 * meNum ≤ 12531 * 21 * 10^24) ∧
    (12509 * 21 * 10^30 ≤ 2 * kLo6^3 * meNum ∧ 2 * kHi6^3 * meNum ≤ 12531 * 21 * 10^30) ∧
    (12520 * 63 * 10^3 * (2 * piHi8 * kHi6) ≤ 32 * (2 * piHi8 * kHi6 + 10^14) * vevNum ∧
     32 * (2 * piLo8 * kLo6 + 10^14) * vevNum ≤ 12522 * 63 * 10^3 * (2 * piLo8 * kLo6)) ∧
    (qLo9 * qLo9 < 8 * 10^18 ∧ 8 * 10^18 < qHi9 * qHi9) ∧
    (muLo9 * 168 * 10^51 * aHi9^2 * qHi9 * aLo9^3 + 6 * pLo12^5 * 10^27 * aHi9^2 * qHi9 ≤
      6 * pLo12^5 * (168 * aHi9^2 * qHi9 * aLo9^3 + 168 * 10^27 * aLo9^3) ∧
     6 * pHi12^5 * (168 * aLo9^2 * qLo9 * aHi9^3 + 168 * 10^27 * aHi9^3) ≤
      muHi9 * 168 * 10^51 * aLo9^2 * qLo9 * aHi9^3 + 6 * pHi12^5 * 10^27 * aLo9^2 * qLo9) ∧
    (sumNineQ2 3 = 9 * 2 ∧ sumNineQ2 4 = 3 * 10 ∧ sumNineQ2 5 = 3 * 11 ∧ sumNineQ2 6 = 9 * 5) ∧
    (72 * 1171 * 1171 ≤ 10^8 ∧ 10^8 ≤ 72 * 1189 * 1189) ∧
    (s72Lo8 * s72Lo8 < 72 * 10^16 ∧ 72 * 10^16 < s72Hi8 * s72Hi8) ∧
    (2083 * 85 * s72Hi8 * piHi8 < 100 * 1707 * (s72Hi8 * piHi8 + 10^16) ∧
     100 * 1707 * (s72Lo8 * piLo8 + 10^16) < 2084 * 85 * s72Lo8 * piLo8) ∧
    (23118 * 208 * kHi6 ≤ 3 * 16 * 10^5 * kHi6 + 13 * 10^11 ∧
     3 * 16 * 10^5 * kLo6 + 13 * 10^11 ≤ 23126 * 208 * kLo6) ∧
    (let sNum : Nat := 231225
     let denL : Nat := 5 * 10^11 - 2 * sNum * 10^6 + 4 * sNum * sNum
     let numQ : Nat := (15 * 10^12 - 28 * sNum * 10^6) * 3 + 88 * sNum * sNum
     let cQCD : Nat := 1038822
     ((20742 * 10^6 + 87 * 10^6) * 6 * denL ≤ numQ * cQCD * 1000) ∧
     (numQ * cQCD * 1000 ≤ (20792 * 10^6 + 87 * 10^6) * 6 * denL)) := by
  decide

/-! ## §9. Axiom Audit (`"does not depend on any axioms"` on Every Theorem) -/

#print axioms leI_refl
#print axioms leI_trans
#print axioms mu_delta
#print axioms inc_noncommutative
#print axioms inc_total_fixed
#print axioms wind_information_monotone
#print axioms wind_four_to_total
#print axioms clone_TF_determined
#print axioms wind_not_in_clone
#print axioms winding_count_monotone
#print axioms frame_reassembles
#print axioms prefix_append_one
#print axioms prefix_refl
#print axioms prefix_trans
#print axioms processLe_refl
#print axioms processLe_trans
#print axioms advance_preserves_information
#print axioms list_length_append_one
#print axioms advance_ne_self
#print axioms run_winding_projection
#print axioms run_four_starts_new_winding
#print axioms run_history_length
#print axioms run_four_carrier_total
#print axioms grammar_self_reentry
#print axioms finMin_top
#print axioms finMax_bot
#print axioms finMax_top
#print axioms theGrammar_probe_coupling
#print axioms grammar_partition_counts
#print axioms rankEscalation_counts
#print axioms one_le_pow2
#print axioms unique_k_d_b_from_axioms
#print axioms exterior_three_eq_recon_iff
#print axioms exterior_tower_at_seven
#print axioms compiler_outputs_at_unique_basis
#print axioms zero_add_neg_sq
#print axioms belnap_poles_on_bloch_sphere
#print axioms pinch_point_on_horn_torus
#print axioms horn_torus_bloch_intersection
#print axioms minimal_mean_curvature_at_intersection
#print axioms horn_weierstrass_spinor_identity
#print axioms lichnerowicz_a2_sign
#print axioms lichnerowicz_a4_gauge_sign
#print axioms lichnerowicz_2d_R2_coeff
#print axioms machin_pi_12digit_bounds
#print axioms physicsAdvance_preserves_information
#print axioms physics_four_completes_prima_logica
#print axioms physics_four_contraction_and_codata
#print axioms master_all_empirical_certificatesal_certificates

end PrimaLogicaAppendOnlyPhysics