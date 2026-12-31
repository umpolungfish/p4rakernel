import Mathlib

/-!
# Prima Logica, Append-Only Unfolding, Imscription, and P vs NP Obstruction Kernel
-/

namespace PrimaLogicaAppendOnlyTemplate


/-! ## Carrier and the three orders -/

structure Sixteen3 where
  hasN : Bool
  hasT : Bool
  hasF : Bool
  hasB : Bool
  deriving Inhabited, BEq, DecidableEq, Repr

def state (n t f b : Bool) : Sixteen3 := ⟨n, t, f, b⟩

def void : Sixteen3 := state false false false false
def onlyN : Sixteen3 := state true false false false
def onlyT : Sixteen3 := state false true false false
def onlyF : Sixteen3 := state false false true false
def onlyB : Sixteen3 := state false false false true
def bothTF : Sixteen3 := state false true true false
def total : Sixteen3 := state true true true true

def ofBool (b : Bool) : Sixteen3 :=
  if b then onlyT else onlyF

def joinI (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN || y.hasN, x.hasT || y.hasT,
    x.hasF || y.hasF, x.hasB || y.hasB⟩

def joinT (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN && y.hasN, x.hasT || y.hasT,
    x.hasF && y.hasF, x.hasB || y.hasB⟩

def meetT (x y : Sixteen3) : Sixteen3 :=
  ⟨x.hasN || y.hasN, x.hasT && y.hasT,
    x.hasF || y.hasF, x.hasB && y.hasB⟩

def negT (x : Sixteen3) : Sixteen3 :=
  ⟨x.hasN, x.hasF, x.hasT, x.hasB⟩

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

/-! ## Re-entry, split/fuse, and information walk -/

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

/-! ## Finite examples and proof patterns -/

def stage : Nat → Sixteen3
  | 0 => void
  | 1 => onlyN
  | 2 => state true true false false
  | 3 => state true true true false
  | _ => total

def missingCoordinates (x : Sixteen3) : Nat :=
  (if x.hasN then 0 else 1) + (if x.hasT then 0 else 1) +
  (if x.hasF then 0 else 1) + (if x.hasB then 0 else 1)

theorem wind_stage_three : wind (stage 3) = total := rfl

theorem wind_four_void : wind (wind (wind (wind void))) = total := by
  decide

theorem missing_coordinates_le_four (x : Sixteen3) : missingCoordinates x ≤ 4 := by
  rcases x with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> decide

theorem wind_four_from_any (x : Sixteen3) :
    wind (wind (wind (wind x))) = total :=
  wind_four_to_total x

/-! ### A restricted family of operators -/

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

/-! ## Append-only winding state -/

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

theorem one_winding_cycle (n : Nat) :
    windingRun 4 ⟨.p00, n⟩ = ⟨.p00, n + 1⟩ := rfl

/-! ## Frames and append-only histories -/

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
    ProcessLe p (advance p) := by
  constructor
  · exact wind_information_monotone p.carrier
  · exact prefix_append_one p.history (unfoldFrame p.winding.phase p.carrier)

theorem advance_history (p : ProcessState) :
    (advance p).history = p.history ++ [unfoldFrame p.winding.phase p.carrier] := rfl

theorem advance_winding (p : ProcessState) :
    (advance p).winding = windingStep p.winding := rfl

theorem advance_carrier_at_total (p : ProcessState)
    (h : p.carrier = total) : (advance p).carrier = total := by
  rw [advance, h]
  rfl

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
  have hl : (p.history ++ [unfoldFrame p.winding.phase p.carrier]).length =
      p.history.length := by
    calc
      (p.history ++ [unfoldFrame p.winding.phase p.carrier]).length =
          (advance p).history.length := rfl
      _ = p.history.length := congrArg List.length hh
  have hl' : p.history.length + 1 = p.history.length := by
    calc
      p.history.length + 1 =
          (p.history ++ [unfoldFrame p.winding.phase p.carrier]).length :=
        (list_length_append_one p.history
          (unfoldFrame p.winding.phase p.carrier)).symm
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

theorem run_four_total_records_winding (history : List Frame) :
    (run 4 ⟨total, ⟨.p00, 0⟩, history⟩).history =
      (((history ++ [unfoldFrame .p00 total]) ++ [unfoldFrame .p10 total]) ++
        [unfoldFrame .p01 total]) ++ [unfoldFrame .p11 total] := rfl

theorem run_step_strict (n : Nat) (p : ProcessState) :
    run (n + 1) p ≠ run n p := advance_ne_self (run n p)

theorem run_step_information (n : Nat) (p : ProcessState) :
    ProcessLe (run n p) (run (n + 1) p) :=
  advance_preserves_information (run n p)

theorem run_history_length (n : Nat) (p : ProcessState) :
    (run n p).history.length = p.history.length + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (advance (run n p)).history.length = p.history.length + (n + 1)
      calc
        (advance (run n p)).history.length = (run n p).history.length + 1 :=
          list_length_append_one _ _
        _ = (p.history.length + n) + 1 :=
          congrArg (fun m => m + 1) ih
        _ = p.history.length + (n + 1) := rfl

theorem run_four_carrier_total (p : ProcessState) :
    (run 4 p).carrier = total := by
  change wind (wind (wind (wind p.carrier))) = total
  exact wind_four_to_total p.carrier

theorem run_from_total_carrier (n : Nat) (history : List Frame) :
    (run n ⟨total, ⟨.p00, 0⟩, history⟩).carrier = total := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (advance (run n ⟨total, ⟨.p00, 0⟩, history⟩)).carrier = total
      exact advance_carrier_at_total _ ih

theorem run_from_total_history_length (n : Nat) (history : List Frame) :
    (run n ⟨total, ⟨.p00, 0⟩, history⟩).history.length = history.length + n :=
  run_history_length n ⟨total, ⟨.p00, 0⟩, history⟩

theorem total_is_not_terminal (history : List Frame) :
    advance ⟨total, ⟨.p00, 0⟩, history⟩ ≠ ⟨total, ⟨.p00, 0⟩, history⟩ :=
  advance_ne_self ⟨total, ⟨.p00, 0⟩, history⟩

def start : ProcessState := ⟨void, ⟨.p00, 0⟩, []⟩

theorem example_reaches_total : (run 4 start).carrier = total :=
  run_four_carrier_total start

theorem example_completes_winding : (run 4 start).winding = ⟨.p00, 1⟩ :=
  run_four_starts_new_winding start rfl

theorem example_records_four_frames : (run 4 start).history.length = 4 := by
  rw [run_history_length]
  rfl

theorem example_process_steps_are_strict (n : Nat) :
    run (n + 1) start ≠ run n start := run_step_strict n start

end PrimaLogicaAppendOnlyTemplate

/-! ============================================================================
    UNIFIED COMPLEXITY & DUAL-FRAME MODULE (`Imscribing.Complexity.PvsNP`)
    ============================================================================ -/

namespace Imscribing.Complexity.PvsNP

open PrimaLogicaAppendOnlyTemplate

/-! ## Part 1: Extended `Sixteen3` Monotonicity & Arithmetic Helpers -/

theorem void_leI (x : Sixteen3) : leI void x = true := by
  rcases x with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem leI_ofBool_bothTF (b : Bool) : leI (ofBool b) bothTF = true := by
  cases b <;> rfl

private theorem bool_and_left {a b : Bool} (h : (a && b) = true) : a = true := by
  cases a; cases h; rfl

private theorem bool_and_right {a b : Bool} (h : (a && b) = true) : b = true := by
  cases a; cases h; exact h

private theorem leI_unpack {x y : Sixteen3} (h : leI x y = true) :
    (!x.hasN || y.hasN) = true ∧ (!x.hasT || y.hasT) = true ∧
    (!x.hasF || y.hasF) = true ∧ (!x.hasB || y.hasB) = true := by
  unfold leI at h
  exact ⟨bool_and_left (bool_and_left (bool_and_left h)),
         bool_and_right (bool_and_left (bool_and_left h)),
         bool_and_right (bool_and_left h),
         bool_and_right h⟩

private theorem leI_pack {x y : Sixteen3}
    (hN : (!x.hasN || y.hasN) = true) (hT : (!x.hasT || y.hasT) = true)
    (hF : (!x.hasF || y.hasF) = true) (hB : (!x.hasB || y.hasB) = true) :
    leI x y = true := by
  unfold leI; rw [hN, hT, hF, hB]; rfl

private theorem bool_imp_and {a a' b b' : Bool}
    (ha : (!a || a') = true) (hb : (!b || b') = true) :
    (!(a && b) || (a' && b')) = true := by
  cases a <;> cases a' <;> (try cases ha) <;>
  cases b <;> cases b' <;> (try cases hb) <;> rfl

private theorem bool_imp_or {a a' b b' : Bool}
    (ha : (!a || a') = true) (hb : (!b || b') = true) :
    (!(a || b) || (a' || b')) = true := by
  cases a <;> cases a' <;> (try cases ha) <;>
  cases b <;> cases b' <;> (try cases hb) <;> rfl

theorem joinT_monotone_i (x x' y y' : Sixteen3)
    (hx : leI x x' = true) (hy : leI y y' = true) :
    leI (joinT x y) (joinT x' y') = true := by
  rcases leI_unpack hx with ⟨hxN, hxT, hxF, hxB⟩
  rcases leI_unpack hy with ⟨hyN, hyT, hyF, hyB⟩
  exact leI_pack (bool_imp_and hxN hyN) (bool_imp_or hxT hyT)
                 (bool_imp_and hxF hyF) (bool_imp_or hxB hyB)

theorem meetT_monotone_i (x x' y y' : Sixteen3)
    (hx : leI x x' = true) (hy : leI y y' = true) :
    leI (meetT x y) (meetT x' y') = true := by
  rcases leI_unpack hx with ⟨hxN, hxT, hxF, hxB⟩
  rcases leI_unpack hy with ⟨hyN, hyT, hyF, hyB⟩
  exact leI_pack (bool_imp_or hxN hyN) (bool_imp_and hxT hyT)
                 (bool_imp_or hxF hyF) (bool_imp_and hxB hyB)

theorem negT_monotone_i (x x' : Sixteen3) (hx : leI x x' = true) :
    leI (negT x) (negT x') = true := by
  rcases leI_unpack hx with ⟨hxN, hxT, hxF, hxB⟩
  exact leI_pack hxN hxF hxT hxB

theorem leI_onlyF_onlyT_eq_void (z : Sixteen3)
    (hF : leI z onlyF = true) (hT : leI z onlyT = true) : z = void := by
  rcases z with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> cases hF <;> cases hT <;> rfl

theorem onlyF_onlyT_leI_bothTF (z : Sixteen3)
    (hF : leI onlyF z = true) (hT : leI onlyT z = true) : leI bothTF z = true := by
  rcases z with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> cases hF <;> cases hT <;> rfl

private theorem bool_eq_of_true_iff {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact h.mpr rfl
  · exact (h.mp rfl).symm
  · rfl

private theorem sub_one_lt_of_lt_succ {i n : Nat} (h0 : i ≠ 0) (hi : i < n + 1) : i - 1 < n :=
  Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero h0) (Nat.add_comm n 1 ▸ hi)

private theorem int_add_neg_self (a : Int) : a + -a = 0 := by
  rw [← Int.sub_eq_add_neg, Int.sub_self]

private theorem int_neg_add_self (a : Int) : -a + a = 0 := by
  rw [Int.add_comm, int_add_neg_self]

private theorem int_eq_of_sub_eq_zero {a b : Int} (h : a - b = 0) : a = b := by
  calc a = a + (b + -b) := by rw [int_add_neg_self, Int.add_zero]
       _ = (a + -b) + b := by rw [Int.add_comm b (-b), ← Int.add_assoc]
       _ = (a - b) + b  := by rw [← Int.sub_eq_add_neg]
       _ = 0 + b        := by rw [h]
       _ = b            := Int.zero_add b

private theorem nat_one_le_pow (a k : Nat) (ha : 1 ≤ a) : 1 ≤ a ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le Nat.zero_lt_one ha))

private theorem nat_pow_le_pow_exp (a k₁ k₂ : Nat) (ha : 1 ≤ a) (hk : k₁ ≤ k₂) :
    a ^ k₁ ≤ a ^ k₂ := by
  induction hk with
  | refl => exact Nat.le_refl _
  | @step k₂ _ ih =>
    rw [Nat.pow_succ]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le Nat.zero_lt_one ha))

private theorem nat_pow_mono_base {a b : Nat} (k : Nat) (h : a ≤ b) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

private theorem nat_mul_pow (a b k : Nat) : (a * b) ^ k = a ^ k * b ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, ih]
    rw [Nat.mul_assoc (a ^ k), Nat.mul_left_comm (b ^ k) a b, ← Nat.mul_assoc (a ^ k)]

private theorem nat_pow_mul (a k m : Nat) : (a ^ k) ^ m = a ^ (k * m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.pow_succ, ih, Nat.mul_succ, Nat.pow_add]

def sumFin {α : Type} (add : α → α → α) (zero : α) : (n : Nat) → (Fin n → α) → α
  | 0, _     => zero
  | n + 1, f => add (sumFin add zero n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                    (f ⟨n, Nat.lt_succ_self n⟩)

def prodFin : (m : Nat) → (Fin m → Int) → Int
  | 0, _     => 1
  | m + 1, f => prodFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) * f ⟨m, Nat.lt_succ_self m⟩

private theorem sumFin_congr {α : Type} (add : α → α → α) (zero : α)
    (n : Nat) {f g : Fin n → α} (h : ∀ i, f i = g i) :
    sumFin add zero n f = sumFin add zero n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨n, Nat.lt_succ_self n⟩]

private theorem prodFin_congr (m : Nat) {f g : Fin m → Int} (h : ∀ i, f i = g i) :
    prodFin m f = prodFin m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [prodFin]
    rw [ih (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]

private theorem sumFin_int_add (n : Nat) (f g : Fin n → Int) :
    sumFin (· + ·) 0 n (fun i => f i + g i) =
    sumFin (· + ·) 0 n f + sumFin (· + ·) 0 n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)]
    rw [Int.add_assoc, Int.add_left_comm (sumFin (· + ·) 0 n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        ← Int.add_assoc]

private theorem sumFin_int_smul (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFin (· + ·) 0 n (fun i => c * f i) = c * sumFin (· + ·) 0 n f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Int.mul_add]

private theorem sumFin_int_zero (n : Nat) :
    sumFin (· + ·) 0 n (fun _ => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin]; rw [ih, Int.zero_add]

private theorem sumFin_int_single (n : Nat) (b : Fin n) (v : Int) :
    sumFin (· + ·) 0 n (fun i => if i = b then v else 0) = v := by
  induction n with
  | zero => exact b.elim0
  | succ n ih =>
    simp only [sumFin]
    by_cases hb : b.val = n
    · have hb' : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = b := Fin.ext hb.symm
      have hzero : sumFin (· + ·) 0 n
          (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = b then v else 0) = 0 := by
        rw [sumFin_congr (· + ·) 0 n
          (f := fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = b then v else 0)
          (g := fun _ => (0 : Int)) (fun i => by
          have hne : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ b := fun heq => by
            have hv := congrArg Fin.val heq
            rw [hb] at hv
            exact Nat.ne_of_lt i.isLt hv
          dsimp only; rw [if_neg hne])]
        exact sumFin_int_zero n
      rw [hzero, Int.zero_add, if_pos hb']
    · have hlt : b.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ b.isLt) hb
      let b₀ : Fin n := ⟨b.val, hlt⟩
      have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ b :=
        fun heq => hb (congrArg Fin.val heq).symm
      have hfront : sumFin (· + ·) 0 n
          (fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = b then v else 0) =
          sumFin (· + ·) 0 n (fun i : Fin n => if i = b₀ then v else 0) :=
        sumFin_congr (· + ·) 0 n
          (f := fun i => if (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = b then v else 0)
          (g := fun i : Fin n => if i = b₀ then v else 0) (fun i => by
          by_cases hi : i = b₀
          · have heq : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) = b :=
              Fin.ext (congrArg Fin.val hi : i.val = b₀.val)
            dsimp only; rw [if_pos heq, if_pos hi]
          · have hne' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (n + 1)) ≠ b := fun heq => by
              have hv := congrArg Fin.val heq
              exact hi (Fin.ext hv)
            dsimp only; rw [if_neg hne', if_neg hi])
      rw [hfront, ih b₀, if_neg hne, Int.add_zero]

private theorem sumFin_nonneg {k : Nat} (f : Fin k → Int) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin (· + ·) 0 k f := by
  induction k with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    exact Int.add_le_add (ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _))
      (hf ⟨k, Nat.lt_succ_self k⟩)

private theorem sumFin_zero_or_one_exists {k : Nat} (f : Fin k → Int)
    (hf : ∀ i, f i = 0 ∨ f i = 1) (hpos : 0 < sumFin (· + ·) 0 k f) :
    ∃ i : Fin k, f i = 1 := by
  induction k with
  | zero => simp [sumFin] at hpos
  | succ k ih =>
    rcases hf ⟨k, Nat.lt_succ_self k⟩ with h0 | h1
    · simp only [sumFin, h0, Int.add_zero] at hpos
      rcases ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _) hpos with ⟨i, hi⟩
      exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
    · exact ⟨⟨k, Nat.lt_succ_self k⟩, h1⟩

private theorem sumFin_nonneg_ge_one {k : Nat} (f : Fin k → Int)
    (hnn : ∀ i, 0 ≤ f i) (a : Fin k) (ha : f a = 1) :
    1 ≤ sumFin (· + ·) 0 k f := by
  induction k with
  | zero => exact a.elim0
  | succ k ih =>
    simp only [sumFin]
    by_cases hk : a.val = k
    · have ha' : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = a := Fin.ext hk.symm
      rw [ha', ha]
      exact Int.add_le_add (sumFin_nonneg _ (fun i => hnn _)) (Int.le_refl 1)
    · have hlt : a.val < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.isLt) hk
      exact Int.add_le_add
        (ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hnn _) ⟨a.val, hlt⟩ ha)
        (hnn ⟨k, Nat.lt_succ_self k⟩)

/-! ## Part 2: 12-Coordinate Imscription Crystal & `theGrammar` -/

inductive Dim           | point | surjective | rankEscalation | holographic deriving DecidableEq, Repr
inductive Boundary      | branch | cont | moatCross | irreducible | holobound deriving DecidableEq, Repr
inductive Coupling      | up | functor | adjoint | lrDual deriving DecidableEq, Repr
inductive Parity        | noSym | superposition | moatParity | fix | pmZ2 deriving DecidableEq, Repr
inductive Commutator    | det | mixed | bridgeComm deriving DecidableEq, Repr
inductive Kinetics      | fast | noisy | gateOpen | infiniteExt | mbl deriving DecidableEq, Repr
inductive Granularity   | strict | bridgeExist | properSub deriving DecidableEq, Repr
inductive Broadcast     | andOp | orOp | seqax | broadcast deriving DecidableEq, Repr
inductive Criticality   | subcritical | monad | complex | nonHermEP | chaotic deriving DecidableEq, Repr
inductive Chirality     | periodic | s2 | tempd2 | infiniteStitch deriving DecidableEq, Repr
inductive Stoichiometry | oneToOne | same | moatBridge deriving DecidableEq, Repr
inductive Winding       | w0 | wZ2 | zwind | braid deriving DecidableEq, Repr

def Dim.idx : Dim → Nat | .point => 0 | .surjective => 1 | .rankEscalation => 2 | .holographic => 3
def Boundary.idx : Boundary → Nat | .branch => 0 | .cont => 1 | .moatCross => 2 | .irreducible => 3 | .holobound => 4
def Coupling.idx : Coupling → Nat | .up => 0 | .functor => 1 | .adjoint => 2 | .lrDual => 3
def Parity.idx : Parity → Nat | .noSym => 0 | .superposition => 1 | .moatParity => 2 | .fix => 3 | .pmZ2 => 4
def Commutator.idx : Commutator → Nat | .det => 0 | .mixed => 1 | .bridgeComm => 2
def Kinetics.idx : Kinetics → Nat | .fast => 0 | .noisy => 1 | .gateOpen => 2 | .infiniteExt => 3 | .mbl => 4
def Granularity.idx : Granularity → Nat | .strict => 0 | .bridgeExist => 1 | .properSub => 2
def Broadcast.idx : Broadcast → Nat | .andOp => 0 | .orOp => 1 | .seqax => 2 | .broadcast => 3
def Criticality.idx : Criticality → Nat | .subcritical => 0 | .monad => 1 | .complex => 2 | .nonHermEP => 3 | .chaotic => 4
def Chirality.idx : Chirality → Nat | .periodic => 0 | .s2 => 1 | .tempd2 => 2 | .infiniteStitch => 3
def Stoichiometry.idx : Stoichiometry → Nat | .oneToOne => 0 | .same => 1 | .moatBridge => 2
def Winding.idx : Winding → Nat | .w0 => 0 | .wZ2 => 1 | .zwind => 2 | .braid => 3

structure Imscription where
  dim  : Dim
  bnd  : Boundary
  cpl  : Coupling
  par  : Parity
  comm : Commutator
  kin  : Kinetics
  gran : Granularity
  brd  : Broadcast
  crit : Criticality
  chir : Chirality
  stoi : Stoichiometry
  wind : Winding
  deriving DecidableEq, Repr

def crystalAddress (x : Imscription) : Nat :=
  let i3 := 9 * x.comm.idx + 3 * x.gran.idx + x.stoi.idx
  let i4 := 256 * x.dim.idx + 64 * x.cpl.idx + 16 * x.brd.idx + 4 * x.chir.idx + x.wind.idx
  let i5 := 125 * x.bnd.idx + 25 * x.par.idx + 5 * x.kin.idx + x.crit.idx
  i3 + 27 * i4 + 27 * 1024 * i5

private def maxBy {α : Type} (f : α → Nat) (a b : α) : α := if f a ≥ f b then a else b
private def minBy {α : Type} (f : α → Nat) (a b : α) : α := if f a ≤ f b then a else b

def tensorProduct (a b : Imscription) : Imscription :=
  { dim  := maxBy Dim.idx a.dim b.dim
    bnd  := maxBy Boundary.idx a.bnd b.bnd
    cpl  := maxBy Coupling.idx a.cpl b.cpl
    par  := minBy Parity.idx a.par b.par
    comm := minBy Commutator.idx a.comm b.comm
    kin  := maxBy Kinetics.idx a.kin b.kin
    gran := maxBy Granularity.idx a.gran b.gran
    brd  := maxBy Broadcast.idx a.brd b.brd
    crit := maxBy Criticality.idx a.crit b.crit
    chir := maxBy Chirality.idx a.chir b.chir
    stoi := maxBy Stoichiometry.idx a.stoi b.stoi
    wind := maxBy Winding.idx a.wind b.wind }

def theGrammar : Imscription :=
  ⟨.rankEscalation, .cont, .functor, .pmZ2, .bridgeComm, .gateOpen,
   .bridgeExist, .seqax, .monad, .infiniteStitch, .oneToOne, .zwind⟩

def imscP : Imscription :=
  ⟨.rankEscalation, .cont, .functor, .fix, .bridgeComm, .fast,
   .strict, .seqax, .subcritical, .periodic, .oneToOne, .w0⟩

def imscNP : Imscription :=
  ⟨.surjective, .branch, .functor, .superposition, .bridgeComm, .gateOpen,
   .properSub, .andOp, .monad, .tempd2, .moatBridge, .zwind⟩

theorem grammar_self_reentry : tensorProduct theGrammar theGrammar = theGrammar := rfl
theorem addr_grammar : crystalAddress theGrammar = 6541743 := rfl
theorem addr_P : crystalAddress imscP = 5546034 := rfl
theorem addr_NP : crystalAddress imscNP = 1004264 := rfl

/-! ## Part 3: Boolean Circuits, 3-SAT, and `Sixteen3` Superposition Trap -/

inductive GateRef (n m : Nat) where
  | inp  (i : Fin n)
  | wire (j : Fin m)
  deriving DecidableEq, Repr

inductive GateOp (n m : Nat) where
  | const (b : Bool)
  | not   (g : GateRef n m)
  | and   (g₁ g₂ : GateRef n m)
  | or    (g₁ g₂ : GateRef n m)
  deriving DecidableEq, Repr

inductive Circuit (n : Nat) : Nat → Type where
  | empty : Circuit n 0
  | push  : {m : Nat} → Circuit n m → GateOp n m → Circuit n (m + 1)

structure BoolCircuit (n : Nat) where
  size  : Nat
  gates : Circuit n size
  out   : GateRef n size

def evalRef {α : Type} {n m : Nat} (x : Fin n → α) (w : Fin m → α) : GateRef n m → α
  | .inp i  => x i
  | .wire j => w j

def evalGateOp {n m : Nat} (x : Fin n → Bool) (w : Fin m → Bool) : GateOp n m → Bool
  | .const b   => b
  | .not g     => !(evalRef x w g)
  | .and g₁ g₂ => (evalRef x w g₁) && (evalRef x w g₂)
  | .or g₁ g₂  => (evalRef x w g₁) || (evalRef x w g₂)

def evalWires {n : Nat} : {m : Nat} → Circuit n m → (Fin n → Bool) → Fin m → Bool
  | 0, .empty, _ => fun j => j.elim0
  | m + 1, .push C op, x =>
    let w := evalWires C x
    let v := evalGateOp x w op
    fun j => if h : j.val < m then w ⟨j.val, h⟩ else v

def evalBoolCircuit {n : Nat} (C : BoolCircuit n) (x : Fin n → Bool) : Bool :=
  evalRef x (evalWires C.gates x) C.out

private theorem evalRef_congr {α : Type} {n m : Nat}
    {x₁ x₂ : Fin n → α} {w₁ w₂ : Fin m → α}
    (hx : ∀ i, x₁ i = x₂ i) (hw : ∀ j, w₁ j = w₂ j) (r : GateRef n m) :
    evalRef x₁ w₁ r = evalRef x₂ w₂ r := by
  cases r with
  | inp i  => exact hx i
  | wire j => exact hw j

private theorem evalGateOp_congr {n m : Nat}
    {x₁ x₂ : Fin n → Bool} {w₁ w₂ : Fin m → Bool}
    (hx : ∀ i, x₁ i = x₂ i) (hw : ∀ j, w₁ j = w₂ j) (op : GateOp n m) :
    evalGateOp x₁ w₁ op = evalGateOp x₂ w₂ op := by
  cases op with
  | const _ => rfl
  | not g => simp only [evalGateOp]; rw [evalRef_congr hx hw g]
  | and g₁ g₂ => simp only [evalGateOp]; rw [evalRef_congr hx hw g₁, evalRef_congr hx hw g₂]
  | or g₁ g₂ => simp only [evalGateOp]; rw [evalRef_congr hx hw g₁, evalRef_congr hx hw g₂]

private theorem evalWires_congr {n : Nat} : {m : Nat} → (C : Circuit n m) →
    {x₁ x₂ : Fin n → Bool} → (∀ i, x₁ i = x₂ i) → ∀ j : Fin m, evalWires C x₁ j = evalWires C x₂ j
  | 0, .empty, _, _, _, j => j.elim0
  | m + 1, .push C op, x₁, x₂, hx, j => by
    simp only [evalWires]
    by_cases h : j.val < m
    · rw [dif_pos h, dif_pos h]; exact evalWires_congr C hx _
    · rw [dif_neg h, dif_neg h]; exact evalGateOp_congr hx (evalWires_congr C hx) op

theorem evalBoolCircuit_congr {n : Nat} (C : BoolCircuit n) {x₁ x₂ : Fin n → Bool}
    (hx : ∀ i, x₁ i = x₂ i) : evalBoolCircuit C x₁ = evalBoolCircuit C x₂ :=
  evalRef_congr hx (evalWires_congr C.gates hx) C.out

def evalGateOp16 {n m : Nat} (x : Fin n → Sixteen3) (w : Fin m → Sixteen3) :
    GateOp n m → Sixteen3
  | .const b   => ofBool b
  | .not g     => negT (evalRef x w g)
  | .and g₁ g₂ => meetT (evalRef x w g₁) (evalRef x w g₂)
  | .or g₁ g₂  => joinT (evalRef x w g₁) (evalRef x w g₂)

def evalWires16 {n : Nat} : {m : Nat} → Circuit n m → (Fin n → Sixteen3) → Fin m → Sixteen3
  | 0, .empty, _ => fun j => j.elim0
  | m + 1, .push C op, x =>
    let w := evalWires16 C x
    let v := evalGateOp16 x w op
    fun j => if h : j.val < m then w ⟨j.val, h⟩ else v

def evalBoolCircuit16 {n : Nat} (C : BoolCircuit n) (x : Fin n → Sixteen3) : Sixteen3 :=
  evalRef x (evalWires16 C.gates x) C.out

private theorem evalRef_ofBool {n m : Nat} (x : Fin n → Bool) (x16 : Fin n → Sixteen3)
    (w : Fin m → Bool) (w16 : Fin m → Sixteen3)
    (hx : ∀ i, x16 i = ofBool (x i)) (hw : ∀ j, w16 j = ofBool (w j))
    (g : GateRef n m) : evalRef x16 w16 g = ofBool (evalRef x w g) := by
  cases g with
  | inp i  => exact hx i
  | wire j => exact hw j

theorem evalWires16_classical {n m : Nat} (C : Circuit n m)
    (x : Fin n → Bool) (x16 : Fin n → Sixteen3) (hx : ∀ i, x16 i = ofBool (x i)) :
    ∀ j : Fin m, evalWires16 C x16 j = ofBool (evalWires C x j) := by
  induction C with
  | empty => intro j; exact j.elim0
  | @push m C op ih =>
    intro j
    simp only [evalWires16, evalWires]
    by_cases h : j.val < m
    · rw [dif_pos h, dif_pos h]; exact ih _
    · rw [dif_neg h, dif_neg h]
      cases op with
      | const _ => rfl
      | not g =>
        simp only [evalGateOp16, evalGateOp]
        rw [evalRef_ofBool x x16 (evalWires C x) (evalWires16 C x16) hx ih g]
        cases evalRef x (evalWires C x) g <;> rfl
      | and g₁ g₂ =>
        simp only [evalGateOp16, evalGateOp]
        rw [evalRef_ofBool x x16 (evalWires C x) (evalWires16 C x16) hx ih g₁,
            evalRef_ofBool x x16 (evalWires C x) (evalWires16 C x16) hx ih g₂]
        cases evalRef x (evalWires C x) g₁ <;> cases evalRef x (evalWires C x) g₂ <;> rfl
      | or g₁ g₂ =>
        simp only [evalGateOp16, evalGateOp]
        rw [evalRef_ofBool x x16 (evalWires C x) (evalWires16 C x16) hx ih g₁,
            evalRef_ofBool x x16 (evalWires C x) (evalWires16 C x16) hx ih g₂]
        cases evalRef x (evalWires C x) g₁ <;> cases evalRef x (evalWires C x) g₂ <;> rfl

theorem evalBoolCircuit16_classical {n : Nat} (C : BoolCircuit n) (x : Fin n → Bool) :
    evalBoolCircuit16 C (fun i => ofBool (x i)) = ofBool (evalBoolCircuit C x) :=
  evalRef_ofBool x (fun i => ofBool (x i)) (evalWires C.gates x)
    (evalWires16 C.gates (fun i => ofBool (x i))) (fun _ => rfl)
    (evalWires16_classical C.gates x _ (fun _ => rfl)) C.out

private theorem evalRef_monotone_i {n m : Nat}
    (x y : Fin n → Sixteen3) (wx wy : Fin m → Sixteen3)
    (hx : ∀ i, leI (x i) (y i) = true) (hw : ∀ j, leI (wx j) (wy j) = true)
    (g : GateRef n m) : leI (evalRef x wx g) (evalRef y wy g) = true := by
  cases g with
  | inp i  => exact hx i
  | wire j => exact hw j

theorem evalWires16_monotone_i {n m : Nat} (C : Circuit n m) (x y : Fin n → Sixteen3)
    (hx : ∀ i, leI (x i) (y i) = true) :
    ∀ j : Fin m, leI (evalWires16 C x j) (evalWires16 C y j) = true := by
  induction C with
  | empty => intro j; exact j.elim0
  | @push m C op ih =>
    intro j
    simp only [evalWires16]
    by_cases h : j.val < m
    · rw [dif_pos h, dif_pos h]; exact ih _
    · rw [dif_neg h, dif_neg h]
      cases op with
      | const _ => exact leI_refl _
      | not g => exact negT_monotone_i _ _ (evalRef_monotone_i x y _ _ hx ih g)
      | and g₁ g₂ =>
        exact meetT_monotone_i _ _ _ _
          (evalRef_monotone_i x y _ _ hx ih g₁) (evalRef_monotone_i x y _ _ hx ih g₂)
      | or g₁ g₂ =>
        exact joinT_monotone_i _ _ _ _
          (evalRef_monotone_i x y _ _ hx ih g₁) (evalRef_monotone_i x y _ _ hx ih g₂)

theorem evalBoolCircuit16_monotone_i {n : Nat} (C : BoolCircuit n) (x y : Fin n → Sixteen3)
    (hx : ∀ i, leI (x i) (y i) = true) :
    leI (evalBoolCircuit16 C x) (evalBoolCircuit16 C y) = true :=
  evalRef_monotone_i x y (evalWires16 C.gates x) (evalWires16 C.gates y)
    hx (evalWires16_monotone_i C.gates x y hx) C.out

theorem nonconst_eval16_void {n : Nat} (C : BoolCircuit n) (x₀ x₁ : Fin n → Bool)
    (h₀ : evalBoolCircuit C x₀ = false) (h₁ : evalBoolCircuit C x₁ = true) :
    evalBoolCircuit16 C (fun _ => void) = void := by
  have hle₀ := evalBoolCircuit16_monotone_i C (fun _ => void)
    (fun i => ofBool (x₀ i)) (fun _ => void_leI _)
  have hle₁ := evalBoolCircuit16_monotone_i C (fun _ => void)
    (fun i => ofBool (x₁ i)) (fun _ => void_leI _)
  rw [evalBoolCircuit16_classical, h₀] at hle₀
  rw [evalBoolCircuit16_classical, h₁] at hle₁
  exact leI_onlyF_onlyT_eq_void _ hle₀ hle₁

theorem nonconst_eval16_bothTF {n : Nat} (C : BoolCircuit n) (x₀ x₁ : Fin n → Bool)
    (h₀ : evalBoolCircuit C x₀ = false) (h₁ : evalBoolCircuit C x₁ = true) :
    leI bothTF (evalBoolCircuit16 C (fun _ => bothTF)) = true := by
  have hle₀ := evalBoolCircuit16_monotone_i C (fun i => ofBool (x₀ i))
    (fun _ => bothTF) (fun i => leI_ofBool_bothTF (x₀ i))
  have hle₁ := evalBoolCircuit16_monotone_i C (fun i => ofBool (x₁ i))
    (fun _ => bothTF) (fun i => leI_ofBool_bothTF (x₁ i))
  rw [evalBoolCircuit16_classical, h₀] at hle₀
  rw [evalBoolCircuit16_classical, h₁] at hle₁
  exact onlyF_onlyT_leI_bothTF _ hle₀ hle₁

structure Literal (n : Nat) where
  var : Fin n
  pos : Bool
  deriving DecidableEq, Repr

structure Clause3 (n : Nat) where
  l₁ : Literal n
  l₂ : Literal n
  l₃ : Literal n
  deriving DecidableEq, Repr

def allFin : (m : Nat) → (Fin m → Bool) → Bool
  | 0, _     => true
  | m + 1, f => allFin m (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) && f ⟨m, Nat.lt_succ_self m⟩

def evalLit {n : Nat} (w : Fin n → Bool) (l : Literal n) : Bool :=
  if l.pos then w l.var else !(w l.var)

def evalClause3 {n : Nat} (w : Fin n → Bool) (c : Clause3 n) : Bool :=
  evalLit w c.l₁ || evalLit w c.l₂ || evalLit w c.l₃

def evalCNF3 {n m : Nat} (φ : Fin m → Clause3 n) (w : Fin n → Bool) : Bool :=
  allFin m (fun i => evalClause3 w (φ i))

def IsSatisfiable3 (n m : Nat) (φ : Fin m → Clause3 n) : Prop :=
  ∃ w : Fin n → Bool, evalCNF3 φ w = true

def encodeCNF3 (n m : Nat) (φ : Fin m → Clause3 n) : Fin (m * (3 * (n + 1))) → Bool := fun k =>
  let strideC := 3 * (n + 1)
  let cIdx := k.val / strideC
  let rem  := k.val % strideC
  let lIdx := rem / (n + 1)
  let bit  := rem % (n + 1)
  if hc : cIdx < m then
    let c := φ ⟨cIdx, hc⟩
    let l := if lIdx = 0 then c.l₁ else if lIdx = 1 then c.l₂ else c.l₃
    if bit < n then decide (bit = l.var.val) else l.pos
  else false

def DecidesSAT3 (n m : Nat) (C : BoolCircuit (m * (3 * (n + 1)))) : Prop :=
  ∀ φ : Fin m → Clause3 n,
    evalBoolCircuit C (encodeCNF3 n m φ) = true ↔ IsSatisfiable3 n m φ

def SAT3_NotIn_P_poly : Prop :=
  ¬ ∃ (c k : Nat), ∀ (n m : Nat), 1 ≤ n → 2 ≤ m →
    ∃ C : BoolCircuit (m * (3 * (n + 1))),
      C.size ≤ c * (n + m) ^ k + c ∧ DecidesSAT3 n m C

private theorem allFin_eq_true_of {m : Nat} (f : Fin m → Bool)
    (h : ∀ i : Fin m, f i = true) : allFin m f = true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [allFin]
    rw [ih _ (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), h ⟨m, Nat.lt_succ_self m⟩]
    rfl

private theorem allFin_eq_false_of {m : Nat} (f : Fin m → Bool)
    (i : Fin m) (hi : f i = false) : allFin m f = false := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    simp only [allFin]
    by_cases hm : i.val = m
    · have h : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = i := Fin.ext hm.symm
      rw [h, hi, Bool.and_false]
    · have hlt : i.val < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hm
      rw [ih _ ⟨i.val, hlt⟩ hi, Bool.false_and]

private theorem allFin_true_iff {K : Nat} (f : Fin K → Bool) :
    allFin K f = true ↔ ∀ i : Fin K, f i = true := by
  constructor
  · intro h i
    cases hfi : f i
    · have hf := allFin_eq_false_of f i hfi
      rw [h] at hf; cases hf
    · rfl
  · exact allFin_eq_true_of f

theorem sat3_decider_superposition_trap (n m : Nat) (hn : 1 ≤ n) (hm : 2 ≤ m)
    (C : BoolCircuit (m * (3 * (n + 1)))) (hC : DecidesSAT3 n m C) :
    evalBoolCircuit16 C (fun _ => void) = void ∧
    leI bothTF (evalBoolCircuit16 C (fun _ => bothTF)) = true := by
  let litPos : Literal n := ⟨⟨0, hn⟩, true⟩
  let litNeg : Literal n := ⟨⟨0, hn⟩, false⟩
  let cPos : Clause3 n := ⟨litPos, litPos, litPos⟩
  let cNeg : Clause3 n := ⟨litNeg, litNeg, litNeg⟩
  let φ₁ : Fin m → Clause3 n := fun _ => cPos
  let φ₀ : Fin m → Clause3 n := fun i => if i.val = 0 then cPos else cNeg
  have hsat₁ : IsSatisfiable3 n m φ₁ :=
    ⟨fun _ => true, allFin_eq_true_of _ (fun _ => rfl)⟩
  have hunsat₀ : ¬ IsSatisfiable3 n m φ₀ := by
    intro ⟨w, hw⟩
    have h0 : evalClause3 w (φ₀ ⟨0, Nat.lt_of_lt_of_le (by decide) hm⟩) = w ⟨0, hn⟩ := by
      simp [φ₀, cPos, evalClause3, evalLit, litPos]
    have h1 : evalClause3 w (φ₀ ⟨1, hm⟩) = !(w ⟨0, hn⟩) := by
      simp [φ₀, cNeg, evalClause3, evalLit, litNeg]
    cases hb : w ⟨0, hn⟩
    · have hf := allFin_eq_false_of (fun i => evalClause3 w (φ₀ i))
        ⟨0, Nat.lt_of_lt_of_le (by decide) hm⟩ (by
          show evalClause3 w (φ₀ ⟨0, Nat.lt_of_lt_of_le (by decide) hm⟩) = false
          rw [h0, hb])
      change allFin m (fun i => evalClause3 w (φ₀ i)) = true at hw
      rw [hw] at hf; cases hf
    · have hf := allFin_eq_false_of (fun i => evalClause3 w (φ₀ i))
        ⟨1, hm⟩ (by
          show evalClause3 w (φ₀ ⟨1, hm⟩) = false
          rw [h1, hb]
          rfl)
      change allFin m (fun i => evalClause3 w (φ₀ i)) = true at hw
      rw [hw] at hf; cases hf
  have hEval₁ : evalBoolCircuit C (encodeCNF3 n m φ₁) = true := (hC φ₁).mpr hsat₁
  have hEval₀ : evalBoolCircuit C (encodeCNF3 n m φ₀) = false := by
    cases hv : evalBoolCircuit C (encodeCNF3 n m φ₀)
    · rfl
    · exact False.elim (hunsat₀ ((hC φ₀).mp hv))
  exact ⟨nonconst_eval16_void C _ _ hEval₀ hEval₁,
         nonconst_eval16_bothTF C _ _ hEval₀ hEval₁⟩

theorem sat3_void_walks_to_total (n m : Nat) (hn : 1 ≤ n) (hm : 2 ≤ m)
    (C : BoolCircuit (m * (3 * (n + 1)))) (hC : DecidesSAT3 n m C) :
    (run 4 ⟨evalBoolCircuit16 C (fun _ => void), ⟨.p00, 0⟩, []⟩).carrier = total := by
  rw [(sat3_decider_superposition_trap n m hn hm C hC).1]
  exact example_reaches_total

/-! ## Part 4 (T1 & 7D SIC-POVM): Projector Trace Embedding & `49^k` Frame -/

def encodeAssignNat : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _     => 0
  | n + 1, w =>
    2 * encodeAssignNat n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) +
    (if w ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0)

def decodeAssignNat : (n : Nat) → Nat → (Fin n → Bool)
  | 0, _     => fun i => i.elim0
  | n + 1, a => fun i =>
    if h : i.val = 0 then (a % 2 == 1)
    else decodeAssignNat n (a / 2) ⟨i.val - 1, sub_one_lt_of_lt_succ h i.isLt⟩

theorem encodeAssignNat_congr : (n : Nat) → {w₁ w₂ : Fin n → Bool} →
    (∀ i, w₁ i = w₂ i) → encodeAssignNat n w₁ = encodeAssignNat n w₂
  | 0, _, _, _ => rfl
  | n + 1, w₁, w₂, h => by
    simp only [encodeAssignNat]
    rw [encodeAssignNat_congr n (fun i => h _), h ⟨0, Nat.zero_lt_succ n⟩]

theorem encodeAssignNat_lt (n : Nat) (w : Fin n → Bool) :
    encodeAssignNat n w < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    simp only [encodeAssignNat, Nat.pow_succ]
    have hr := ih (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    cases hw0 : w ⟨0, Nat.zero_lt_succ n⟩
    · rw [if_neg (by decide), Nat.add_zero, Nat.mul_comm (2 ^ n) 2]
      exact Nat.mul_lt_mul_of_pos_left hr (Nat.zero_lt_succ 1)
    · rw [if_pos rfl, Nat.mul_comm (2 ^ n) 2]
      have hle : encodeAssignNat n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) + 1 ≤ 2 ^ n := hr
      have hmul := Nat.mul_le_mul_left 2 hle
      rw [Nat.mul_add, Nat.mul_one] at hmul
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hmul

theorem decode_encodeAssignNat (n : Nat) (w : Fin n → Bool) (i : Fin n) :
    decodeAssignNat n (encodeAssignNat n w) i = w i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    simp only [decodeAssignNat, encodeAssignNat]
    by_cases h0 : i.val = 0
    · rw [dif_pos h0]
      have hi : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h0
      rw [hi, Nat.mul_add_mod]
      cases w ⟨0, Nat.zero_lt_succ n⟩ <;> rfl
    · rw [dif_neg h0, Nat.mul_add_div (Nat.zero_lt_succ 1)]
      have hdiv : (if w ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) / 2 = 0 := by
        cases w ⟨0, Nat.zero_lt_succ n⟩ <;> rfl
      rw [hdiv, Nat.add_zero, ih]
      exact congrArg w (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)))

def clauseDiag {n : Nat} (c : Clause3 n) (a : Fin (2 ^ n)) : Int :=
  if evalClause3 (decodeAssignNat n a.val) c then 1 else 0

def satDiag {n m : Nat} (φ : Fin m → Clause3 n) (a : Fin (2 ^ n)) : Int :=
  prodFin m (fun j => clauseDiag (φ j) a)

def satTrace (n m : Nat) (φ : Fin m → Clause3 n) : Int :=
  sumFin (· + ·) 0 (2 ^ n) (satDiag φ)

private theorem andBool_indicator (X Y : Bool) :
    (if X = true then (1 : Int) else 0) * (if Y = true then 1 else 0) =
    if (X && Y) = true then 1 else 0 := by
  cases X <;> cases Y <;> simp

private theorem satDiag_eq_indicator {n m : Nat} (φ : Fin m → Clause3 n) (a : Fin (2 ^ n)) :
    satDiag φ a = if evalCNF3 φ (decodeAssignNat n a.val) then 1 else 0 := by
  unfold satDiag evalCNF3
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [prodFin, allFin]
    rw [ih (fun j => φ ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)]
    unfold clauseDiag
    exact andBool_indicator _ _

theorem satTrace_pos_iff_IsSatisfiable3 (n m : Nat) (φ : Fin m → Clause3 n) :
    0 < satTrace n m φ ↔ IsSatisfiable3 n m φ := by
  constructor
  · intro hpos
    have h01 : ∀ a : Fin (2 ^ n), satDiag φ a = 0 ∨ satDiag φ a = 1 := fun a => by
      rw [satDiag_eq_indicator]
      cases evalCNF3 φ (decodeAssignNat n a.val)
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases sumFin_zero_or_one_exists (satDiag φ) h01 hpos with ⟨a, ha⟩
    rw [satDiag_eq_indicator] at ha
    refine ⟨decodeAssignNat n a.val, ?_⟩
    cases h : evalCNF3 φ (decodeAssignNat n a.val)
    · rw [h] at ha; cases ha
    · rfl
  · intro ⟨w, hw⟩
    let a : Fin (2 ^ n) := ⟨encodeAssignNat n w, encodeAssignNat_lt n w⟩
    have ha : satDiag φ a = 1 := by
      rw [satDiag_eq_indicator]
      have hcongr : evalCNF3 φ (decodeAssignNat n a.val) = evalCNF3 φ w := by
        unfold evalCNF3
        apply bool_eq_of_true_iff
        constructor
        · intro h
          apply allFin_eq_true_of
          intro i
          have hi := (allFin_true_iff _).mp h i
          have hde := decode_encodeAssignNat n w
          have hcl : evalClause3 (decodeAssignNat n a.val) (φ i) = evalClause3 w (φ i) := by
            simp only [evalClause3, evalLit]
            rw [hde (φ i).l₁.var, hde (φ i).l₂.var, hde (φ i).l₃.var]
          rw [← hcl]; exact hi
        · intro h
          apply allFin_eq_true_of
          intro i
          have hi := (allFin_true_iff _).mp h i
          have hde := decode_encodeAssignNat n w
          have hcl : evalClause3 (decodeAssignNat n a.val) (φ i) = evalClause3 w (φ i) := by
            simp only [evalClause3, evalLit]
            rw [hde (φ i).l₁.var, hde (φ i).l₂.var, hde (φ i).l₃.var]
          rw [hcl]; exact hi
      rw [hcongr, hw]; rfl
    have hnn : ∀ i : Fin (2 ^ n), 0 ≤ satDiag φ i := fun i => by
      rw [satDiag_eq_indicator]
      cases evalCNF3 φ (decodeAssignNat n i.val) <;> decide
    exact Int.lt_of_lt_of_le (by decide : (0 : Int) < 1) (sumFin_nonneg_ge_one (satDiag φ) hnn a ha)

theorem clause3_eight_states_weight (b₀ b₁ b₂ : Bool) :
    let c : Clause3 3 := ⟨⟨0, b₀⟩, ⟨1, b₁⟩, ⟨2, b₂⟩⟩
    sumFin (· + ·) 0 8 (clauseDiag c) = 7 := by
  cases b₀ <;> cases b₁ <;> cases b₂ <;> decide

abbrev Mat7 := Fin 7 → Fin 7 → Int
def matZero : Mat7 := fun _ _ => 0
def matI    : Mat7 := fun i j => if i = j then 1 else 0
def matAdd  (A B : Mat7) : Mat7 := fun i j => A i j + B i j
def matSmul (c : Int) (A : Mat7) : Mat7 := fun i j => c * A i j

private theorem sumFin_mat_eval (n : Nat) (F : Fin n → Mat7) (i j : Fin 7) :
    sumFin matAdd matZero n F i j = sumFin (· + ·) 0 n (fun a => F a i j) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumFin, matAdd]; rw [ih (fun a => F ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)]

theorem sic_49_scalar_dual (f : Fin 49 → Int)
    (hsum : sumFin (· + ·) 0 49 f = 7) (b : Fin 49) :
    sumFin (· + ·) 0 49 (fun a => (if a = b then 8 else 1) * (8 * f a - 1)) = 56 * f b := by
  have key : ∀ (a : Fin 49),
      (if a = b then 8 else 1) * (8 * f a - 1) =
      ((if a = b then 7 * (8 * f b + -1) else 0) + (8 * f a + -1)) := by
    intro a
    by_cases ha : a = b
    · subst ha; simp; omega
    · simp only [if_neg ha]; omega
  rw [sumFin_congr (· + ·) 0 49
    (f := fun a => (if a = b then 8 else 1) * (8 * f a - 1))
    (g := fun a => (if a = b then 7 * (8 * f b + -1) else 0) + (8 * f a + -1))
    key]
  rw [sumFin_int_add, sumFin_int_single 49 b (7 * (8 * f b + -1)), sumFin_int_add,
    sumFin_int_smul, hsum]
  have hconst : sumFin (· + ·) 0 49 (fun _ => (-1 : Int)) = -49 := rfl
  rw [hconst]
  omega

theorem sic_49_dual_frame_identity (Pi : Fin 49 → Mat7)
    (hsum : ∀ i j, sumFin matAdd matZero 49 Pi i j = matSmul 7 matI i j) (b : Fin 49) :
    ∀ i j : Fin 7,
      sumFin matAdd matZero 49
        (fun a => matSmul (if a = b then 8 else 1)
          (matAdd (matSmul 8 (Pi a)) (matSmul (-1) matI))) i j =
      matSmul 56 (Pi b) i j := by
  intro i j
  rw [sumFin_mat_eval]
  have hscalarSum : sumFin (· + ·) 0 49 (fun a => Pi a i j) = 7 * matI i j := by
    have := hsum i j
    rw [sumFin_mat_eval] at this
    exact this
  simp only [matSmul, matAdd]
  rw [sumFin_congr (· + ·) 0 49
    (f := fun a => (if a = b then 8 else 1) * (8 * Pi a i j + -1 * matI i j))
    (g := fun a => (if a = b then 7 * (8 * Pi b i j + -1 * matI i j) else 0) +
      (8 * Pi a i j + -1 * matI i j))
    (fun a => by
      by_cases ha : a = b
      · subst ha; simp; omega
      · simp only [if_neg ha]; omega)]
  rw [sumFin_int_add, sumFin_int_single 49 b (7 * (8 * Pi b i j + -1 * matI i j)),
    sumFin_int_add, sumFin_int_smul, sumFin_int_smul, hscalarSum]
  have h49 : sumFin (· + ·) 0 49 (fun _ => matI i j) = 49 * matI i j := by
    rw [sumFin_congr (· + ·) 0 49 (f := fun _ => matI i j) (g := fun _ => matI i j * 1)
      (fun _ => (Int.mul_one (matI i j)).symm), sumFin_int_smul]
    have h1 : sumFin (· + ·) 0 49 (fun _ => (1 : Int)) = 49 := rfl
    rw [h1, Int.mul_comm]
  rw [h49]
  omega

def prepend49 {k : Nat} (a : Fin 49) (tail : Fin k → Fin 49) : Fin (k + 1) → Fin 49 :=
  fun i => if h : i.val = 0 then a
           else tail ⟨i.val - 1, sub_one_lt_of_lt_succ h i.isLt⟩

def sumReg49 : (k : Nat) → ((Fin k → Fin 49) → Int) → Int
  | 0, f     => f Fin.elim0
  | k + 1, f => sumFin (· + ·) 0 49 (fun a => sumReg49 k (fun tail => f (prepend49 a tail)))

def prodReg {α : Type} (mul : α → α → α) (one : α) : (k : Nat) → (Fin k → α) → α
  | 0, _     => one
  | k + 1, f => mul (f ⟨0, Nat.zero_lt_succ k⟩)
                    (prodReg mul one k (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

def pow56 : Nat → Int
  | 0     => 1
  | k + 1 => 56 * pow56 k

private theorem sumReg49_congr : (k : Nat) → {f g : (Fin k → Fin 49) → Int} →
    (∀ a, f a = g a) → sumReg49 k f = sumReg49 k g
  | 0, _, _, h => h Fin.elim0
  | k + 1, _, _, h => by
    simp only [sumReg49]
    exact sumFin_congr (· + ·) 0 49 (fun a =>
      sumReg49_congr k (fun tail => h (prepend49 a tail)))

private theorem sumReg49_smul (k : Nat) (c : Int) (f : (Fin k → Fin 49) → Int) :
    sumReg49 k (fun a => c * f a) = c * sumReg49 k f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumReg49]
    rw [sumFin_congr (· + ·) 0 49 (fun a => ih (fun tail => f (prepend49 a tail))), sumFin_int_smul]

theorem sic_49_tensor_dual_frame :
    ∀ (k : Nat) (F : Fin k → Fin 49 → Int),
      (∀ r, sumFin (· + ·) 0 49 (F r) = 7) →
      ∀ (b : Fin k → Fin 49),
        sumReg49 k (fun a =>
          prodReg (· * ·) 1 k (fun r => if a r = b r then 8 else 1) *
          prodReg (· * ·) 1 k (fun r => 8 * F r (a r) - 1)) =
        pow56 k * prodReg (· * ·) 1 k (fun r => F r (b r))
  | 0, _, _, _ => rfl
  | k + 1, F, hsum, b => by
    have hprep0 : ∀ (a0 : Fin 49) (tail : Fin k → Fin 49),
        prepend49 a0 tail ⟨0, Nat.zero_lt_succ k⟩ = a0 := fun _ _ => rfl
    have hprept : ∀ (a0 : Fin 49) (tail : Fin k → Fin 49) (r : Fin k),
        prepend49 a0 tail ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩ = tail r := fun _ _ _ => rfl
    have hswap : ∀ (u v w : Int), u * v * (56 * w) = 56 * u * (w * v) := by
      intro u v w
      rw [Int.mul_assoc, Int.mul_left_comm v 56 w, ← Int.mul_assoc u 56 (v * w),
        Int.mul_comm u 56, Int.mul_comm v w]
    have hrow0 : ∀ (a0 : Fin 49),
        sumReg49 k (fun tail =>
          ((if prepend49 a0 tail ⟨0, Nat.zero_lt_succ k⟩ = b ⟨0, Nat.zero_lt_succ k⟩ then 8 else 1) *
              prodReg (· * ·) 1 k
                (fun i => if prepend49 a0 tail ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ =
                    b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ then 8 else 1)) *
            ((8 * F ⟨0, Nat.zero_lt_succ k⟩ (prepend49 a0 tail ⟨0, Nat.zero_lt_succ k⟩) - 1) *
              prodReg (· * ·) 1 k
                (fun i => 8 * F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
                    (prepend49 a0 tail ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) - 1))) =
        (if a0 = b ⟨0, Nat.zero_lt_succ k⟩ then 8 else 1) *
          (8 * F ⟨0, Nat.zero_lt_succ k⟩ a0 - 1) *
          (pow56 k * prodReg (· * ·) 1 k
            (fun r => F ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
              (b ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩))) := by
      intro a0
      have hrow0aux : ∀ (a0 : Fin 49) (tail : Fin k → Fin 49),
          ((if a0 = b ⟨0, Nat.zero_lt_succ k⟩ then 8 else 1) *
              prodReg (· * ·) 1 k
                (fun i => if tail i = b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ then 8 else 1)) *
            ((8 * F ⟨0, Nat.zero_lt_succ k⟩ a0 - 1) *
              prodReg (· * ·) 1 k
                (fun i => 8 * F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (tail i) - 1)) =
            ((if a0 = b ⟨0, Nat.zero_lt_succ k⟩ then 8 else 1) *
              (8 * F ⟨0, Nat.zero_lt_succ k⟩ a0 - 1)) *
            (prodReg (· * ·) 1 k
                (fun i => if tail i = b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ then 8 else 1) *
              prodReg (· * ·) 1 k
                (fun i => 8 * F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (tail i) - 1)) := by
        intro a0 tail
        ring
      calc sumReg49 k (fun tail =>
            ((if prepend49 a0 tail ⟨0, Nat.zero_lt_succ k⟩ = b ⟨0, Nat.zero_lt_succ k⟩ then 8 else 1) *
                prodReg (· * ·) 1 k
                  (fun i => if prepend49 a0 tail ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ =
                      b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ then 8 else 1)) *
              ((8 * F ⟨0, Nat.zero_lt_succ k⟩ (prepend49 a0 tail ⟨0, Nat.zero_lt_succ k⟩) - 1) *
                prodReg (· * ·) 1 k
                  (fun i => 8 * F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
                      (prepend49 a0 tail ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) - 1)))
        = sumReg49 k (fun tail =>
            ((if a0 = b ⟨0, Nat.zero_lt_succ k⟩ then 8 else 1) *
                prodReg (· * ·) 1 k
                  (fun i => if tail i = b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ then 8 else 1)) *
              ((8 * F ⟨0, Nat.zero_lt_succ k⟩ a0 - 1) *
                prodReg (· * ·) 1 k
                  (fun i => 8 * F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (tail i) - 1))) :=
          sumReg49_congr k (fun tail => by
            simp only [hprep0 a0 tail, hprept a0 tail])
        _ = sumReg49 k (fun tail =>
            ((if a0 = b ⟨0, Nat.zero_lt_succ k⟩ then 8 else 1) *
              (8 * F ⟨0, Nat.zero_lt_succ k⟩ a0 - 1)) *
            (prodReg (· * ·) 1 k
                (fun i => if tail i = b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ then 8 else 1) *
              prodReg (· * ·) 1 k
                (fun i => 8 * F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (tail i) - 1))) :=
          sumReg49_congr k (fun tail => hrow0aux a0 tail)
        _ = ((if a0 = b ⟨0, Nat.zero_lt_succ k⟩ then 8 else 1) *
              (8 * F ⟨0, Nat.zero_lt_succ k⟩ a0 - 1)) *
            sumReg49 k (fun t =>
              prodReg (· * ·) 1 k
                  (fun i => if t i = b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ then 8 else 1) *
                prodReg (· * ·) 1 k
                  (fun i => 8 * F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ (t i) - 1)) :=
          sumReg49_smul k _ _
        _ = ((if a0 = b ⟨0, Nat.zero_lt_succ k⟩ then 8 else 1) *
              (8 * F ⟨0, Nat.zero_lt_succ k⟩ a0 - 1)) *
            (pow56 k * prodReg (· * ·) 1 k
              (fun r => F ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
                (b ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩))) := by
          rw [sic_49_tensor_dual_frame k
            (fun r => F ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)
            (fun r => hsum ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)
            (fun r => b ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)]
    calc sumReg49 (k + 1) (fun a =>
          prodReg (· * ·) 1 (k + 1) (fun r => if a r = b r then 8 else 1) *
          prodReg (· * ·) 1 (k + 1) (fun r => 8 * F r (a r) - 1))
      = sumFin (· + ·) 0 49 (fun a0 => sumReg49 k (fun tail =>
          ((if prepend49 a0 tail ⟨0, Nat.zero_lt_succ k⟩ = b ⟨0, Nat.zero_lt_succ k⟩ then 8 else 1) *
              prodReg (· * ·) 1 k
                (fun i => if prepend49 a0 tail ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ =
                    b ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ then 8 else 1)) *
            ((8 * F ⟨0, Nat.zero_lt_succ k⟩ (prepend49 a0 tail ⟨0, Nat.zero_lt_succ k⟩) - 1) *
              prodReg (· * ·) 1 k
                (fun i => 8 * F ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
                    (prepend49 a0 tail ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) - 1)))) := rfl
    _ = sumFin (· + ·) 0 49 (fun a0 =>
          ((if a0 = b ⟨0, Nat.zero_lt_succ k⟩ then 8 else 1) *
            (8 * F ⟨0, Nat.zero_lt_succ k⟩ a0 - 1)) *
          (pow56 k * prodReg (· * ·) 1 k
            (fun r => F ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
              (b ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)))) := by
        rw [sumFin_congr (· + ·) 0 49 hrow0]
    _ = sumFin (· + ·) 0 49 (fun a0 => pow56 k *
          prodReg (· * ·) 1 k
            (fun r => F ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
              (b ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)) *
          ((if a0 = b ⟨0, Nat.zero_lt_succ k⟩ then 8 else 1) *
            (8 * F ⟨0, Nat.zero_lt_succ k⟩ a0 - 1))) := by
        rw [sumFin_congr (· + ·) 0 49 (fun a0 => by
          show ((if a0 = b ⟨0, Nat.zero_lt_succ k⟩ then 8 else 1) *
              (8 * F ⟨0, Nat.zero_lt_succ k⟩ a0 - 1)) *
            (pow56 k * prodReg (· * ·) 1 k
              (fun r => F ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
                (b ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩))) =
            pow56 k * prodReg (· * ·) 1 k
              (fun r => F ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
                (b ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)) *
            ((if a0 = b ⟨0, Nat.zero_lt_succ k⟩ then 8 else 1) *
              (8 * F ⟨0, Nat.zero_lt_succ k⟩ a0 - 1))
          exact Int.mul_comm _ _)]
    _ = pow56 k * prodReg (· * ·) 1 k
          (fun r => F ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
            (b ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)) *
        sumFin (· + ·) 0 49 (fun a0 =>
          (if a0 = b ⟨0, Nat.zero_lt_succ k⟩ then 8 else 1) *
            (8 * F ⟨0, Nat.zero_lt_succ k⟩ a0 - 1)) := by
        rw [sumFin_int_smul]
    _ = pow56 k * prodReg (· * ·) 1 k
          (fun r => F ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
            (b ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)) *
        (56 * F ⟨0, Nat.zero_lt_succ k⟩ (b ⟨0, Nat.zero_lt_succ k⟩)) := by
        rw [sic_49_scalar_dual (F ⟨0, Nat.zero_lt_succ k⟩)
          (hsum ⟨0, Nat.zero_lt_succ k⟩) (b ⟨0, Nat.zero_lt_succ k⟩)]
    _ = 56 * pow56 k *
          (F ⟨0, Nat.zero_lt_succ k⟩ (b ⟨0, Nat.zero_lt_succ k⟩) *
            prodReg (· * ·) 1 k
              (fun r => F ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
                (b ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩))) :=
        hswap (pow56 k)
          (prodReg (· * ·) 1 k
            (fun r => F ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
              (b ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩)))
          (F ⟨0, Nat.zero_lt_succ k⟩ (b ⟨0, Nat.zero_lt_succ k⟩))
    _ = pow56 (k + 1) * prodReg (· * ·) 1 (k + 1)
          (fun r => F r (b r)) := by
        show 56 * pow56 k *
            (F ⟨0, Nat.zero_lt_succ k⟩ (b ⟨0, Nat.zero_lt_succ k⟩) *
              prodReg (· * ·) 1 k
                (fun r => F ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩
                  (b ⟨r.val + 1, Nat.succ_lt_succ r.isLt⟩))) =
          (56 * pow56 k) *
            ((fun r => F r (b r)) ⟨0, Nat.zero_lt_succ k⟩ *
              prodReg (· * ·) 1 k
                (fun i => (fun r => F r (b r)) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))
        rfl

def gateSupport {n m : Nat} : GateOp n m → List (GateRef n m)
  | .const _   => []
  | .not g     => [g]
  | .and g₁ g₂ => [g₁, g₂]
  | .or g₁ g₂  => [g₁, g₂]

theorem gateSupport_length_le_two {n m : Nat} (op : GateOp n m) :
    (gateSupport op).length ≤ 2 := by
  cases op <;> simp [gateSupport]

def basisVec (M : Nat) (b₀ : Fin (2 ^ M)) : Fin (2 ^ M) → Int :=
  fun b => if b = b₀ then 1 else 0

def matMulVec (M : Nat) (stepFn : Fin (2 ^ M) → Fin (2 ^ M))
    (ρ : Fin (2 ^ M) → Int) (a : Fin (2 ^ M)) : Int :=
  sumFin (· + ·) 0 (2 ^ M) (fun b => if stepFn b = a then ρ b else 0)

theorem matMulVec_basisVec (M : Nat) (stepFn : Fin (2 ^ M) → Fin (2 ^ M))
    (b₀ a : Fin (2 ^ M)) :
    matMulVec M stepFn (basisVec M b₀) a = basisVec M (stepFn b₀) a := by
  simp only [matMulVec, basisVec]
  rw [sumFin_congr (· + ·) 0 (2 ^ M)
    (f := fun b => if stepFn b = a then (if b = b₀ then 1 else 0) else 0)
    (g := fun b => if b = b₀ then (if stepFn b₀ = a then 1 else 0) else 0)
    (fun b => by
      by_cases hb : b = b₀
      · subst hb; simp
      · simp only [if_neg hb]
        by_cases ha : stepFn b = a
        · rw [if_pos ha]
        · rw [if_neg ha])]
  rw [sumFin_int_single (2 ^ M) b₀ (if stepFn b₀ = a then 1 else 0)]
  by_cases ha : stepFn b₀ = a
  · rw [if_pos ha, if_pos ha.symm]
  · rw [if_neg ha, if_neg (fun h => ha h.symm)]

def writeWireNat {n M : Nat} (m : Nat) (hm : m < M) (op : GateOp n m)
    (x : Fin n → Bool) (a : Fin (2 ^ M)) : Fin (2 ^ M) :=
  let w := decodeAssignNat M a.val
  let v := evalGateOp x (fun j : Fin m => w ⟨j.val, Nat.lt_trans j.isLt hm⟩) op
  let w' : Fin M → Bool := fun k => if k.val = m then v else w k
  ⟨encodeAssignNat M w', encodeAssignNat_lt M w'⟩

def runCircuitVec {n M : Nat} : {m : Nat} → (m ≤ M) → Circuit n m →
    (Fin n → Bool) → (Fin (2 ^ M) → Int) → (Fin (2 ^ M) → Int)
  | 0, _, .empty, _, ρ => ρ
  | m + 1, hm, .push C op, x, ρ =>
    matMulVec M (writeWireNat m hm op x) (runCircuitVec (Nat.le_of_succ_le hm) C x ρ)

def runCircuitAssign {n M : Nat} : {m : Nat} → (m ≤ M) → Circuit n m →
    (Fin n → Bool) → (Fin M → Bool) → (Fin M → Bool)
  | 0, _, .empty, _, w => w
  | m + 1, hm, .push C op, x, w =>
    let w₁ := runCircuitAssign (Nat.le_of_succ_le hm) C x w
    let v := evalGateOp x (fun j : Fin m => w₁ ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hm)⟩) op
    fun k => if k.val = m then v else w₁ k

private theorem runCircuitAssign_spec {n M : Nat} : {m : Nat} → (C : Circuit n m) → (hm : m ≤ M) →
    (x : Fin n → Bool) → (w : Fin M → Bool) →
    (∀ j : Fin m, runCircuitAssign hm C x w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ = evalWires C x j) ∧
    (∀ k : Fin M, m ≤ k.val → runCircuitAssign hm C x w k = w k)
  | _, .empty, _, _, _ => ⟨fun j => j.elim0, fun _ _ => rfl⟩
  | m + 1, .push C op, hm, x, w => by
    rcases runCircuitAssign_spec C (Nat.le_of_succ_le hm) x w with ⟨ih₁, ih₂⟩
    constructor
    · intro j
      simp only [runCircuitAssign, evalWires]
      by_cases hlt : j.val < m
      · rw [if_neg (Nat.ne_of_lt hlt), dif_pos hlt]; exact ih₁ ⟨j.val, hlt⟩
      · have heq : j.val = m := Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_lt hlt)
        rw [if_pos heq, dif_neg hlt]
        exact evalGateOp_congr (fun _ => rfl) ih₁ op
    · intro k hk
      simp only [runCircuitAssign]
      rw [if_neg (Nat.ne_of_gt hk)]
      exact ih₂ k (Nat.le_of_succ_le hk)

private theorem runCircuitVec_basis {n M : Nat} : {m : Nat} → (C : Circuit n m) → (hm : m ≤ M) →
    (x : Fin n → Bool) → (w₀ : Fin M → Bool) → (a : Fin (2 ^ M)) →
    runCircuitVec hm C x (basisVec M ⟨encodeAssignNat M w₀, encodeAssignNat_lt M w₀⟩) a =
      basisVec M ⟨encodeAssignNat M (runCircuitAssign hm C x w₀),
                  encodeAssignNat_lt M (runCircuitAssign hm C x w₀)⟩ a
  | _, .empty, _, _, _, _ => rfl
  | m + 1, .push C op, hm, x, w₀, a => by
    simp only [runCircuitVec]
    have hih : ∀ b, runCircuitVec (Nat.le_of_succ_le hm) C x
        (basisVec M ⟨encodeAssignNat M w₀, encodeAssignNat_lt M w₀⟩) b =
        basisVec M ⟨encodeAssignNat M (runCircuitAssign (Nat.le_of_succ_le hm) C x w₀),
                    encodeAssignNat_lt M (runCircuitAssign (Nat.le_of_succ_le hm) C x w₀)⟩ b :=
      fun b => runCircuitVec_basis C (Nat.le_of_succ_le hm) x w₀ b
    have hstep : matMulVec M (writeWireNat m hm op x)
        (runCircuitVec (Nat.le_of_succ_le hm) C x (basisVec M ⟨encodeAssignNat M w₀, encodeAssignNat_lt M w₀⟩)) a =
        matMulVec M (writeWireNat m hm op x)
          (basisVec M ⟨encodeAssignNat M (runCircuitAssign (Nat.le_of_succ_le hm) C x w₀),
                      encodeAssignNat_lt M (runCircuitAssign (Nat.le_of_succ_le hm) C x w₀)⟩) a := by
      unfold matMulVec
      exact sumFin_congr (· + ·) 0 (2 ^ M)
        (f := fun b => if writeWireNat m hm op x b = a then
          runCircuitVec (Nat.le_of_succ_le hm) C x
            (basisVec M ⟨encodeAssignNat M w₀, encodeAssignNat_lt M w₀⟩) b else 0)
        (g := fun b => if writeWireNat m hm op x b = a then
          basisVec M ⟨encodeAssignNat M (runCircuitAssign (Nat.le_of_succ_le hm) C x w₀),
                      encodeAssignNat_lt M (runCircuitAssign (Nat.le_of_succ_le hm) C x w₀)⟩ b else 0)
        (fun b => by
          show (if writeWireNat m hm op x b = a then
            runCircuitVec (Nat.le_of_succ_le hm) C x
              (basisVec M ⟨encodeAssignNat M w₀, encodeAssignNat_lt M w₀⟩) b else 0) =
            (if writeWireNat m hm op x b = a then
              basisVec M ⟨encodeAssignNat M (runCircuitAssign (Nat.le_of_succ_le hm) C x w₀),
                          encodeAssignNat_lt M (runCircuitAssign (Nat.le_of_succ_le hm) C x w₀)⟩ b else 0)
          by_cases hw : writeWireNat m hm op x b = a
          · rw [if_pos hw, if_pos hw, hih b]
          · rw [if_neg hw, if_neg hw])
    rw [hstep, matMulVec_basisVec]
    let w₁ := runCircuitAssign (Nat.le_of_succ_le hm) C x w₀
    have heq : writeWireNat m hm op x ⟨encodeAssignNat M w₁, encodeAssignNat_lt M w₁⟩ =
        ⟨encodeAssignNat M (runCircuitAssign hm (.push C op) x w₀),
         encodeAssignNat_lt M (runCircuitAssign hm (.push C op) x w₀)⟩ := by
      apply Fin.ext
      simp only [writeWireNat, runCircuitAssign]
      apply encodeAssignNat_congr
      intro k
      by_cases hkm : k.val = m
      · rw [if_pos hkm, if_pos hkm]
        exact evalGateOp_congr (fun _ => rfl) (fun j => decode_encodeAssignNat M w₁ _) op
      · rw [if_neg hkm, if_neg hkm]
        exact decode_encodeAssignNat M w₁ k
    rw [heq]

def evalCircuitTensorTrace {n : Nat} (C : BoolCircuit n) (x : Fin n → Bool) : Int :=
  let ρ_init := basisVec C.size ⟨encodeAssignNat C.size (fun _ => false),
                                  encodeAssignNat_lt C.size (fun _ => false)⟩
  let ρ_final := runCircuitVec (Nat.le_refl C.size) C.gates x ρ_init
  sumFin (· + ·) 0 (2 ^ C.size) (fun a =>
    (if evalRef x (decodeAssignNat C.size a.val) C.out then 1 else 0) * ρ_final a)

theorem evalCircuitTensorTrace_eq {n : Nat} (C : BoolCircuit n) (x : Fin n → Bool) :
    evalCircuitTensorTrace C x = if evalBoolCircuit C x then 1 else 0 := by
  unfold evalCircuitTensorTrace
  let wf := runCircuitAssign (Nat.le_refl C.size) C.gates x (fun _ => false)
  let af : Fin (2 ^ C.size) := ⟨encodeAssignNat C.size wf, encodeAssignNat_lt C.size wf⟩
  rw [sumFin_congr (· + ·) 0 (2 ^ C.size)
    (f := fun a => (if evalRef x (decodeAssignNat C.size a.val) C.out = true then 1 else 0) *
      runCircuitVec (Nat.le_refl C.size) C.gates x
        (basisVec C.size ⟨encodeAssignNat C.size (fun _ => false),
          encodeAssignNat_lt C.size (fun _ => false)⟩) a)
    (g := fun a => if a = af then
      if evalRef x (decodeAssignNat C.size af.val) C.out = true then 1 else 0 else 0)
    (fun a => by
      show (if evalRef x (decodeAssignNat C.size a.val) C.out = true then 1 else 0) *
        runCircuitVec (Nat.le_refl C.size) C.gates x
          (basisVec C.size ⟨encodeAssignNat C.size (fun _ => false),
            encodeAssignNat_lt C.size (fun _ => false)⟩) a =
        (if a = af then
          if evalRef x (decodeAssignNat C.size af.val) C.out = true then 1 else 0 else 0)
      rw [runCircuitVec_basis C.gates (Nat.le_refl C.size) x (fun _ => false) a]
      simp only [basisVec]
      by_cases ha : a = af
      · rw [if_pos ha, if_pos ha, ha, Int.mul_one]
      · rw [if_neg ha, if_neg ha, Int.mul_zero])]
  rw [sumFin_int_single]
  have hw := (runCircuitAssign_spec C.gates (Nat.le_refl C.size) x (fun _ => false)).1
  show (if evalRef x (decodeAssignNat C.size (encodeAssignNat C.size wf)) C.out = true then 1 else 0) =
    if evalRef x (evalWires C.gates x) C.out = true then 1 else 0
  rw [show evalRef x (decodeAssignNat C.size (encodeAssignNat C.size wf)) C.out
      = evalRef x (evalWires C.gates x) C.out from
    evalRef_congr (x₁ := x) (x₂ := x) (w₁ := decodeAssignNat C.size (encodeAssignNat C.size wf))
      (w₂ := evalWires C.gates x) (fun _ => rfl)
      (fun j => (decode_encodeAssignNat C.size wf j).trans (hw j)) C.out]

/-! ## Part 6 (T4): Uniform `TM`, Tableau Compiler `tmToCircuit`, and `P ⊆ P/poly` -/

inductive Dir | left | stay | right deriving DecidableEq, Repr

structure TM where
  q : Nat
  accept : Fin (q + 1)
  delta : Fin (q + 1) → Option Bool → Fin (q + 1) × Option Bool × Dir

structure TMConfig (Q W : Nat) where
  state : Fin Q
  head : Fin W
  tape : Fin W → Option Bool

def tmStep (M : TM) (W : Nat) (cfg : TMConfig (M.q + 1) W) : TMConfig (M.q + 1) W :=
  let (ns, ws, d) := M.delta cfg.state (cfg.tape cfg.head)
  let nh : Fin W := match d with
    | .left  => if _ : cfg.head.val = 0 then cfg.head
                else ⟨cfg.head.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) cfg.head.isLt⟩
    | .stay  => cfg.head
    | .right => if h : cfg.head.val + 1 < W then ⟨cfg.head.val + 1, h⟩ else cfg.head
  ⟨ns, nh, fun p => if p = cfg.head then ws else cfg.tape p⟩

def tmRun (M : TM) (W : Nat) : Nat → TMConfig (M.q + 1) W → TMConfig (M.q + 1) W
  | 0, cfg     => cfg
  | t + 1, cfg => tmStep M W (tmRun M W t cfg)

def initTMConfig (M : TM) (N T : Nat) (x : Fin N → Bool) : TMConfig (M.q + 1) (N + T + 1) :=
  ⟨⟨0, Nat.zero_lt_succ M.q⟩, ⟨0, Nat.zero_lt_succ (N + T)⟩,
   fun p => if h : p.val < N then some (x ⟨p.val, h⟩) else none⟩

def tmAccepts (M : TM) (N T : Nat) (x : Fin N → Bool) : Bool :=
  decide ((tmRun M (N + T + 1) T (initTMConfig M N T x)).state = M.accept)

def SAT3_In_P : Prop :=
  ∃ (M : TM) (c k : Nat),
    ∀ (n m : Nat), 1 ≤ n → 2 ≤ m →
      let N := m * (3 * (n + 1))
      let T := c * N ^ k + c
      ∀ φ : Fin m → Clause3 n,
        tmAccepts M N T (encodeCNF3 n m φ) = true ↔ IsSatisfiable3 n m φ

abbrev RawRef (n : Nat) := Sum (Fin n) Nat

inductive RawGate (n : Nat) where
  | const (b : Bool)
  | not (r : RawRef n)
  | and (r₁ r₂ : RawRef n)
  | or (r₁ r₂ : RawRef n)

def RawRef.lt {n : Nat} (m : Nat) : RawRef n → Prop | .inl _ => True | .inr j => j < m
def RawRef.lt_mono {n m₁ m₂ : Nat} (r : RawRef n) (hr : r.lt m₁) (hm : m₁ ≤ m₂) : r.lt m₂ :=
  match r with | .inl _ => trivial | .inr _ => Nat.lt_of_lt_of_le hr hm

def RawGate.wf {n : Nat} (m : Nat) : RawGate n → Prop
  | .const _ => True | .not r => r.lt m | .and r₁ r₂ => r₁.lt m ∧ r₂.lt m | .or r₁ r₂ => r₁.lt m ∧ r₂.lt m

inductive WFRev (n : Nat) : List (RawGate n) → Prop
  | nil  : WFRev n []
  | cons {g rg} : g.wf rg.length → WFRev n rg → WFRev n (g :: rg)

private theorem WFRev.head {n : Nat} {g : RawGate n} {rg : List (RawGate n)}
    (h : WFRev n (g :: rg)) : g.wf rg.length := by
  cases h with | cons hg _ => exact hg

private theorem WFRev.tail {n : Nat} {g : RawGate n} {rg : List (RawGate n)}
    (h : WFRev n (g :: rg)) : WFRev n rg := by
  cases h with | cons _ hrg => exact hrg

def compileRef {n m : Nat} : (r : RawRef n) → r.lt m → GateRef n m
  | .inl i, _ => .inp i | .inr j, h => .wire ⟨j, h⟩

def compileGate {n m : Nat} : (g : RawGate n) → g.wf m → GateOp n m
  | .const b, _ => .const b | .not r, h => .not (compileRef r h)
  | .and r₁ r₂, h => .and (compileRef r₁ h.1) (compileRef r₂ h.2)
  | .or r₁ r₂, h  => .or (compileRef r₁ h.1) (compileRef r₂ h.2)

def compileRev {n : Nat} : (rg : List (RawGate n)) → WFRev n rg → Circuit n rg.length
  | [], _      => .empty
  | g :: rg, h => .push (compileRev rg h.tail) (compileGate g h.head)

def evalRawRef {n : Nat} (x : Fin n → Bool) (w : Nat → Bool) : RawRef n → Bool
  | .inl i => x i | .inr j => w j

def evalRawGate {n : Nat} (x : Fin n → Bool) (w : Nat → Bool) : RawGate n → Bool
  | .const b => b | .not r => !(evalRawRef x w r)
  | .and r₁ r₂ => (evalRawRef x w r₁) && (evalRawRef x w r₂)
  | .or r₁ r₂  => (evalRawRef x w r₁) || (evalRawRef x w r₂)

def evalRev {n : Nat} (x : Fin n → Bool) : List (RawGate n) → Nat → Bool
  | []      => fun _ => false
  | g :: rg => let w := evalRev x rg; let v := evalRawGate x w g
               fun k => if k = rg.length then v else w k

theorem evalWires_compileRev {n : Nat} : (rg : List (RawGate n)) → (hwf : WFRev n rg) →
    (x : Fin n → Bool) → (j : Fin rg.length) →
    evalWires (compileRev rg hwf) x j = evalRev x rg j.val
  | [], _, _, j => j.elim0
  | g :: rg, hwf, x, j => by
    simp only [compileRev, evalWires, evalRev]
    have href : ∀ (r : RawRef n) (hr : r.lt rg.length),
        evalRef x (evalWires (compileRev rg hwf.tail) x) (compileRef r hr) =
        evalRawRef x (evalRev x rg) r := fun r hr => by
      cases r with | inl _ => rfl | inr k => exact evalWires_compileRev rg hwf.tail x ⟨k, hr⟩
    by_cases hlt : j.val < rg.length
    · rw [dif_pos hlt, if_neg (Nat.ne_of_lt hlt)]
      exact evalWires_compileRev rg hwf.tail x ⟨j.val, hlt⟩
    · have heq : j.val = rg.length := Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_lt hlt)
      rw [dif_neg hlt, if_pos heq]
      cases g with
      | const _ => rfl
      | not r => simp only [compileGate, evalGateOp, evalRawGate]; rw [href r hwf.head]
      | and r₁ r₂ =>
        simp only [compileGate, evalGateOp, evalRawGate]
        rw [href r₁ hwf.head.1, href r₂ hwf.head.2]
      | or r₁ r₂ =>
        simp only [compileGate, evalGateOp, evalRawGate]
        rw [href r₁ hwf.head.1, href r₂ hwf.head.2]

theorem evalRef_compileRef {n : Nat} (rg : List (RawGate n)) (hwf : WFRev n rg)
    (x : Fin n → Bool) (r : RawRef n) (hr : r.lt rg.length) :
    evalRef x (evalWires (compileRev rg hwf) x) (compileRef r hr) =
    evalRawRef x (evalRev x rg) r := by
  cases r with | inl _ => rfl | inr j => exact evalWires_compileRev rg hwf x ⟨j, hr⟩

structure CSt (n : Nat) where
  rg : List (RawGate n)
  wf : WFRev n rg

def Extends {n : Nat} (s₁ s₂ : CSt n) : Prop :=
  s₁.rg.length ≤ s₂.rg.length ∧ ∀ x k, k < s₁.rg.length → evalRev x s₂.rg k = evalRev x s₁.rg k

theorem Extends.refl {n : Nat} (s : CSt n) : Extends s s := ⟨Nat.le_refl _, fun _ _ _ => rfl⟩
theorem Extends.trans {n : Nat} {s₁ s₂ s₃ : CSt n} (h₁ : Extends s₁ s₂) (h₂ : Extends s₂ s₃) :
    Extends s₁ s₃ :=
  ⟨Nat.le_trans h₁.1 h₂.1, fun x k hk => (h₂.2 x k (Nat.lt_of_lt_of_le hk h₁.1)).trans (h₁.2 x k hk)⟩
theorem Extends.evalRawRef {n : Nat} {s₁ s₂ : CSt n}
    (h : Extends s₁ s₂) (r : RawRef n) (hr : r.lt s₁.rg.length) (x : Fin n → Bool) :
    evalRawRef x (evalRev x s₂.rg) r = evalRawRef x (evalRev x s₁.rg) r := by
  cases r with | inl _ => rfl | inr k => exact h.2 x k hr

private def pushRaw {n : Nat} (s : CSt n) (g : RawGate n) (hg : g.wf s.rg.length) :
    { p : CSt n × RawRef n // Extends s p.1 ∧ p.2.lt p.1.rg.length ∧
      p.1.rg.length = s.rg.length + 1 ∧
      (∀ x, evalRawRef x (evalRev x p.1.rg) p.2 = evalRawGate x (evalRev x s.rg) g) } :=
  ⟨(⟨g :: s.rg, .cons hg s.wf⟩, .inr s.rg.length),
   ⟨Nat.le_succ _, fun _ _ hk => if_neg (Nat.ne_of_lt hk)⟩,
   Nat.lt_succ_self _, rfl, fun _ => by simp only [evalRawRef, evalRev, if_pos rfl]⟩

private def buildOrList {n : Nat} (s : CSt n) :
    (rs : List (RawRef n)) → (∀ r ∈ rs, r.lt s.rg.length) →
    { p : CSt n × RawRef n // Extends s p.1 ∧ p.2.lt p.1.rg.length ∧
      p.1.rg.length ≤ s.rg.length + rs.length + 1 ∧
      (∀ x, evalRawRef x (evalRev x p.1.rg) p.2 =
            rs.any (fun r => evalRawRef x (evalRev x s.rg) r)) }
  | [], _ =>
    let res := pushRaw s (.const false) trivial
    ⟨res.1, res.2.1, res.2.2.1, by rw [res.2.2.2.1]; exact Nat.le_refl _,
     fun x => by rw [res.2.2.2.2 x]; rfl⟩
  | r :: rs, hrs =>
    let ih := buildOrList s rs (fun r' hr' => hrs r' (List.Mem.tail r hr'))
    let s₁ := ih.1.1; let acc := ih.1.2
    let hr_s₁ : r.lt s₁.rg.length := RawRef.lt_mono r (hrs r (List.Mem.head rs)) ih.2.1.1
    let res := pushRaw s₁ (.or r acc) ⟨hr_s₁, ih.2.2.1⟩
    ⟨res.1, Extends.trans ih.2.1 res.2.1, res.2.2.1,
     by rw [res.2.2.2.1, List.length_cons, Nat.add_assoc, Nat.add_assoc]
        exact Nat.succ_le_succ ih.2.2.2.1,
     fun x => by
       rw [res.2.2.2.2 x]; simp only [evalRawGate]
       rw [ih.2.1.evalRawRef r (hrs r (List.Mem.head rs)) x, ih.2.2.2.2 x]; rfl⟩

def finToList {α : Type} : (K : Nat) → (Fin K → α) → List α
  | 0, _     => []
  | K + 1, f => f ⟨K, Nat.lt_succ_self K⟩ :: finToList K (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

private theorem finToList_length {α : Type} (K : Nat) (f : Fin K → α) : (finToList K f).length = K := by
  induction K with | zero => rfl | succ K ih => simp [finToList, ih]

private theorem finToList_mem {α : Type} (K : Nat) (f : Fin K → α) (y : α) :
    y ∈ finToList K f → ∃ i : Fin K, f i = y := by
  induction K with
  | zero => intro h; cases h
  | succ K ih =>
    intro h
    cases h with
    | head _ => exact ⟨⟨K, Nat.lt_succ_self K⟩, rfl⟩
    | tail _ htail => rcases ih _ htail with ⟨i, hi⟩; exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩

private theorem finToList_any {α : Type} (K : Nat) (f : Fin K → α) (p : α → Bool) :
    (finToList K f).any p = true ↔ ∃ i : Fin K, p (f i) = true := by
  induction K with
  | zero => exact ⟨(fun h => by cases h), fun ⟨i, _⟩ => i.elim0⟩
  | succ K ih =>
    simp only [finToList, List.any_cons]
    constructor
    · intro h
      cases hhead : p (f ⟨K, Nat.lt_succ_self K⟩)
      · rw [hhead, Bool.false_or] at h
        rcases (ih _).mp h with ⟨i, hi⟩; exact ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, hi⟩
      · exact ⟨⟨K, Nat.lt_succ_self K⟩, hhead⟩
    · rintro ⟨i, hi⟩
      by_cases hm : i.val = K
      · have heq : (⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)) = i := Fin.ext hm.symm
        rw [heq, hi, Bool.true_or]
      · have hlt : i.val < K := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hm
        rw [(ih _).mpr ⟨⟨i.val, hlt⟩, hi⟩, Bool.or_true]

private def buildFinInv {n : Nat} (s : CSt n) : (K : Nat) → (C_each : Nat) →
    (P : Fin K → CSt n → RawRef n → Prop) →
    (hmono : ∀ i s₁ s₂ r, r.lt s₁.rg.length → Extends s₁ s₂ → P i s₁ r → P i s₂ r) →
    (step : (i : Fin K) → (s_cur : CSt n) → Extends s s_cur →
      { p : CSt n × RawRef n // Extends s_cur p.1 ∧ p.2.lt p.1.rg.length ∧
        p.1.rg.length ≤ s_cur.rg.length + C_each ∧ P i p.1 p.2 }) →
    { p : CSt n × (Fin K → RawRef n) // Extends s p.1 ∧ (∀ i, (p.2 i).lt p.1.rg.length) ∧
      p.1.rg.length ≤ s.rg.length + K * C_each ∧ (∀ i, P i p.1 (p.2 i)) }
  | 0, _, _, _, _ => ⟨(s, fun i => i.elim0), Extends.refl s, fun i => i.elim0, Nat.le_add_right _ _, fun i => i.elim0⟩
  | K + 1, C_each, P, hmono, step =>
    let ihRes := buildFinInv s K C_each (fun i => P ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i s₁ s₂ r hr hext hp => hmono ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ s₁ s₂ r hr hext hp)
      (fun i s_cur h => step ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ s_cur h)
    let lastRes := step ⟨K, Nat.lt_succ_self K⟩ ihRes.1.1 ihRes.2.1
    let f₂ : Fin (K + 1) → RawRef n := fun i => if h : i.val < K then ihRes.1.2 ⟨i.val, h⟩ else lastRes.1.2
    ⟨(lastRes.1.1, f₂), Extends.trans ihRes.2.1 lastRes.2.1,
     fun i => by
       by_cases hi : i.val < K
       · simp only [f₂, dif_pos hi]; exact RawRef.lt_mono _ (ihRes.2.2.1 ⟨i.val, hi⟩) lastRes.2.1.1
       · simp only [f₂, dif_neg hi]; exact lastRes.2.2.1,
     by rw [Nat.succ_mul, ← Nat.add_assoc]
        exact Nat.le_trans lastRes.2.2.2.1 (Nat.add_le_add_right ihRes.2.2.2.1 C_each),
     fun i => by
       by_cases hi : i.val < K
       · simp only [f₂, dif_pos hi]
         exact hmono ⟨i.val, Nat.lt_succ_of_lt hi⟩ ihRes.1.1 lastRes.1.1 (ihRes.1.2 ⟨i.val, hi⟩)
           (ihRes.2.2.1 ⟨i.val, hi⟩) lastRes.2.1 (ihRes.2.2.2.2 ⟨i.val, hi⟩)
       · simp only [f₂, dif_neg hi]
         have heq : (⟨K, Nat.lt_succ_self K⟩ : Fin (K + 1)) = i :=
           Fin.ext (Nat.le_antisymm (Nat.le_of_not_lt hi) (Nat.le_of_lt_succ i.isLt))
         rw [← heq]; exact lastRes.2.2.2.2⟩

structure LayerRefs (Q W n : Nat) where
  state : Fin Q → RawRef n
  head  : Fin W → RawRef n
  pres  : Fin W → RawRef n
  val   : Fin W → RawRef n

def LayerWF {Q W n : Nat} (s : CSt n) (L : LayerRefs Q W n) : Prop :=
  (∀ q, (L.state q).lt s.rg.length) ∧ (∀ p, (L.head p).lt s.rg.length) ∧
  (∀ p, (L.pres p).lt s.rg.length) ∧ (∀ p, (L.val p).lt s.rg.length)

def LayerMatches {Q W n : Nat} (s : CSt n) (L : LayerRefs Q W n)
    (cfg : TMConfig Q W) (x : Fin n → Bool) : Prop :=
  (∀ q, evalRawRef x (evalRev x s.rg) (L.state q) = decide (cfg.state = q)) ∧
  (∀ p, evalRawRef x (evalRev x s.rg) (L.head p) = decide (cfg.head = p)) ∧
  (∀ p, evalRawRef x (evalRev x s.rg) (L.pres p) = (cfg.tape p).isSome) ∧
  (∀ p, evalRawRef x (evalRev x s.rg) (L.val p) = (cfg.tape p).getD false)

theorem LayerWF.mono {Q W n : Nat} {s₁ s₂ : CSt n} {L : LayerRefs Q W n}
    (h : LayerWF s₁ L) (hext : Extends s₁ s₂) : LayerWF s₂ L :=
  ⟨fun q => RawRef.lt_mono _ (h.1 q) hext.1, fun p => RawRef.lt_mono _ (h.2.1 p) hext.1,
   fun p => RawRef.lt_mono _ (h.2.2.1 p) hext.1, fun p => RawRef.lt_mono _ (h.2.2.2 p) hext.1⟩

theorem LayerMatches.mono {Q W n : Nat} {s₁ s₂ : CSt n} {L : LayerRefs Q W n}
    {cfg : TMConfig Q W} {x : Fin n → Bool}
    (hwf : LayerWF s₁ L) (hm : LayerMatches s₁ L cfg x) (hext : Extends s₁ s₂) :
    LayerMatches s₂ L cfg x :=
  ⟨fun q => (hext.evalRawRef _ (hwf.1 q) x).trans (hm.1 q),
   fun p => (hext.evalRawRef _ (hwf.2.1 p) x).trans (hm.2.1 p),
   fun p => (hext.evalRawRef _ (hwf.2.2.1 p) x).trans (hm.2.2.1 p),
   fun p => (hext.evalRawRef _ (hwf.2.2.2 p) x).trans (hm.2.2.2 p)⟩

def stepCoeff (Q : Nat) : Nat := 3 * Q * Q + 19 * Q + 45

private def buildInitLayer (M : TM) (N T : Nat) :
    { p : CSt N × LayerRefs (M.q + 1) (N + T + 1) N // LayerWF p.1 p.2 ∧
      p.1.rg.length ≤ stepCoeff (M.q + 1) * (N + T + 1) ∧
      (∀ x, LayerMatches p.1 p.2 (initTMConfig M N T x) x) } := by
  let Q := M.q + 1; let W := N + T + 1; let s0 : CSt N := ⟨[], .nil⟩
  let stB := buildFinInv s0 Q 1
    (fun q s_cur r => ∀ x, evalRawRef x (evalRev x s_cur.rg) r = decide ((initTMConfig M N T x).state = q))
    (fun _ _ _ r hr hext hp x => (hext.evalRawRef r hr x).trans (hp x))
    (fun q s_cur _ =>
      let res := pushRaw s_cur (.const (decide (q.val = 0))) trivial
      ⟨res.1, res.2.1, res.2.2.1, by rw [res.2.2.2.1], fun x => by
        rw [res.2.2.2.2 x]; apply bool_eq_of_true_iff
        exact ⟨fun h => decide_eq_true (Fin.ext (of_decide_eq_true h).symm),
               fun h => decide_eq_true (congrArg Fin.val (of_decide_eq_true h)).symm⟩⟩)
  let hdB := buildFinInv stB.1.1 W 1
    (fun p s_cur r => ∀ x, evalRawRef x (evalRev x s_cur.rg) r = decide ((initTMConfig M N T x).head = p))
    (fun _ _ _ r hr hext hp x => (hext.evalRawRef r hr x).trans (hp x))
    (fun p s_cur _ =>
      let res := pushRaw s_cur (.const (decide (p.val = 0))) trivial
      ⟨res.1, res.2.1, res.2.2.1, by rw [res.2.2.2.1], fun x => by
        rw [res.2.2.2.2 x]; apply bool_eq_of_true_iff
        exact ⟨fun h => decide_eq_true (Fin.ext (of_decide_eq_true h).symm),
               fun h => decide_eq_true (congrArg Fin.val (of_decide_eq_true h)).symm⟩⟩)
  let prB := buildFinInv hdB.1.1 W 1
    (fun p s_cur r => ∀ x, evalRawRef x (evalRev x s_cur.rg) r = ((initTMConfig M N T x).tape p).isSome)
    (fun _ _ _ r hr hext hp x => (hext.evalRawRef r hr x).trans (hp x))
    (fun p s_cur _ =>
      let res := pushRaw s_cur (.const (decide (p.val < N))) trivial
      ⟨res.1, res.2.1, res.2.2.1, by rw [res.2.2.2.1], fun x => by
        rw [res.2.2.2.2 x]; simp only [evalRawGate, initTMConfig]
        by_cases h : p.val < N
        · rw [dif_pos h, decide_eq_true h]; rfl
        · rw [dif_neg h]; apply bool_eq_of_true_iff; exact ⟨fun hd => absurd (of_decide_eq_true hd) h, fun hc => by cases hc⟩⟩)
  let vlB := buildFinInv prB.1.1 W 1
    (fun p s_cur r => ∀ x, evalRawRef x (evalRev x s_cur.rg) r = ((initTMConfig M N T x).tape p).getD false)
    (fun _ _ _ r hr hext hp x => (hext.evalRawRef r hr x).trans (hp x))
    (fun p s_cur _ =>
      if h : p.val < N then
        ⟨(s_cur, .inl ⟨p.val, h⟩), Extends.refl s_cur, trivial, Nat.le_succ _,
         fun x => by simp [initTMConfig, h, evalRawRef]⟩
      else
        let res := pushRaw s_cur (.const false) trivial
        ⟨res.1, res.2.1, res.2.2.1, by rw [res.2.2.2.1],
         fun x => by rw [res.2.2.2.2 x]; simp [initTMConfig, h, evalRawGate]⟩)
  let ext14 := Extends.trans hdB.2.1 (Extends.trans prB.2.1 vlB.2.1)
  let ext24 := Extends.trans prB.2.1 vlB.2.1
  refine ⟨(vlB.1.1, ⟨stB.1.2, hdB.1.2, prB.1.2, vlB.1.2⟩),
    ⟨fun q => RawRef.lt_mono _ (stB.2.2.1 q) ext14.1,
     fun p => RawRef.lt_mono _ (hdB.2.2.1 p) ext24.1,
     fun p => RawRef.lt_mono _ (prB.2.2.1 p) vlB.2.1.1, vlB.2.2.1⟩, ?_, ?_⟩
  · have hz : s0.rg.length = 0 := rfl
    have hb1 : stB.1.1.rg.length ≤ s0.rg.length + Q * 1 := stB.2.2.2.1
    have hb2 : hdB.1.1.rg.length ≤ stB.1.1.rg.length + W * 1 := hdB.2.2.2.1
    have hb3 : prB.1.1.rg.length ≤ hdB.1.1.rg.length + W * 1 := prB.2.2.2.1
    have hb4 : vlB.1.1.rg.length ≤ prB.1.1.rg.length + W * 1 := vlB.2.2.2.1
    have e1 : s0.rg.length + Q * 1 = Q := by simp [hz]
    have h1 : stB.1.1.rg.length ≤ Q := Nat.le_trans hb1 (le_of_eq e1)
    have h2 : hdB.1.1.rg.length ≤ Q + W := by omega
    have h3 : prB.1.1.rg.length ≤ Q + 2 * W := by omega
    have h4 : vlB.1.1.rg.length ≤ Q + 3 * W := by omega
    have hW1 : 1 ≤ W := by have hW : W = N + T + 1 := rfl; omega
    have hQW : Q + 3 * W ≤ (Q + 3) * W := by rw [Nat.add_mul]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_right Q hW1) _
    have hc : Q + 3 ≤ stepCoeff Q := by simp only [stepCoeff]; omega
    exact Nat.le_trans h4 (Nat.le_trans hQW (Nat.mul_le_mul_right W hc))
  · intro x
    exact ⟨fun q => (ext14.evalRawRef _ (stB.2.2.1 q) x).trans (stB.2.2.2.2 q x),
           fun p => (ext24.evalRawRef _ (hdB.2.2.1 p) x).trans (hdB.2.2.2.2 p x),
           fun p => (vlB.2.1.evalRawRef _ (prB.2.2.1 p) x).trans (prB.2.2.2.2 p x),
           fun p => vlB.2.2.2.2 p x⟩

private def decodeSym : Fin 3 → Option Bool
  | ⟨0, _⟩ => none | ⟨1, _⟩ => some false | ⟨2, _⟩ => some true
private def encodeSym : Option Bool → Fin 3
  | none => ⟨0, by decide⟩ | some false => ⟨1, by decide⟩ | some true => ⟨2, by decide⟩
private theorem decode_encodeSym (s : Option Bool) : decodeSym (encodeSym s) = s := by
  cases s with | none => rfl | some b => cases b <;> rfl

private def filterPairs {Q n : Nat} (P : Fin Q → Option Bool → Bool)
    (conds : Fin (3 * Q) → RawRef n) : (k : Nat) → k ≤ 3 * Q → List (RawRef n)
  | 0, _     => []
  | k + 1, hk =>
    let q : Fin Q := ⟨k / 3, Nat.div_lt_of_lt_mul hk⟩
    let s : Fin 3 := ⟨k % 3, Nat.mod_lt k (by decide)⟩
    if P q (decodeSym s) then conds ⟨k, hk⟩ :: filterPairs P conds k (Nat.le_of_succ_le hk)
    else filterPairs P conds k (Nat.le_of_succ_le hk)

private theorem filterPairs_length {Q n : Nat} (P : Fin Q → Option Bool → Bool)
    (conds : Fin (3 * Q) → RawRef n) (k : Nat) (hk : k ≤ 3 * Q) :
    (filterPairs P conds k hk).length ≤ k := by
  induction k with
  | zero => simp [filterPairs]
  | succ k ih =>
    simp only [filterPairs]; split
    · exact Nat.succ_le_succ (ih (Nat.le_of_succ_le hk))
    · exact Nat.le_trans (ih (Nat.le_of_succ_le hk)) (Nat.le_succ k)

private theorem filterPairs_mem {Q n : Nat} (P : Fin Q → Option Bool → Bool)
    (conds : Fin (3 * Q) → RawRef n) (k : Nat) (hk : k ≤ 3 * Q) (r : RawRef n) :
    r ∈ filterPairs P conds k hk → ∃ idx : Fin (3 * Q), conds idx = r := by
  induction k with
  | zero => intro h; cases h
  | succ k ih =>
    intro h; simp only [filterPairs] at h; split at h
    · cases h with
      | head _ => exact ⟨⟨k, hk⟩, rfl⟩
      | tail _ htail => exact ih (Nat.le_of_succ_le hk) htail
    · exact ih (Nat.le_of_succ_le hk) h

private theorem filterPairs_any {Q n : Nat} (P : Fin Q → Option Bool → Bool)
    (conds : Fin (3 * Q) → RawRef n) (k : Nat) (hk : k ≤ 3 * Q) (eval : RawRef n → Bool) :
    (filterPairs P conds k hk).any eval = true ↔
    ∃ idx : Fin (3 * Q), idx.val < k ∧
      P ⟨idx.val / 3, Nat.div_lt_of_lt_mul idx.isLt⟩
        (decodeSym ⟨idx.val % 3, Nat.mod_lt idx.val (by decide)⟩) = true ∧
      eval (conds idx) = true := by
  induction k with
  | zero => exact ⟨(fun h => by cases h), fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    simp only [filterPairs]
    cases hP : P ⟨k / 3, Nat.div_lt_of_lt_mul hk⟩
                    (decodeSym ⟨k % 3, Nat.mod_lt k (by decide)⟩)
    · rw [if_neg (by decide)]; constructor
      · intro ht; rcases (ih (Nat.le_of_succ_le hk)).mp ht with ⟨idx, hlt, h1, h2⟩
        exact ⟨idx, Nat.lt_succ_of_lt hlt, h1, h2⟩
      · rintro ⟨idx, hlt, h1, h2⟩
        have hne : idx.val ≠ k := fun heq => by
          have hs : P ⟨k / 3, Nat.div_lt_of_lt_mul hk⟩
              (decodeSym ⟨k % 3, Nat.mod_lt k (by decide)⟩) = true := by
            have hidx : idx = (⟨k, hk⟩ : Fin (3 * Q)) := Fin.ext heq
            rw [hidx] at h1
            exact h1
          rw [hP] at hs; cases hs
        exact (ih (Nat.le_of_succ_le hk)).mpr ⟨idx, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hne, h1, h2⟩
    · rw [if_pos rfl, List.any_cons]; constructor
      · intro h
        cases he : eval (conds ⟨k, hk⟩)
        · rw [he, Bool.false_or] at h
          rcases (ih (Nat.le_of_succ_le hk)).mp h with ⟨idx, hlt, h1, h2⟩
          exact ⟨idx, Nat.lt_succ_of_lt hlt, h1, h2⟩
        · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, hP, he⟩
      · rintro ⟨idx, hlt, h1, h2⟩
        by_cases heq : idx.val = k
        · have hidx : idx = ⟨k, hk⟩ := Fin.ext heq; rw [← hidx, h2, Bool.true_or]
        · rw [(ih (Nat.le_of_succ_le hk)).mpr ⟨idx, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) heq, h1, h2⟩,
              Bool.or_true]

private def buildStepLayer (M : TM) (N T : Nat) (s : CSt N)
    (L : LayerRefs (M.q + 1) (N + T + 1) N) (hwf : LayerWF s L) :
    { p : CSt N × LayerRefs (M.q + 1) (N + T + 1) N //
      Extends s p.1 ∧ LayerWF p.1 p.2 ∧
      p.1.rg.length ≤ s.rg.length + stepCoeff (M.q + 1) * (N + T + 1) ∧
      (∀ cfg x, LayerMatches s L cfg x → LayerMatches p.1 p.2 (tmStep M (N + T + 1) cfg) x) } :=
  let Q := M.q + 1; let W := N + T + 1
  let cpTerms := buildFinInv s W 1
    (fun p s_cur r => ∀ cfg x, LayerMatches s L cfg x →
      evalRawRef x (evalRev x s_cur.rg) r = (decide (cfg.head = p) && (cfg.tape p).isSome))
    (fun _ _ _ r hr hext hp cfg x hm => (hext.evalRawRef r hr x).trans (hp cfg x hm))
    (fun p s_cur hext =>
      let res := pushRaw s_cur (.and (L.head p) (L.pres p))
        ⟨RawRef.lt_mono _ (hwf.2.1 p) hext.1, RawRef.lt_mono _ (hwf.2.2.1 p) hext.1⟩
      ⟨res.1, res.2.1, res.2.2.1, by rw [res.2.2.2.1], fun cfg x hm => by
        rw [res.2.2.2.2 x]; have hm' := hm.mono hwf hext; simp only [evalRawGate, hm'.2.1 p, hm'.2.2.1 p]⟩)
  let cpOr := buildOrList cpTerms.1.1 (finToList W cpTerms.1.2) (fun r hr => by
    rcases finToList_mem W cpTerms.1.2 r hr with ⟨p, rfl⟩; exact cpTerms.2.2.1 p)
  let curPres := cpOr.1.2; let ext02 := Extends.trans cpTerms.2.1 cpOr.2.1; let hwf2 := hwf.mono ext02
  let cvTerms := buildFinInv cpOr.1.1 W 1
    (fun p s_cur r => ∀ cfg x, LayerMatches s L cfg x →
      evalRawRef x (evalRev x s_cur.rg) r = (decide (cfg.head = p) && (cfg.tape p).getD false))
    (fun _ _ _ r hr hext hp cfg x hm => (hext.evalRawRef r hr x).trans (hp cfg x hm))
    (fun p s_cur hext =>
      let res := pushRaw s_cur (.and (L.head p) (L.val p))
        ⟨RawRef.lt_mono _ (hwf2.2.1 p) hext.1, RawRef.lt_mono _ (hwf2.2.2.2 p) hext.1⟩
      ⟨res.1, res.2.1, res.2.2.1, by rw [res.2.2.2.1], fun cfg x hm => by
        rw [res.2.2.2.2 x]; have hm' := hm.mono hwf (Extends.trans ext02 hext); simp only [evalRawGate, hm'.2.1 p, hm'.2.2.2 p]⟩)
  let cvOr := buildOrList cvTerms.1.1 (finToList W cvTerms.1.2) (fun r hr => by
    rcases finToList_mem W cvTerms.1.2 r hr with ⟨p, rfl⟩; exact cvTerms.2.2.1 p)
  let s4 := cvOr.1.1; let curVal := cvOr.1.2
  let ext24 := Extends.trans cvTerms.2.1 cvOr.2.1; let ext04 := Extends.trans ext02 ext24
  let hcurPres_s4 : curPres.lt s4.rg.length := RawRef.lt_mono _ cpOr.2.2.1 ext24.1
  let gSym0 := pushRaw s4 (.not curPres) hcurPres_s4
  let gNotV := pushRaw gSym0.1.1 (.not curVal) (RawRef.lt_mono _ cvOr.2.2.1 gSym0.2.1.1)
  let gSym1 := pushRaw gNotV.1.1 (.and curPres gNotV.1.2)
    ⟨RawRef.lt_mono _ hcurPres_s4 (Extends.trans gSym0.2.1 gNotV.2.1).1, gNotV.2.2.1⟩
  let gSym2 := pushRaw gSym1.1.1 (.and curPres curVal)
    ⟨RawRef.lt_mono _ hcurPres_s4 (Extends.trans gSym0.2.1 (Extends.trans gNotV.2.1 gSym1.2.1)).1,
     RawRef.lt_mono _ cvOr.2.2.1 (Extends.trans gSym0.2.1 (Extends.trans gNotV.2.1 gSym1.2.1)).1⟩
  let s5 := gSym2.1.1
  let ext45 := Extends.trans gSym0.2.1 (Extends.trans gNotV.2.1 (Extends.trans gSym1.2.1 gSym2.2.1))
  let ext05 := Extends.trans ext04 ext45
  let symRef : Fin 3 → RawRef N
    | ⟨0, _⟩ => gSym0.1.2 | ⟨1, _⟩ => gSym1.1.2 | ⟨2, _⟩ => gSym2.1.2
  let hsym_wf : ∀ i : Fin 3, (symRef i).lt s5.rg.length := fun i => by
    match i with
    | ⟨0, _⟩ => exact RawRef.lt_mono _ gSym0.2.2.1 (Extends.trans gNotV.2.1 (Extends.trans gSym1.2.1 gSym2.2.1)).1
    | ⟨1, _⟩ => exact RawRef.lt_mono _ gSym1.2.2.1 gSym2.2.1.1
    | ⟨2, _⟩ => exact gSym2.2.2.1
  let hcurPres_eq : ∀ cfg x, LayerMatches s L cfg x → evalRawRef x (evalRev x s4.rg) curPres = (cfg.tape cfg.head).isSome := by
    intro cfg x hm; rw [ext24.evalRawRef curPres cpOr.2.2.1 x, cpOr.2.2.2.2 x]
    apply bool_eq_of_true_iff; constructor
    · intro h; rcases (finToList_any W cpTerms.1.2 _).mp h with ⟨p, hp⟩
      rw [cpTerms.2.2.2.2 p cfg x hm] at hp
      cases hd : decide (cfg.head = p)
      · rw [hd, Bool.false_and] at hp; cases hp
      · rw [hd, Bool.true_and] at hp; rw [of_decide_eq_true hd]; exact hp
    · intro hs; apply (finToList_any W cpTerms.1.2 _).mpr
      refine ⟨cfg.head, ?_⟩; rw [cpTerms.2.2.2.2 cfg.head cfg x hm, decide_eq_true rfl, Bool.true_and]; exact hs
  let hcurVal_eq : ∀ cfg x, LayerMatches s L cfg x → evalRawRef x (evalRev x s4.rg) curVal = (cfg.tape cfg.head).getD false := by
    intro cfg x hm; rw [cvOr.2.2.2.2 x]
    apply bool_eq_of_true_iff; constructor
    · intro h; rcases (finToList_any W cvTerms.1.2 _).mp h with ⟨p, hp⟩
      rw [cvTerms.2.2.2.2 p cfg x hm] at hp
      cases hd : decide (cfg.head = p)
      · rw [hd, Bool.false_and] at hp; cases hp
      · rw [hd, Bool.true_and] at hp; rw [of_decide_eq_true hd]; exact hp
    · intro hv; apply (finToList_any W cvTerms.1.2 _).mpr
      refine ⟨cfg.head, ?_⟩; rw [cvTerms.2.2.2.2 cfg.head cfg x hm, decide_eq_true rfl, Bool.true_and]; exact hv
  let hsym_eq : ∀ (si : Fin 3) cfg x, LayerMatches s L cfg x →
      evalRawRef x (evalRev x s5.rg) (symRef si) = decide (cfg.tape cfg.head = decodeSym si) := by
    intro si cfg x hm; have hp := hcurPres_eq cfg x hm; have hv := hcurVal_eq cfg x hm
    match si with
    | ⟨0, _⟩ =>
      rw [(Extends.trans gNotV.2.1 (Extends.trans gSym1.2.1 gSym2.2.1)).evalRawRef _ gSym0.2.2.1 x,
          gSym0.2.2.2.2 x, evalRawGate, hp]; cases cfg.tape cfg.head <;> rfl
    | ⟨1, _⟩ =>
      rw [gSym2.2.1.evalRawRef _ gSym1.2.2.1 x, gSym1.2.2.2.2 x, evalRawGate,
          (Extends.trans gSym0.2.1 gNotV.2.1).evalRawRef _ hcurPres_s4 x, hp, gNotV.2.2.2.2 x,
          evalRawGate, gSym0.2.1.evalRawRef _ cvOr.2.2.1 x, hv]
      cases ht : cfg.tape cfg.head with | none => rfl | some b => cases b <;> rfl
    | ⟨2, _⟩ =>
      rw [gSym2.2.2.2.2 x, evalRawGate,
          (Extends.trans gSym0.2.1 (Extends.trans gNotV.2.1 gSym1.2.1)).evalRawRef _ hcurPres_s4 x,
          (Extends.trans gSym0.2.1 (Extends.trans gNotV.2.1 gSym1.2.1)).evalRawRef _ cvOr.2.2.1 x, hp, hv]
      cases ht : cfg.tape cfg.head with | none => rfl | some b => cases b <;> rfl
  let hwf5 := hwf.mono ext05
  let condsB := buildFinInv s5 (3 * Q) 1
    (fun idx s_cur r => ∀ cfg x, LayerMatches s L cfg x →
      evalRawRef x (evalRev x s_cur.rg) r =
        (decide (cfg.state = ⟨idx.val / 3, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact idx.isLt)⟩) &&
         decide (cfg.tape cfg.head = decodeSym ⟨idx.val % 3, Nat.mod_lt idx.val (by decide)⟩)))
    (fun _ _ _ r hr hext hp cfg x hm => (hext.evalRawRef r hr x).trans (hp cfg x hm))
    (fun idx s_cur hext =>
      let q : Fin Q := ⟨idx.val / 3, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact idx.isLt)⟩
      let si : Fin 3 := ⟨idx.val % 3, Nat.mod_lt idx.val (by decide)⟩
      let res := pushRaw s_cur (.and (L.state q) (symRef si))
        ⟨RawRef.lt_mono _ (hwf5.1 q) hext.1, RawRef.lt_mono _ (hsym_wf si) hext.1⟩
      ⟨res.1, res.2.1, res.2.2.1, by rw [res.2.2.2.1], fun cfg x hm => by
        rw [res.2.2.2.2 x]; have hm' := hm.mono hwf (Extends.trans ext05 hext)
        have hsq := (hext.evalRawRef (symRef si) (hsym_wf si) x).trans (hsym_eq si cfg x hm)
        simp only [evalRawGate, hm'.1 q, hsq]⟩)
  let s6 := condsB.1.1; let conds := condsB.1.2; let ext06 := Extends.trans ext05 condsB.2.1
  let runLookup := fun (s_in : CSt N) (hext : Extends s6 s_in) (P : Fin Q → Option Bool → Bool) =>
    let lst := filterPairs P conds (3 * Q) (Nat.le_refl _)
    let orRes := buildOrList s_in lst (fun r hr => by
      rcases filterPairs_mem P conds (3 * Q) (Nat.le_refl _) r hr with ⟨idx, rfl⟩
      exact RawRef.lt_mono _ (condsB.2.2.1 idx) hext.1)
    ⟨orRes.1, orRes.2.1, orRes.2.2.1,
     Nat.le_trans orRes.2.2.2.1 (Nat.add_le_add_right (Nat.add_le_add_left (filterPairs_length P conds (3 * Q) (Nat.le_refl _)) _) 1),
     fun cfg x hm => by
       rw [orRes.2.2.2.2 x]; apply bool_eq_of_true_iff; constructor
       · intro h; rcases (filterPairs_any P conds (3 * Q) (Nat.le_refl _) _).mp h with ⟨idx, _, hP, hev⟩
         have hc := (hext.evalRawRef (conds idx) (condsB.2.2.1 idx) x).symm.trans hev
         rw [condsB.2.2.2.2 idx cfg x hm] at hc
         cases hs : decide (cfg.state = ⟨idx.val / 3, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact idx.isLt)⟩)
         · rw [hs, Bool.false_and] at hc; cases hc
         · cases ht : decide (cfg.tape cfg.head = decodeSym ⟨idx.val % 3, Nat.mod_lt idx.val (by decide)⟩)
           · rw [hs, ht] at hc; cases hc
           · rw [of_decide_eq_true hs, of_decide_eq_true ht]; exact hP
       · intro hP; apply (filterPairs_any P conds (3 * Q) (Nat.le_refl _) _).mpr
         let si := encodeSym (cfg.tape cfg.head); let idxVal := 3 * cfg.state.val + si.val
         have hlt : idxVal < 3 * Q := by
           have h2 : 3 * cfg.state.val + si.val < 3 * cfg.state.val + 3 := Nat.add_lt_add_left si.isLt _
           have h3 : 3 * cfg.state.val + 3 = 3 * (cfg.state.val + 1) := by rw [Nat.mul_succ]
           exact Nat.lt_of_lt_of_le (h3 ▸ h2) (Nat.mul_le_mul_left 3 cfg.state.isLt)
         have hdiv : idxVal / 3 = cfg.state.val := by
           rw [Nat.mul_add_div (by decide : 0 < 3), Nat.div_eq_of_lt si.isLt, Nat.add_zero]
         have hmod : idxVal % 3 = si.val := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt si.isLt]
         have hq : (⟨idxVal / 3, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)⟩ : Fin Q) = cfg.state := Fin.ext hdiv
         have hs : decodeSym ⟨idxVal % 3, Nat.mod_lt idxVal (by decide)⟩ = cfg.tape cfg.head := by
           have hs' : (⟨idxVal % 3, Nat.mod_lt idxVal (by decide)⟩ : Fin 3) = si := Fin.ext hmod
           rw [hs']; exact decode_encodeSym _
         refine ⟨⟨idxVal, hlt⟩, hlt, ?_, ?_⟩
         · rw [hq, hs]; exact hP
         · rw [hext.evalRawRef (conds ⟨idxVal, hlt⟩) (condsB.2.2.1 ⟨idxVal, hlt⟩) x,
               condsB.2.2.2.2 ⟨idxVal, hlt⟩ cfg x hm, hq, hs, decide_eq_true rfl, decide_eq_true rfl]; rfl⟩
  let nStateB := buildFinInv s6 Q (3 * Q + 1)
    (fun q' s_cur r => ∀ cfg x, LayerMatches s L cfg x →
      evalRawRef x (evalRev x s_cur.rg) r = decide ((tmStep M W cfg).state = q'))
    (fun _ _ _ r hr hext hp cfg x hm => (hext.evalRawRef r hr x).trans (hp cfg x hm))
    (fun q' s_cur hext =>
      let res := runLookup s_cur hext (fun q sym => decide ((M.delta q sym).1 = q'))
      ⟨res.1, res.2.1, res.2.2.1, res.2.2.2.1, fun cfg x hm => by rw [res.2.2.2.2 cfg x hm]; rfl⟩)
  let wpRes := runLookup nStateB.1.1 nStateB.2.1 (fun q sym => (M.delta q sym).2.1.isSome)
  let wvRes := runLookup wpRes.1.1 (Extends.trans nStateB.2.1 wpRes.2.1) (fun q sym => (M.delta q sym).2.1.getD false)
  let mLRes := runLookup wvRes.1.1 (Extends.trans nStateB.2.1 (Extends.trans wpRes.2.1 wvRes.2.1)) (fun q sym => decide ((M.delta q sym).2.2 = .left))
  let mSRes := runLookup mLRes.1.1 (Extends.trans nStateB.2.1 (Extends.trans wpRes.2.1 (Extends.trans wvRes.2.1 mLRes.2.1))) (fun q sym => decide ((M.delta q sym).2.2 = .stay))
  let mRRes := runLookup mSRes.1.1 (Extends.trans nStateB.2.1 (Extends.trans wpRes.2.1 (Extends.trans wvRes.2.1 (Extends.trans mLRes.2.1 mSRes.2.1)))) (fun q sym => decide ((M.delta q sym).2.2 = .right))
  let s8 := mRRes.1.1
  let ext78 := Extends.trans wpRes.2.1 (Extends.trans wvRes.2.1 (Extends.trans mLRes.2.1 (Extends.trans mSRes.2.1 mRRes.2.1)))
  let ext08 := Extends.trans ext06 (Extends.trans nStateB.2.1 ext78)
  let hwf8 := hwf.mono ext08
  let writePres := wpRes.1.2; let writeVal := wvRes.1.2; let moveL := mLRes.1.2; let moveS := mSRes.1.2; let moveR := mRRes.1.2
  let hwp_wf : writePres.lt s8.rg.length := RawRef.lt_mono _ wpRes.2.2.1 (Extends.trans wvRes.2.1 (Extends.trans mLRes.2.1 (Extends.trans mSRes.2.1 mRRes.2.1))).1
  let hwv_wf : writeVal.lt s8.rg.length  := RawRef.lt_mono _ wvRes.2.2.1 (Extends.trans mLRes.2.1 (Extends.trans mSRes.2.1 mRRes.2.1)).1
  let hmL_wf : moveL.lt s8.rg.length     := RawRef.lt_mono _ mLRes.2.2.1 (Extends.trans mSRes.2.1 mRRes.2.1).1
  let hmS_wf : moveS.lt s8.rg.length     := RawRef.lt_mono _ mSRes.2.2.1 mRRes.2.1.1
  let hmR_wf : moveR.lt s8.rg.length     := mRRes.2.2.1
  let nHeadB := buildFinInv s8 W 10
    (fun p s_cur r => ∀ cfg x, LayerMatches s L cfg x → evalRawRef x (evalRev x s_cur.rg) r = decide ((tmStep M W cfg).head = p))
    (fun _ _ _ r hr hext hp cfg x hm => (hext.evalRawRef r hr x).trans (hp cfg x hm))
    (fun p s_cur hext =>
      let hp_cur := RawRef.lt_mono _ (hwf8.2.1 p) hext.1
      let leftStep : { q : CSt N × RawRef N // Extends s_cur q.1 ∧ q.2.lt q.1.rg.length ∧ q.1.rg.length ≤ s_cur.rg.length + 1 ∧
          (∀ cfg x, LayerMatches s L cfg x → evalRawRef x (evalRev x q.1.rg) q.2 =
            decide ((if _ : cfg.head.val = 0 then cfg.head else ⟨cfg.head.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) cfg.head.isLt⟩) = p)) } :=
        if hp0 : p.val = 0 then
          if h1W : 1 < W then
            let res := pushRaw s_cur (.or (L.head p) (L.head ⟨1, h1W⟩)) ⟨hp_cur, RawRef.lt_mono _ (hwf8.2.1 ⟨1, h1W⟩) hext.1⟩
            ⟨res.1, res.2.1, res.2.2.1, by rw [res.2.2.2.1], fun cfg x hm => by
              rw [res.2.2.2.2 x]; have hm' := hm.mono hwf (Extends.trans ext08 hext); simp only [evalRawGate, hm'.2.1 p, hm'.2.1 ⟨1, h1W⟩]
              apply bool_eq_of_true_iff; constructor
              · intro h; cases hL : decide (cfg.head = p)
                · rw [hL, Bool.false_or] at h; have h1 := of_decide_eq_true h
                  have hne0 : cfg.head.val ≠ 0 := by rw [h1]; exact Nat.succ_ne_zero 0
                  rw [dif_neg hne0]; apply decide_eq_true (Fin.ext (by rw [h1]; exact hp0.symm))
                · have heq := of_decide_eq_true hL; have h0 : cfg.head.val = 0 := (congrArg Fin.val heq).trans hp0
                  rw [dif_pos h0]; exact hL
              · intro h; have heq := of_decide_eq_true h
                by_cases h0 : cfg.head.val = 0
                · rw [dif_pos h0] at heq; rw [decide_eq_true heq, Bool.true_or]
                · rw [dif_neg h0] at heq; have h1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
                  rw [(congrArg Fin.val heq).trans hp0] at h1
                  rw [decide_eq_true (Fin.ext h1.symm), Bool.or_true]⟩
          else
            ⟨(s_cur, L.head p), Extends.refl s_cur, hp_cur, Nat.le_succ _, fun cfg x hm => by
              have hm' := hm.mono hwf (Extends.trans ext08 hext); rw [hm'.2.1 p]
              have hW1 : cfg.head.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt (fun hgt => h1W (Nat.lt_of_lt_of_le hgt cfg.head.isLt)))
              rw [dif_pos hW1]⟩
        else if hp1 : p.val + 1 < W then
          ⟨(s_cur, L.head ⟨p.val + 1, hp1⟩), Extends.refl s_cur, RawRef.lt_mono _ (hwf8.2.1 ⟨p.val + 1, hp1⟩) hext.1, Nat.le_succ _, fun cfg x hm => by
            have hm' := hm.mono hwf (Extends.trans ext08 hext); rw [hm'.2.1 ⟨p.val + 1, hp1⟩]
            apply bool_eq_of_true_iff; constructor
            · intro h; have heq := of_decide_eq_true h
              have hne0 : cfg.head.val ≠ 0 := by rw [heq]; exact Nat.succ_ne_zero _
              rw [dif_neg hne0]; apply decide_eq_true (Fin.ext (by rw [heq]; rfl))
            · intro h; have heq := of_decide_eq_true h
              by_cases h0 : cfg.head.val = 0
              · rw [dif_pos h0] at heq; exact absurd ((congrArg Fin.val heq).symm.trans h0) hp0
              · rw [dif_neg h0] at heq; have hadd := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
                rw [congrArg Fin.val heq] at hadd; exact decide_eq_true (Fin.ext hadd.symm)⟩
        else
          let res := pushRaw s_cur (.const false) trivial
          ⟨res.1, res.2.1, res.2.2.1, by rw [res.2.2.2.1], fun cfg x _ => by
            rw [res.2.2.2.2 x]; simp only [evalRawGate]
            apply bool_eq_of_true_iff; constructor
            · intro hf; cases hf
            · intro h; have heq := of_decide_eq_true h
              by_cases h0 : cfg.head.val = 0
              · rw [dif_pos h0] at heq; exact absurd ((congrArg Fin.val heq).symm.trans h0) hp0
              · rw [dif_neg h0] at heq; have hadd := Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)
                rw [congrArg Fin.val heq] at hadd; exact absurd (hadd ▸ cfg.head.isLt) hp1⟩
      let s_a := leftStep.1.1
      let rightStep : { q : CSt N × RawRef N // Extends s_a q.1 ∧ q.2.lt q.1.rg.length ∧ q.1.rg.length ≤ s_a.rg.length + 2 ∧
          (∀ cfg x, LayerMatches s L cfg x → evalRawRef x (evalRev x q.1.rg) q.2 =
            decide ((if hR : cfg.head.val + 1 < W then ⟨cfg.head.val + 1, hR⟩ else cfg.head) = p)) } :=
        let prevStep : { q : CSt N × RawRef N // Extends s_a q.1 ∧ q.2.lt q.1.rg.length ∧ q.1.rg.length ≤ s_a.rg.length + 1 ∧
            (∀ cfg x, LayerMatches s L cfg x → evalRawRef x (evalRev x q.1.rg) q.2 = decide (cfg.head.val + 1 = p.val)) } :=
          if hppos : 0 < p.val then
            let pm1 : Fin W := ⟨p.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.isLt⟩
            ⟨(s_a, L.head pm1), Extends.refl s_a, RawRef.lt_mono _ (hwf8.2.1 pm1) (Extends.trans hext leftStep.2.1).1,
             Nat.le_succ _, fun cfg x hm => by
              have hm' := hm.mono hwf (Extends.trans ext08 (Extends.trans hext leftStep.2.1))
              rw [hm'.2.1 pm1]; apply bool_eq_of_true_iff; constructor
              · intro h; exact decide_eq_true (by rw [congrArg Fin.val (of_decide_eq_true h)]; exact Nat.sub_add_cancel hppos)
              · intro h; exact decide_eq_true (Fin.ext (by rw [← of_decide_eq_true h]; rfl))⟩
          else
            let res := pushRaw s_a (.const false) trivial
            ⟨res.1, res.2.1, res.2.2.1, by rw [res.2.2.2.1], fun cfg x _ => by
              rw [res.2.2.2.2 x]; simp only [evalRawGate]
              apply bool_eq_of_true_iff; constructor
              · intro hf; cases hf
              · intro h; have hp0 : p.val = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hppos)
                rw [hp0] at h; exact absurd (of_decide_eq_true h) (Nat.succ_ne_zero _)⟩
        if hlast : p.val + 1 = W then
          let res := pushRaw prevStep.1.1 (.or (L.head p) prevStep.1.2)
            ⟨RawRef.lt_mono _ hp_cur (Extends.trans leftStep.2.1 prevStep.2.1).1, prevStep.2.2.1⟩
          ⟨res.1, Extends.trans prevStep.2.1 res.2.1, res.2.2.1, by rw [res.2.2.2.1]; exact Nat.succ_le_succ prevStep.2.2.2.1,
           fun cfg x hm => by
             rw [res.2.2.2.2 x]
             have hm' := hm.mono hwf (Extends.trans ext08 (Extends.trans hext (Extends.trans leftStep.2.1 prevStep.2.1)))
             simp only [evalRawGate, hm'.2.1 p, prevStep.2.2.2.2 cfg x hm]
             apply bool_eq_of_true_iff; constructor
             · intro h; cases hc : decide (cfg.head = p)
               · rw [hc, Bool.false_or] at h; have h1 := of_decide_eq_true h
                 by_cases hlt : cfg.head.val + 1 < W
                 · rw [dif_pos hlt]; exact decide_eq_true (Fin.ext h1)
                 · rw [dif_neg hlt]; rw [h1] at hlt; exact absurd (hlast ▸ Nat.lt_succ_self _) hlt
               · have heq := of_decide_eq_true hc
                 by_cases hlt : cfg.head.val + 1 < W
                 · rw [heq] at hlt; exact absurd hlast (Nat.ne_of_lt hlt)
                 · rw [dif_neg hlt]; exact hc
             · intro h; have heq := of_decide_eq_true h
               by_cases hlt : cfg.head.val + 1 < W
               · rw [dif_pos hlt] at heq; rw [decide_eq_true (congrArg Fin.val heq), Bool.or_true]
               · rw [dif_neg hlt] at heq; rw [decide_eq_true heq, Bool.true_or]⟩
        else
          ⟨prevStep.1, prevStep.2.1, prevStep.2.2.1, Nat.le_trans prevStep.2.2.2.1 (Nat.le_add_right _ 1),
           fun cfg x hm => by
             rw [prevStep.2.2.2.2 cfg x hm]; apply bool_eq_of_true_iff; constructor
             · intro h; have h1 := of_decide_eq_true h; have hlt : cfg.head.val + 1 < W := by rw [h1]; exact p.isLt
               rw [dif_pos hlt]; exact decide_eq_true (Fin.ext h1)
             · intro h; have heq := of_decide_eq_true h
               by_cases hlt : cfg.head.val + 1 < W
               · rw [dif_pos hlt] at heq; exact decide_eq_true (congrArg Fin.val heq)
               · rw [dif_neg hlt] at heq; have hcw : cfg.head.val + 1 = W := Nat.le_antisymm cfg.head.isLt (Nat.le_of_not_lt hlt)
                 rw [heq] at hcw; exact absurd hcw hlast⟩
      let s_b := rightStep.1.1; let ext_cur_b := Extends.trans leftStep.2.1 rightStep.2.1
      let g1 := pushRaw s_b (.and moveL leftStep.1.2)
        ⟨RawRef.lt_mono _ hmL_wf (Extends.trans hext ext_cur_b).1, RawRef.lt_mono _ leftStep.2.2.1 rightStep.2.1.1⟩
      let g2 := pushRaw g1.1.1 (.and moveS (L.head p))
        ⟨RawRef.lt_mono _ hmS_wf (Extends.trans hext (Extends.trans ext_cur_b g1.2.1)).1,
         RawRef.lt_mono _ hp_cur (Extends.trans ext_cur_b g1.2.1).1⟩
      let g3 := pushRaw g2.1.1 (.and moveR rightStep.1.2)
        ⟨RawRef.lt_mono _ hmR_wf (Extends.trans hext (Extends.trans ext_cur_b (Extends.trans g1.2.1 g2.2.1))).1,
         RawRef.lt_mono _ rightStep.2.2.1 (Extends.trans g1.2.1 g2.2.1).1⟩
      let g4 := pushRaw g3.1.1 (.or g1.1.2 g2.1.2)
        ⟨RawRef.lt_mono _ g1.2.2.1 (Extends.trans g2.2.1 g3.2.1).1, RawRef.lt_mono _ g2.2.2.1 g3.2.1.1⟩
      let g5 := pushRaw g4.1.1 (.or g4.1.2 g3.1.2) ⟨g4.2.2.1, RawRef.lt_mono _ g3.2.2.1 g4.2.1.1⟩
      refine ⟨g5.1, Extends.trans ext_cur_b (Extends.trans g1.2.1 (Extends.trans g2.2.1 (Extends.trans g3.2.1 (Extends.trans g4.2.1 g5.2.1)))),
        g5.2.2.1, ?_, fun cfg x hm => ?_⟩
      · rw [g5.2.2.2.1, g4.2.2.2.1, g3.2.2.2.1, g2.2.2.2.1, g1.2.2.2.1]
        have hsum := Nat.add_le_add_right (Nat.le_trans rightStep.2.2.2.1 (Nat.add_le_add_right leftStep.2.2.2.1 2)) 5
        exact Nat.le_trans hsum (by rw [Nat.add_assoc s_cur.rg.length 1 2, Nat.add_assoc s_cur.rg.length]
                                   exact Nat.add_le_add_left (by decide : 1 + (2 + 5) ≤ 10) s_cur.rg.length)
      · have hL8 : evalRawRef x (evalRev x s8.rg) moveL = decide ((M.delta cfg.state (cfg.tape cfg.head)).2.2 = .left) :=
          (Extends.trans mSRes.2.1 mRRes.2.1).evalRawRef moveL mLRes.2.2.1 x |>.trans (mLRes.2.2.2.2 cfg x hm)
        have hS8 : evalRawRef x (evalRev x s8.rg) moveS = decide ((M.delta cfg.state (cfg.tape cfg.head)).2.2 = .stay) :=
          mRRes.2.1.evalRawRef moveS mSRes.2.2.1 x |>.trans (mSRes.2.2.2.2 cfg x hm)
        have hR8 : evalRawRef x (evalRev x s8.rg) moveR = decide ((M.delta cfg.state (cfg.tape cfg.head)).2.2 = .right) :=
          mRRes.2.2.2.2 cfg x hm
        have hm_b := hm.mono hwf (Extends.trans ext08 (Extends.trans hext ext_cur_b))
        rw [g5.2.2.2.2 x, evalRawGate, g4.2.1.evalRawRef _ g3.2.2.1 x, g4.2.2.2.2 x, evalRawGate,
            (Extends.trans g2.2.1 g3.2.1).evalRawRef _ g1.2.2.1 x, g3.2.1.evalRawRef _ g2.2.2.1 x,
            g1.2.2.2.2 x, g2.2.2.2.2 x, g3.2.2.2.2 x]
        simp only [evalRawGate]
        rw [(Extends.trans hext ext_cur_b).evalRawRef moveL hmL_wf x, hL8,
            rightStep.2.1.evalRawRef leftStep.1.2 leftStep.2.2.1 x, leftStep.2.2.2.2 cfg x hm,
            (Extends.trans (Extends.trans hext ext_cur_b) g1.2.1).evalRawRef moveS hmS_wf x, hS8,
            g1.2.1.evalRawRef _ (RawRef.lt_mono _ hp_cur ext_cur_b.1) x, hm_b.2.1 p,
            (Extends.trans (Extends.trans hext ext_cur_b) (Extends.trans g1.2.1 g2.2.1)).evalRawRef moveR hmR_wf x, hR8,
            (Extends.trans g1.2.1 g2.2.1).evalRawRef rightStep.1.2 rightStep.2.2.1 x, rightStep.2.2.2.2 cfg x hm]
        rcases hdelta : M.delta cfg.state (cfg.tape cfg.head) with ⟨ns, ws, d⟩
        simp only [tmStep, hdelta]
        cases d <;> simp)
  let s9 := nHeadB.1.1; let ext89 := nHeadB.2.1; let ext09 := Extends.trans ext08 ext89; let hwf9 := hwf.mono ext09
  let hwp_wf9 : writePres.lt s9.rg.length := RawRef.lt_mono _ hwp_wf ext89.1
  let hwv_wf9 : writeVal.lt s9.rg.length  := RawRef.lt_mono _ hwv_wf ext89.1
  let nPresB := buildFinInv s9 W 4
    (fun p s_cur r => ∀ cfg x, LayerMatches s L cfg x → evalRawRef x (evalRev x s_cur.rg) r = ((tmStep M W cfg).tape p).isSome)
    (fun _ _ _ r hr hext hp cfg x hm => (hext.evalRawRef r hr x).trans (hp cfg x hm))
    (fun p s_cur hext =>
      let gnh := pushRaw s_cur (.not (L.head p)) (RawRef.lt_mono _ (hwf9.2.1 p) hext.1)
      let ga  := pushRaw gnh.1.1 (.and (L.head p) writePres) ⟨RawRef.lt_mono _ (hwf9.2.1 p) (Extends.trans hext gnh.2.1).1, RawRef.lt_mono _ hwp_wf9 (Extends.trans hext gnh.2.1).1⟩
      let gb  := pushRaw ga.1.1 (.and gnh.1.2 (L.pres p)) ⟨RawRef.lt_mono _ gnh.2.2.1 ga.2.1.1, RawRef.lt_mono _ (hwf9.2.2.1 p) (Extends.trans hext (Extends.trans gnh.2.1 ga.2.1)).1⟩
      let go  := pushRaw gb.1.1 (.or ga.1.2 gb.1.2) ⟨RawRef.lt_mono _ ga.2.2.1 gb.2.1.1, gb.2.2.1⟩
      ⟨go.1, Extends.trans gnh.2.1 (Extends.trans ga.2.1 (Extends.trans gb.2.1 go.2.1)), go.2.2.1,
       by rw [go.2.2.2.1, gb.2.2.2.1, ga.2.2.2.1, gnh.2.2.2.1], fun cfg x hm => by
         have hm' := hm.mono hwf (Extends.trans ext09 hext)
         have hwp_cur : evalRawRef x (evalRev x s_cur.rg) writePres = (M.delta cfg.state (cfg.tape cfg.head)).2.1.isSome :=
           (Extends.trans (Extends.trans wvRes.2.1 (Extends.trans mLRes.2.1 (Extends.trans mSRes.2.1 mRRes.2.1)))
             (Extends.trans ext89 hext)).evalRawRef writePres wpRes.2.2.1 x |>.trans (wpRes.2.2.2.2 cfg x hm)
         rw [go.2.2.2.2 x, evalRawGate, gb.2.1.evalRawRef _ ga.2.2.1 x, ga.2.2.2.2 x, gb.2.2.2.2 x, evalRawGate, evalRawGate,
             gnh.2.1.evalRawRef _ (RawRef.lt_mono _ (hwf9.2.1 p) hext.1) x,
             gnh.2.1.evalRawRef writePres (RawRef.lt_mono _ hwp_wf9 hext.1) x,
             ga.2.1.evalRawRef _ gnh.2.2.1 x, gnh.2.2.2.2 x, evalRawGate,
             ga.2.1.evalRawRef _ (RawRef.lt_mono _ (hwf9.2.2.1 p) (Extends.trans hext gnh.2.1).1) x,
             (Extends.trans gnh.2.1 ga.2.1).evalRawRef _ (RawRef.lt_mono _ (hwf9.2.1 p) hext.1) x,
             hm'.2.1 p, hwp_cur, hm'.2.2.1 p]
         rcases hdelta : M.delta cfg.state (cfg.tape cfg.head) with ⟨ns, ws, d⟩
         simp only [tmStep, hdelta]
         by_cases hp : p = cfg.head
         · rw [if_pos hp, decide_eq_true hp.symm]; rfl
         · rw [if_neg hp]; cases hd : decide (cfg.head = p)
           · rw [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or]
           · exact absurd (of_decide_eq_true hd).symm hp⟩)
  let s10 := nPresB.1.1; let ext9_10 := nPresB.2.1; let ext0_10 := Extends.trans ext09 ext9_10; let hwf10 := hwf.mono ext0_10
  let hwv_wf10 : writeVal.lt s10.rg.length := RawRef.lt_mono _ hwv_wf9 ext9_10.1
  let nValB := buildFinInv s10 W 4
    (fun p s_cur r => ∀ cfg x, LayerMatches s L cfg x → evalRawRef x (evalRev x s_cur.rg) r = ((tmStep M W cfg).tape p).getD false)
    (fun _ _ _ r hr hext hp cfg x hm => (hext.evalRawRef r hr x).trans (hp cfg x hm))
    (fun p s_cur hext =>
      let gnh := pushRaw s_cur (.not (L.head p)) (RawRef.lt_mono _ (hwf10.2.1 p) hext.1)
      let ga  := pushRaw gnh.1.1 (.and (L.head p) writeVal) ⟨RawRef.lt_mono _ (hwf10.2.1 p) (Extends.trans hext gnh.2.1).1, RawRef.lt_mono _ hwv_wf10 (Extends.trans hext gnh.2.1).1⟩
      let gb  := pushRaw ga.1.1 (.and gnh.1.2 (L.val p)) ⟨RawRef.lt_mono _ gnh.2.2.1 ga.2.1.1, RawRef.lt_mono _ (hwf10.2.2.2 p) (Extends.trans hext (Extends.trans gnh.2.1 ga.2.1)).1⟩
      let go  := pushRaw gb.1.1 (.or ga.1.2 gb.1.2) ⟨RawRef.lt_mono _ ga.2.2.1 gb.2.1.1, gb.2.2.1⟩
      ⟨go.1, Extends.trans gnh.2.1 (Extends.trans ga.2.1 (Extends.trans gb.2.1 go.2.1)), go.2.2.1,
       by rw [go.2.2.2.1, gb.2.2.2.1, ga.2.2.2.1, gnh.2.2.2.1], fun cfg x hm => by
         have hm' := hm.mono hwf (Extends.trans ext0_10 hext)
         have hwv_cur : evalRawRef x (evalRev x s_cur.rg) writeVal = (M.delta cfg.state (cfg.tape cfg.head)).2.1.getD false :=
           (Extends.trans (Extends.trans mLRes.2.1 (Extends.trans mSRes.2.1 mRRes.2.1))
             (Extends.trans ext89 (Extends.trans ext9_10 hext))).evalRawRef writeVal wvRes.2.2.1 x |>.trans (wvRes.2.2.2.2 cfg x hm)
         rw [go.2.2.2.2 x, evalRawGate, gb.2.1.evalRawRef _ ga.2.2.1 x, ga.2.2.2.2 x, gb.2.2.2.2 x, evalRawGate, evalRawGate,
             gnh.2.1.evalRawRef _ (RawRef.lt_mono _ (hwf10.2.1 p) hext.1) x,
             gnh.2.1.evalRawRef writeVal (RawRef.lt_mono _ hwv_wf10 hext.1) x,
             ga.2.1.evalRawRef _ gnh.2.2.1 x, gnh.2.2.2.2 x, evalRawGate,
             ga.2.1.evalRawRef _ (RawRef.lt_mono _ (hwf10.2.2.2 p) (Extends.trans hext gnh.2.1).1) x,
             (Extends.trans gnh.2.1 ga.2.1).evalRawRef _ (RawRef.lt_mono _ (hwf10.2.1 p) hext.1) x,
             hm'.2.1 p, hwv_cur, hm'.2.2.2 p]
         rcases hdelta : M.delta cfg.state (cfg.tape cfg.head) with ⟨ns, ws, d⟩
         simp only [tmStep, hdelta]
         by_cases hp : p = cfg.head
         · rw [if_pos hp, decide_eq_true hp.symm]; rfl
         · rw [if_neg hp]; cases hd : decide (cfg.head = p)
           · rw [Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or]
           · exact absurd (of_decide_eq_true hd).symm hp⟩)
  let ext_out := Extends.trans ext08 (Extends.trans ext89 (Extends.trans ext9_10 nValB.2.1))
  let ext_7_11 := Extends.trans ext78 (Extends.trans ext89 (Extends.trans ext9_10 nValB.2.1))
  let ext_9_11 := Extends.trans ext9_10 nValB.2.1
  refine ⟨(nValB.1.1, ⟨nStateB.1.2, nHeadB.1.2, nPresB.1.2, nValB.1.2⟩), ext_out,
    ⟨fun q => RawRef.lt_mono _ (nStateB.2.2.1 q) ext_7_11.1,
     fun p => RawRef.lt_mono _ (nHeadB.2.2.1 p) ext_9_11.1,
     fun p => RawRef.lt_mono _ (nPresB.2.2.1 p) nValB.2.1.1, nValB.2.2.1⟩, ?_, ?_⟩
  · have hcp : cpTerms.1.1.rg.length ≤ s.rg.length + W := by simpa [Nat.mul_one] using cpTerms.2.2.2.1
    have hcpo : cpOr.1.1.rg.length ≤ cpTerms.1.1.rg.length + W + 1 := by
      have := cpOr.2.2.2.1; rw [finToList_length] at this; exact this
    have hcv : cvTerms.1.1.rg.length ≤ cpOr.1.1.rg.length + W := by simpa [Nat.mul_one] using cvTerms.2.2.2.1
    have hcvo : s4.rg.length ≤ cvTerms.1.1.rg.length + W + 1 := by
      have := cvOr.2.2.2.1; rw [finToList_length] at this; exact this
    have hs5 : s5.rg.length = s4.rg.length + 4 := by rw [gSym2.2.2.2.1, gSym1.2.2.2.1, gNotV.2.2.2.1, gSym0.2.2.2.1]
    have hs6 : s6.rg.length ≤ s5.rg.length + 3 * Q := by simpa [Nat.mul_one] using condsB.2.2.2.1
    have hs7 : nStateB.1.1.rg.length ≤ s6.rg.length + Q * (3 * Q + 1) := nStateB.2.2.2.1
    have h8a := wpRes.2.2.2.1
    have h8b := Nat.le_trans wvRes.2.2.2.1 (by rw [Nat.two_mul, ← Nat.add_assoc]; exact Nat.add_le_add_right h8a _)
    have h8c := Nat.le_trans mLRes.2.2.2.1 (by rw [Nat.succ_mul, ← Nat.add_assoc]; exact Nat.add_le_add_right h8b _)
    have h8d := Nat.le_trans mSRes.2.2.2.1 (by rw [Nat.succ_mul, ← Nat.add_assoc]; exact Nat.add_le_add_right h8c _)
    have hs8 : s8.rg.length ≤ nStateB.1.1.rg.length + 5 * (3 * Q + 1) :=
      Nat.le_trans mRRes.2.2.2.1 (by rw [Nat.succ_mul, ← Nat.add_assoc]; exact Nat.add_le_add_right h8d _)
    have h02 : cpOr.1.1.rg.length ≤ s.rg.length + 2 * W + 1 := by
      have t := Nat.le_trans hcpo (Nat.add_le_add_right (Nat.add_le_add_right hcp W) 1)
      rw [Nat.add_assoc s.rg.length, Nat.two_mul]; exact t
    have h04 : s4.rg.length ≤ s.rg.length + 4 * W + 2 := by
      have t := Nat.le_trans hcvo (Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_trans hcv (Nat.add_le_add_right h02 W)) W) 1)
      have h4w : 4 * W = 2 * W + W + W := by rw [Nat.succ_mul, Nat.succ_mul]; rfl
      simpa [Nat.add_assoc, h4w] using t
    have h05 := Nat.le_trans (Nat.le_of_eq hs5) (Nat.add_le_add_right h04 4)
    have h08 : s8.rg.length ≤ s.rg.length + 4 * W + (3 * Q * Q + 19 * Q + 11) := by
      have hq : 3 * Q + Q * (3 * Q + 1) + 5 * (3 * Q + 1) = 3 * Q * Q + 19 * Q + 5 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.mul_one, Nat.mul_assoc, show 5 * (3 * Q) = 15 * Q from by rw [← Nat.mul_assoc]]
        have hq3 : Q * (3 * Q) = 3 * Q * Q := by rw [Nat.mul_left_comm, Nat.mul_assoc]
        rw [hq3]
        have ha : 3 * Q + (3 * Q * Q + Q) + (15 * Q + 5) = 3 * Q * Q + (3 * Q + Q + 15 * Q) + 5 := by
          simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        have hb : 3 * Q + Q + 15 * Q = 19 * Q := by rw [show 3 * Q + Q = 4 * Q from by rw [Nat.succ_mul], ← Nat.add_mul]
        rw [ha, hb]
      have h58 := Nat.le_trans (Nat.le_trans hs8 (Nat.add_le_add_right (Nat.le_trans hs7 (Nat.add_le_add_right hs6 _)) _)) (Nat.add_le_add_right h05 _)
      rw [Nat.add_assoc (s.rg.length + 4 * W + 6), Nat.add_assoc, hq] at h58
      have heq : 6 + (3 * Q * Q + 19 * Q + 5) = 3 * Q * Q + 19 * Q + 11 := rfl
      rw [← Nat.add_assoc, Nat.add_assoc (s.rg.length + 4 * W), heq] at h58; exact h58
    have h8_11 : nValB.1.1.rg.length ≤ s8.rg.length + 18 * W := by
      have t := Nat.le_trans nValB.2.2.2.1 (Nat.add_le_add_right (Nat.le_trans nPresB.2.2.2.1 (Nat.add_le_add_right nHeadB.2.2.2.1 _)) _)
      have hw18 : W * 10 + W * 4 + W * 4 = 18 * W := by rw [← Nat.mul_add, ← Nat.mul_add, Nat.mul_comm]
      simpa [Nat.add_assoc, hw18] using t
    have h0_11 : nValB.1.1.rg.length ≤ s.rg.length + 22 * W + (3 * Q * Q + 19 * Q + 11) := by
      have t := Nat.le_trans h8_11 (Nat.add_le_add_right h08 _)
      have hw22 : 4 * W + (3 * Q * Q + 19 * Q + 11) + 18 * W = 22 * W + (3 * Q * Q + 19 * Q + 11) := by
        rw [Nat.add_right_comm (4 * W), ← Nat.add_mul]
      simpa [Nat.add_assoc, hw22] using t
    have hW1 : 1 ≤ W := Nat.succ_le_succ (Nat.zero_le _)
    have hcomb : 22 * W + (3 * Q * Q + 19 * Q + 11) ≤ stepCoeff Q * W := by
      have h22 : 22 * W + (3 * Q * Q + 19 * Q + 11) * W = (3 * Q * Q + 19 * Q + 33) * W := by rw [← Nat.add_mul]
      have hc : 3 * Q * Q + 19 * Q + 33 ≤ stepCoeff Q := Nat.add_le_add_left (by decide : 33 ≤ 45) _
      exact Nat.le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hW1) _) (h22 ▸ Nat.mul_le_mul_right W hc)
    exact Nat.le_trans h0_11 (Nat.add_assoc s.rg.length _ _ ▸ Nat.add_le_add_left hcomb s.rg.length)
  · intro cfg x hm
    exact ⟨fun q => (ext_7_11.evalRawRef _ (nStateB.2.2.1 q) x).trans (nStateB.2.2.2.2 q cfg x hm),
           fun p => (ext_9_11.evalRawRef _ (nHeadB.2.2.1 p) x).trans (nHeadB.2.2.2.2 p cfg x hm),
           fun p => (nValB.2.1.evalRawRef _ (nPresB.2.2.1 p) x).trans (nPresB.2.2.2.2 p cfg x hm),
           fun p => nValB.2.2.2.2 p cfg x hm⟩

private def buildRunLayers (M : TM) (N T : Nat) : (t : Nat) →
    { p : CSt N × LayerRefs (M.q + 1) (N + T + 1) N // LayerWF p.1 p.2 ∧
      p.1.rg.length ≤ (t + 1) * (stepCoeff (M.q + 1) * (N + T + 1)) ∧
      (∀ x, LayerMatches p.1 p.2 (tmRun M (N + T + 1) t (initTMConfig M N T x)) x) }
  | 0 => let r0 := buildInitLayer M N T; ⟨r0.1, r0.2.1, by simpa [Nat.one_mul] using r0.2.2.1, r0.2.2.2⟩
  | t + 1 =>
    let ih := buildRunLayers M N T t; let sr := buildStepLayer M N T ih.1.1 ih.1.2 ih.2.1
    ⟨sr.1, sr.2.2.1, by rw [Nat.succ_mul]; exact Nat.le_trans sr.2.2.2.1 (Nat.add_le_add_right ih.2.2.1 _),
     fun x => sr.2.2.2.2 _ x (ih.2.2.2 x)⟩

def tmToCircuit (M : TM) (N T : Nat) : BoolCircuit N :=
  let res := buildRunLayers M N T T
  ⟨res.1.1.rg.length, compileRev res.1.1.rg res.1.1.wf, compileRef (res.1.2.state M.accept) (res.2.1.1 M.accept)⟩

theorem tmToCircuit_sound (M : TM) (N T : Nat) (x : Fin N → Bool) :
    evalBoolCircuit (tmToCircuit M N T) x = tmAccepts M N T x := by
  unfold tmToCircuit evalBoolCircuit tmAccepts
  let res := buildRunLayers M N T T
  rw [evalRef_compileRef res.1.1.rg res.1.1.wf x (res.1.2.state M.accept) (res.2.1.1 M.accept)]
  exact (res.2.2.2 x).1 M.accept

theorem tmToCircuit_size_le (M : TM) (N T : Nat) :
    (tmToCircuit M N T).size ≤ stepCoeff (M.q + 1) * (T + 1) * (N + T + 1) := by
  unfold tmToCircuit; have h := (buildRunLayers M N T T).2.2.1
  rw [Nat.mul_assoc] at h; rw [Nat.mul_assoc]; exact Nat.le_trans h (by rw [Nat.mul_left_comm])

theorem SAT3_NotIn_P_poly_implies_not_SAT3_In_P : SAT3_NotIn_P_poly → ¬ SAT3_In_P := by
  intro hNotPoly ⟨M, c, k, hM⟩; apply hNotPoly
  let K := stepCoeff (M.q + 1); let c₁ := K * ((2 * c + 2) * (2 * c + 2))
  let c' := c₁ * 3 ^ (2 * k + 2); let k' := 4 * k + 4
  refine ⟨c', k', ?_⟩; intro n m hn hm
  let N := m * (3 * (n + 1)); let T := c * N ^ k + c; let C := tmToCircuit M N T
  have hN1 : 1 ≤ N := Nat.le_trans (Nat.le_refl 1)
    (Nat.mul_le_mul (Nat.le_trans (by decide : 1 ≤ 2) hm) (Nat.le_mul_of_pos_right 3 (Nat.succ_pos n)))
  have hN_pow : N ≤ N ^ (k + 1) := by
    rw [← Nat.pow_one N]; exact nat_pow_le_pow_exp N 1 (k + 1) hN1 (Nat.le_add_left 1 k)
  have hNk_pow := nat_pow_le_pow_exp N k (k + 1) hN1 (Nat.le_succ k)
  have h1_pow := nat_one_le_pow N (k + 1) hN1
  have hNT1 : N + T + 1 ≤ (2 * c + 2) * N ^ (k + 1) := by
    have hsum := Nat.add_le_add (Nat.add_le_add hN_pow
      (Nat.add_le_add (Nat.mul_le_mul_left c hNk_pow) (by simpa [Nat.mul_one] using Nat.mul_le_mul_left c h1_pow))) h1_pow
    have hfactor : N ^ (k + 1) + (c * N ^ (k + 1) + c * N ^ (k + 1)) + N ^ (k + 1) = (2 * c + 2) * N ^ (k + 1) := by
      have h2c : c * N ^ (k + 1) + c * N ^ (k + 1) = (2 * c) * N ^ (k + 1) := by rw [Nat.two_mul, Nat.add_mul]
      rw [h2c, Nat.add_assoc (N ^ (k + 1)), ← Nat.add_assoc (2 * c * N ^ (k + 1)),
          Nat.add_comm (N ^ (k + 1)) (2 * c * N ^ (k + 1) + N ^ (k + 1)),
          Nat.add_assoc, ← Nat.two_mul (N ^ (k + 1)), ← Nat.add_mul]
    exact Nat.le_trans hsum (Nat.le_of_eq hfactor)
  have hSize0 : C.size ≤ K * ((N + T + 1) * (N + T + 1)) := by
    have h := tmToCircuit_size_le M N T; rw [Nat.mul_assoc] at h
    exact Nat.le_trans h (Nat.mul_le_mul_left K (Nat.mul_le_mul_right _ (Nat.le_add_left (T + 1) N)))
  have hSq : (N + T + 1) * (N + T + 1) ≤ ((2 * c + 2) * (2 * c + 2)) * N ^ (2 * k + 2) := by
    have hrhs : ((2 * c + 2) * N ^ (k + 1)) * ((2 * c + 2) * N ^ (k + 1)) =
        ((2 * c + 2) * (2 * c + 2)) * N ^ (2 * k + 2) := by
      rw [Nat.mul_assoc (2 * c + 2), Nat.mul_left_comm (N ^ (k + 1)) (2 * c + 2),
          ← Nat.mul_assoc (2 * c + 2), Nat.mul_assoc ((2 * c + 2) * (2 * c + 2)),
          ← Nat.pow_add, show (k + 1) + (k + 1) = 2 * k + 2 from by
            rw [Nat.two_mul]; simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]]
    exact Nat.le_trans (Nat.mul_le_mul hNT1 hNT1) (Nat.le_of_eq hrhs)
  have hSizeN : C.size ≤ c₁ * N ^ (2 * k + 2) := by
    have t := Nat.le_trans hSize0 (Nat.mul_le_mul_left K hSq); rw [← Nat.mul_assoc] at t; exact t
  have hN_nm : N ≤ 3 * (n + m) ^ 2 := by
    have hmul := Nat.mul_le_mul (Nat.le_add_left m n)
      (Nat.mul_le_mul_left 3 (Nat.add_le_add_left (Nat.le_trans (by decide : 1 ≤ 2) hm) n))
    rw [Nat.mul_left_comm, Nat.pow_two]; exact hmul
  have hPowN : N ^ (2 * k + 2) ≤ 3 ^ (2 * k + 2) * (n + m) ^ k' := by
    have t := nat_pow_mono_base (2 * k + 2) hN_nm; rw [nat_mul_pow, nat_pow_mul] at t
    have hk : 2 * (2 * k + 2) = k' := by rw [Nat.mul_add, Nat.mul_assoc]
    rwa [hk] at t
  have hSizeFinal : C.size ≤ c' * (n + m) ^ k' + c' := by
    have t := Nat.le_trans hSizeN (Nat.mul_le_mul_left c₁ hPowN); rw [← Nat.mul_assoc] at t
    exact Nat.le_trans t (Nat.le_add_right _ c')
  refine ⟨C, hSizeFinal, fun φ => ?_⟩
  have htm := hM n m hn hm φ
  exact ⟨fun h => htm.mp (by rw [← tmToCircuit_sound]; exact h),
         fun h => by rw [tmToCircuit_sound]; exact htm.mpr h⟩

/-! ## Part 7: Dual-Rail `Sixteen3` Isomorphism & Arithmetic SLP Compilation -/

inductive MonoOp (n m : Nat) where
  | const (b : Bool)
  | and (g₁ g₂ : GateRef n m)
  | or (g₁ g₂ : GateRef n m)
  deriving DecidableEq, Repr

inductive MonoDAG (n : Nat) : Nat → Type where
  | empty : MonoDAG n 0
  | push  : {m : Nat} → MonoDAG n m → MonoOp n m → MonoDAG n (m + 1)

structure MonoCircuit (n : Nat) where
  size  : Nat
  gates : MonoDAG n size
  out   : GateRef n size

def evalMonoOp {n m : Nat} (x : Fin n → Bool) (w : Fin m → Bool) : MonoOp n m → Bool
  | .const b => b | .and g₁ g₂ => evalRef x w g₁ && evalRef x w g₂ | .or g₁ g₂ => evalRef x w g₁ || evalRef x w g₂

def evalMonoWires {n : Nat} : {m : Nat} → MonoDAG n m → (Fin n → Bool) → Fin m → Bool
  | 0, .empty, _ => fun j => j.elim0
  | m + 1, .push D op, x =>
    let w := evalMonoWires D x; let v := evalMonoOp x w op
    fun j => if h : j.val < m then w ⟨j.val, h⟩ else v

def evalMonoCircuit {n : Nat} (C : MonoCircuit n) (x : Fin n → Bool) : Bool :=
  evalRef x (evalMonoWires C.gates x) C.out

def weakenMonoRef1 {n m : Nat} : GateRef n m → GateRef n (m + 1)
  | .inp i => .inp i | .wire j => .wire ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩

theorem evalRef_mono_weaken {n m : Nat} (D : MonoDAG n m) (op : MonoOp n m)
    (x : Fin n → Bool) (r : GateRef n m) :
    evalRef x (evalMonoWires (.push D op) x) (weakenMonoRef1 r) = evalRef x (evalMonoWires D x) r := by
  cases r with | inp _ => rfl | wire j => simp only [weakenMonoRef1, evalRef, evalMonoWires]; rw [dif_pos j.isLt]

private theorem two_mul_lt_two_mul {a b : Nat} (h : a < b) : 2 * a < 2 * b := by
  have hle : 2 * (a + 1) ≤ 2 * b := Nat.mul_le_mul_left 2 h
  rw [Nat.mul_add, Nat.mul_one] at hle
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) hle

private theorem two_mul_succ_lt_two_mul {a b : Nat} (h : a < b) : 2 * a + 1 < 2 * b := by
  have hle : 2 * (a + 1) ≤ 2 * b := Nat.mul_le_mul_left 2 h
  rw [Nat.mul_add, Nat.mul_one] at hle
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle

def mapDualPos {n m : Nat} : GateRef n m → GateRef (2 * n) (2 * m)
  | .inp i => .inp ⟨2 * i.val, two_mul_lt_two_mul i.isLt⟩ | .wire j => .wire ⟨2 * j.val, two_mul_lt_two_mul j.isLt⟩
def mapDualNeg {n m : Nat} : GateRef n m → GateRef (2 * n) (2 * m)
  | .inp i => .inp ⟨2 * i.val + 1, two_mul_succ_lt_two_mul i.isLt⟩ | .wire j => .wire ⟨2 * j.val + 1, two_mul_succ_lt_two_mul j.isLt⟩

def dualRailDAG {n : Nat} : {m : Nat} → Circuit n m → MonoDAG (2 * n) (2 * m)
  | 0, .empty => .empty
  | _ + 1, .push C op =>
    let d0 := dualRailDAG C
    match op with
    | .const b   => MonoDAG.push (MonoDAG.push d0 (.const b)) (.const (!b))
    | .not g     => MonoDAG.push (MonoDAG.push d0 (.or (mapDualNeg g) (mapDualNeg g)))
                      (.or (weakenMonoRef1 (mapDualPos g)) (weakenMonoRef1 (mapDualPos g)))
    | .and g₁ g₂ => MonoDAG.push (MonoDAG.push d0 (.and (mapDualPos g₁) (mapDualPos g₂)))
                      (.or (weakenMonoRef1 (mapDualNeg g₁)) (weakenMonoRef1 (mapDualNeg g₂)))
    | .or g₁ g₂  => MonoDAG.push (MonoDAG.push d0 (.or (mapDualPos g₁) (mapDualPos g₂)))
                      (.and (weakenMonoRef1 (mapDualNeg g₁)) (weakenMonoRef1 (mapDualNeg g₂)))

def dualRailCompile {n : Nat} (C : BoolCircuit n) : MonoCircuit (2 * n) :=
  ⟨2 * C.size, dualRailDAG C.gates, mapDualPos C.out⟩

def belnapDualInput {n : Nat} (x16 : Fin n → Sixteen3) : Fin (2 * n) → Bool := fun k =>
  let idx : Fin n := ⟨k.val / 2, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact k.isLt)⟩
  if k.val % 2 == 0 then (x16 idx).hasT else (x16 idx).hasF

def dualRailInput {n : Nat} (x : Fin n → Bool) : Fin (2 * n) → Bool :=
  belnapDualInput (fun i => ofBool (x i))

private theorem belnapDualInput_even {n : Nat} (x16 : Fin n → Sixteen3) (i : Fin n) :
    belnapDualInput x16 ⟨2 * i.val, two_mul_lt_two_mul i.isLt⟩ = (x16 i).hasT := by
  simp only [belnapDualInput]
  have hm : (2 * i.val) % 2 = 0 := by rw [Nat.mul_comm]; exact Nat.mul_mod_left i.val 2
  have hd : (2 * i.val) / 2 = i.val := by rw [Nat.mul_comm]; exact Nat.mul_div_left i.val (by decide)
  have hi : (⟨(2 * i.val) / 2, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact two_mul_lt_two_mul i.isLt)⟩ : Fin n) = i := Fin.ext hd
  rw [hm]; dsimp only; rw [hi]; rfl

private theorem belnapDualInput_odd {n : Nat} (x16 : Fin n → Sixteen3) (i : Fin n) :
    belnapDualInput x16 ⟨2 * i.val + 1, two_mul_succ_lt_two_mul i.isLt⟩ = (x16 i).hasF := by
  simp only [belnapDualInput]
  have hm : (2 * i.val + 1) % 2 = 1 := by rw [Nat.mul_add_mod]; rfl
  have hd : (2 * i.val + 1) / 2 = i.val := by rw [Nat.mul_add_div (by decide : 0 < 2)]; rfl
  have hi : (⟨(2 * i.val + 1) / 2, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact two_mul_succ_lt_two_mul i.isLt)⟩ : Fin n) = i := Fin.ext hd
  rw [hm]; dsimp only; rw [hi]; rfl

private theorem evalMonoRef_dual {n m : Nat} (D : MonoDAG (2 * n) (2 * m))
    (x16 : Fin n → Sixteen3) (w16 : Fin m → Sixteen3)
    (hw : ∀ j : Fin m,
      evalMonoWires D (belnapDualInput x16) ⟨2 * j.val, two_mul_lt_two_mul j.isLt⟩ = (w16 j).hasT ∧
      evalMonoWires D (belnapDualInput x16) ⟨2 * j.val + 1, two_mul_succ_lt_two_mul j.isLt⟩ = (w16 j).hasF)
    (g : GateRef n m) :
    evalRef (belnapDualInput x16) (evalMonoWires D (belnapDualInput x16)) (mapDualPos g) = (evalRef x16 w16 g).hasT ∧
    evalRef (belnapDualInput x16) (evalMonoWires D (belnapDualInput x16)) (mapDualNeg g) = (evalRef x16 w16 g).hasF := by
  cases g with | inp i => exact ⟨belnapDualInput_even x16 i, belnapDualInput_odd x16 i⟩ | wire j => exact hw j

theorem dualRailDAG_eq_evalWires16 {n m : Nat} (C : Circuit n m) (x16 : Fin n → Sixteen3) :
    ∀ j : Fin m,
      evalMonoWires (dualRailDAG C) (belnapDualInput x16) ⟨2 * j.val, two_mul_lt_two_mul j.isLt⟩ =
        (evalWires16 C x16 j).hasT ∧
      evalMonoWires (dualRailDAG C) (belnapDualInput x16) ⟨2 * j.val + 1, two_mul_succ_lt_two_mul j.isLt⟩ =
        (evalWires16 C x16 j).hasF := by
  induction C with
  | empty => intro j; exact j.elim0
  | @push m C op ih =>
    intro j
    by_cases hlt : j.val < m
    · have h2 := two_mul_lt_two_mul hlt; have h2s := two_mul_succ_lt_two_mul hlt
      have h2_1 := Nat.lt_succ_of_lt h2; have h2s_1 := Nat.lt_succ_of_lt h2s
      have h16 : evalWires16 (.push C op) x16 j = evalWires16 C x16 ⟨j.val, hlt⟩ := by simp only [evalWires16, dif_pos hlt]
      rw [h16]
      cases op <;> · simp only [dualRailDAG, evalMonoWires, dif_pos h2_1, dif_pos h2s_1, dif_pos h2, dif_pos h2s]; exact ih ⟨j.val, hlt⟩
    · have heq : j.val = m := Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_lt hlt)
      have h2eq : 2 * j.val = 2 * m := by rw [heq]
      have h2seq : 2 * j.val + 1 = 2 * m + 1 := by rw [heq]
      have hlt1 : 2 * j.val < 2 * m + 1 := h2eq ▸ Nat.lt_succ_self (2 * m)
      have hnlt0 : ¬ (2 * j.val < 2 * m) := by rw [h2eq]; exact Nat.lt_irrefl (2 * m)
      have hnlt1 : ¬ (2 * j.val + 1 < 2 * m + 1) := by rw [h2seq]; exact Nat.lt_irrefl (2 * m + 1)
      have h16 : evalWires16 (.push C op) x16 j = evalGateOp16 x16 (evalWires16 C x16) op := by simp only [evalWires16, dif_neg hlt]
      rw [h16]
      cases op with
      | const b =>
        simp only [dualRailDAG, evalMonoWires, dif_pos hlt1, dif_neg hnlt0, dif_neg hnlt1, evalMonoOp, evalGateOp16, ofBool]
        cases b <;> exact ⟨rfl, rfl⟩
      | not g =>
        have hg := evalMonoRef_dual (dualRailDAG C) x16 (evalWires16 C x16) ih g
        simp only [dualRailDAG, evalMonoWires, dif_pos hlt1, dif_neg hnlt0, dif_neg hnlt1, evalMonoOp, evalGateOp16, negT]
        rw [evalRef_mono_weaken]
        exact ⟨by rw [hg.2]; exact Bool.or_self _, by rw [hg.1]; exact Bool.or_self _⟩
      | and g₁ g₂ =>
        have hg₁ := evalMonoRef_dual (dualRailDAG C) x16 (evalWires16 C x16) ih g₁
        have hg₂ := evalMonoRef_dual (dualRailDAG C) x16 (evalWires16 C x16) ih g₂
        simp only [dualRailDAG, evalMonoWires, dif_pos hlt1, dif_neg hnlt0, dif_neg hnlt1, evalMonoOp, evalGateOp16, meetT]
        rw [evalRef_mono_weaken, evalRef_mono_weaken]; exact ⟨by rw [hg₁.1, hg₂.1], by rw [hg₁.2, hg₂.2]⟩
      | or g₁ g₂ =>
        have hg₁ := evalMonoRef_dual (dualRailDAG C) x16 (evalWires16 C x16) ih g₁
        have hg₂ := evalMonoRef_dual (dualRailDAG C) x16 (evalWires16 C x16) ih g₂
        simp only [dualRailDAG, evalMonoWires, dif_pos hlt1, dif_neg hnlt0, dif_neg hnlt1, evalMonoOp, evalGateOp16, joinT]
        rw [evalRef_mono_weaken, evalRef_mono_weaken]; exact ⟨by rw [hg₁.1, hg₂.1], by rw [hg₁.2, hg₂.2]⟩

theorem dualRailCompile_eq_eval16_hasT {n : Nat} (C : BoolCircuit n) (x16 : Fin n → Sixteen3) :
    evalMonoCircuit (dualRailCompile C) (belnapDualInput x16) = (evalBoolCircuit16 C x16).hasT :=
  (evalMonoRef_dual (dualRailDAG C.gates) x16 (evalWires16 C.gates x16)
    (dualRailDAG_eq_evalWires16 C.gates x16) C.out).1

theorem dualRailCompile_classical {n : Nat} (C : BoolCircuit n) (x : Fin n → Bool) :
    evalMonoCircuit (dualRailCompile C) (dualRailInput x) = evalBoolCircuit C x := by
  unfold dualRailInput
  rw [dualRailCompile_eq_eval16_hasT, evalBoolCircuit16_classical]
  cases evalBoolCircuit C x <;> rfl

inductive ArithOp (n m : Nat) where
  | const (c : Int)
  | add (g₁ g₂ : GateRef n m)
  | sub (g₁ g₂ : GateRef n m)
  | mul (g₁ g₂ : GateRef n m)
  deriving DecidableEq, Repr

inductive ArithDAG (n : Nat) : Nat → Type where
  | empty : ArithDAG n 0
  | push  : {m : Nat} → ArithDAG n m → ArithOp n m → ArithDAG n (m + 1)

structure ArithCircuit (n : Nat) where
  size  : Nat
  gates : ArithDAG n size
  out   : GateRef n size

def evalArithOp {n m : Nat} (x : Fin n → Int) (w : Fin m → Int) : ArithOp n m → Int
  | .const c => c | .add g₁ g₂ => evalRef x w g₁ + evalRef x w g₂
  | .sub g₁ g₂ => evalRef x w g₁ - evalRef x w g₂ | .mul g₁ g₂ => evalRef x w g₁ * evalRef x w g₂

def evalArithWires {n : Nat} : {m : Nat} → ArithDAG n m → (Fin n → Int) → Fin m → Int
  | 0, .empty, _ => fun j => j.elim0
  | m + 1, .push A op, x => let w := evalArithWires A x; let v := evalArithOp x w op
    fun j => if h : j.val < m then w ⟨j.val, h⟩ else v

def evalArithCircuit {n : Nat} (A : ArithCircuit n) (x : Fin n → Int) : Int :=
  evalRef x (evalArithWires A.gates x) A.out

def weakenArithRef1 {n m : Nat} : GateRef n m → GateRef n (m + 1)
  | .inp i => .inp i | .wire j => .wire ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩

private theorem evalArithWires_push_lt {n m : Nat} (A : ArithDAG n m) (op : ArithOp n m)
    (x : Fin n → Int) (j : Fin m) :
    evalArithWires (.push A op) x ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ = evalArithWires A x j := by
  simp only [evalArithWires, dif_pos j.isLt]

private theorem evalArithWires_push_last {n m : Nat} (A : ArithDAG n m) (op : ArithOp n m)
    (x : Fin n → Int) :
    evalArithWires (.push A op) x ⟨m, Nat.lt_succ_self m⟩ = evalArithOp x (evalArithWires A x) op := by
  simp only [evalArithWires, dif_neg (Nat.lt_irrefl m)]

private theorem evalArithRef_weaken1 {n m : Nat} (A : ArithDAG n m) (op : ArithOp n m)
    (x : Fin n → Int) (r : GateRef n m) :
    evalRef x (evalArithWires (.push A op) x) (weakenArithRef1 r) = evalRef x (evalArithWires A x) r := by
  cases r with | inp _ => rfl | wire j => exact evalArithWires_push_lt A op x j

private theorem three_mul_add_three_lt {j m : Nat} (h : j < m) : 3 * j + 3 < 3 * m + 1 := by
  have hle : 3 * (j + 1) ≤ 3 * m := Nat.mul_le_mul_left 3 h
  rw [Nat.mul_add, Nat.mul_one] at hle; exact Nat.lt_succ_of_le hle

def mapArithRef {n m : Nat} : GateRef n m → GateRef n (3 * m + 1)
  | .inp i => .inp i | .wire j => .wire ⟨3 * j.val + 3, three_mul_add_three_lt j.isLt⟩

def boolToArithDAG {n : Nat} : {m : Nat} → Circuit n m → ArithDAG n (3 * m + 1)
  | 0, .empty => ArithDAG.push .empty (.const 1)
  | m + 1, .push C op =>
    let a0 := boolToArithDAG C; let M := 3 * m + 1; let w0 : GateRef n M := .wire ⟨0, Nat.zero_lt_succ _⟩
    let wM  : GateRef n (M + 2) := .wire ⟨M, Nat.lt_succ_of_lt (Nat.lt_succ_self M)⟩
    let wM1 : GateRef n (M + 2) := .wire ⟨M + 1, Nat.lt_succ_self (M + 1)⟩
    match op with
    | .const b   => ArithDAG.push (ArithDAG.push (ArithDAG.push a0 (.const (if b then 1 else 0))) (.const 0)) (.add wM wM1)
    | .not g     => ArithDAG.push (ArithDAG.push (ArithDAG.push a0 (.sub w0 (mapArithRef g))) (.const 0)) (.add wM wM1)
    | .and g₁ g₂ => ArithDAG.push (ArithDAG.push (ArithDAG.push a0 (.mul (mapArithRef g₁) (mapArithRef g₂))) (.const 0)) (.add wM wM1)
    | .or g₁ g₂  =>
      let g₁' := mapArithRef g₁; let g₂' := mapArithRef g₂
      ArithDAG.push (ArithDAG.push (ArithDAG.push a0 (.add g₁' g₂')) (.mul (weakenArithRef1 g₁') (weakenArithRef1 g₂'))) (.sub wM wM1)

def boolToArith {n : Nat} (C : BoolCircuit n) : ArithCircuit n :=
  ⟨3 * C.size + 1, boolToArithDAG C.gates, mapArithRef C.out⟩

def boolToIntVec {n : Nat} (x : Fin n → Bool) : Fin n → Int := fun i => if x i then 1 else 0

private theorem boolToArithDAG_spec {n m : Nat} (C : Circuit n m) (x : Fin n → Bool) :
    evalArithWires (boolToArithDAG C) (boolToIntVec x) ⟨0, Nat.zero_lt_succ (3 * m)⟩ = 1 ∧
    ∀ j : Fin m,
      evalArithWires (boolToArithDAG C) (boolToIntVec x) ⟨3 * j.val + 3, three_mul_add_three_lt j.isLt⟩ =
        if evalWires C x j then 1 else 0 := by
  induction C with
  | empty => refine ⟨rfl, fun j => j.elim0⟩
  | @push m C op ih =>
    rcases ih with ⟨ih0, ihW⟩; let M := 3 * m + 1
    have href : ∀ g : GateRef n m,
        evalRef (boolToIntVec x) (evalArithWires (boolToArithDAG C) (boolToIntVec x)) (mapArithRef g) =
        if evalRef x (evalWires C x) g then 1 else 0 := fun g => by cases g with | inp _ => rfl | wire j => exact ihW j
    have hstep0 : ∀ (op1 : ArithOp n M) (op2 : ArithOp n (M + 1)) (op3 : ArithOp n (M + 2)),
        evalArithWires (ArithDAG.push (ArithDAG.push (ArithDAG.push (boolToArithDAG C) op1) op2) op3)
          (boolToIntVec x) ⟨0, Nat.zero_lt_succ _⟩ = 1 := fun op1 op2 op3 => by
      rw [evalArithWires_push_lt _ op3 _ ⟨0, Nat.zero_lt_succ _⟩,
          evalArithWires_push_lt _ op2 _ ⟨0, Nat.zero_lt_succ _⟩,
          evalArithWires_push_lt _ op1 _ ⟨0, Nat.zero_lt_succ _⟩]; exact ih0
    have hstepOld : ∀ (op1 : ArithOp n M) (op2 : ArithOp n (M + 1)) (op3 : ArithOp n (M + 2)) (j : Fin m),
        evalArithWires (ArithDAG.push (ArithDAG.push (ArithDAG.push (boolToArithDAG C) op1) op2) op3)
          (boolToIntVec x) ⟨3 * j.val + 3, three_mul_add_three_lt (Nat.lt_succ_of_lt j.isLt)⟩ =
        if evalWires C x ⟨j.val, j.isLt⟩ then 1 else 0 := fun op1 op2 op3 j => by
      have hltM := three_mul_add_three_lt j.isLt
      rw [evalArithWires_push_lt _ op3 _ ⟨3 * j.val + 3, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hltM)⟩,
          evalArithWires_push_lt _ op2 _ ⟨3 * j.val + 3, Nat.lt_succ_of_lt hltM⟩,
          evalArithWires_push_lt _ op1 _ ⟨3 * j.val + 3, hltM⟩]; exact ihW j
    constructor
    · cases op <;> exact hstep0 _ _ _
    · intro j
      by_cases hlt : j.val < m
      · rw [show evalWires (.push C op) x j = evalWires C x ⟨j.val, hlt⟩ from by simp only [evalWires, dif_pos hlt]]
        cases op <;> exact hstepOld _ _ _ ⟨j.val, hlt⟩
      · have heq : j.val = m := Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_lt hlt)
        have h3eq : 3 * j.val + 3 = M + 2 := by rw [heq]; simp only [M, Nat.add_assoc]
        rw [show evalWires (.push C op) x j = evalGateOp x (evalWires C x) op from by simp only [evalWires, dif_neg hlt]]
        have hfin : (⟨3 * j.val + 3, three_mul_add_three_lt j.isLt⟩ : Fin (3 * (m + 1) + 1)) = ⟨M + 2, Nat.lt_succ_self (M + 2)⟩ := Fin.ext h3eq
        rw [hfin]
        cases op with
        | const b =>
          simp only [boolToArithDAG]; rw [evalArithWires_push_last]
          simp only [evalArithOp, evalRef, evalArithWires_push_lt, evalArithWires_push_last, Int.add_zero]
          cases b <;> rfl
        | not g =>
          simp only [boolToArithDAG]; rw [evalArithWires_push_last]
          simp only [evalArithOp, evalRef, evalArithWires_push_lt, evalArithWires_push_last, Int.add_zero, ih0, href g]
          cases evalRef x (evalWires C x) g <;> rfl
        | and g₁ g₂ =>
          simp only [boolToArithDAG]; rw [evalArithWires_push_last]
          simp only [evalArithOp, evalRef, evalArithWires_push_lt, evalArithWires_push_last, Int.add_zero, href g₁, href g₂]
          cases evalRef x (evalWires C x) g₁ <;> cases evalRef x (evalWires C x) g₂ <;> rfl
        | or g₁ g₂ =>
          simp only [boolToArithDAG]; rw [evalArithWires_push_last]
          simp only [evalArithOp, evalRef, evalArithWires_push_lt, evalArithWires_push_last, evalArithRef_weaken1, href g₁, href g₂]
          cases evalRef x (evalWires C x) g₁ <;> cases evalRef x (evalWires C x) g₂ <;> rfl

theorem boolToArith_sound {n : Nat} (C : BoolCircuit n) (x : Fin n → Bool) :
    evalArithCircuit (boolToArith C) (boolToIntVec x) = if evalBoolCircuit C x then 1 else 0 := by
  unfold evalArithCircuit boolToArith evalBoolCircuit
  have hspec := (boolToArithDAG_spec C.gates x).2
  cases h : C.out with | inp _ => rfl | wire j => simpa [mapArithRef, evalRef] using hspec j

def DecidesSAT3Arith (n m : Nat) (A : ArithCircuit (m * (3 * (n + 1)))) : Prop :=
  ∀ φ : Fin m → Clause3 n,
    (evalArithCircuit A (boolToIntVec (encodeCNF3 n m φ)) = 1 ↔ IsSatisfiable3 n m φ) ∧
    (evalArithCircuit A (boolToIntVec (encodeCNF3 n m φ)) = 0 ∨
     evalArithCircuit A (boolToIntVec (encodeCNF3 n m φ)) = 1)

theorem boolToArith_decides {n m : Nat} (C : BoolCircuit (m * (3 * (n + 1))))
    (hC : DecidesSAT3 n m C) : DecidesSAT3Arith n m (boolToArith C) := by
  intro φ; rw [boolToArith_sound C (encodeCNF3 n m φ)]
  constructor
  · exact ⟨fun h1 => (hC φ).mp (by cases hb : evalBoolCircuit C (encodeCNF3 n m φ); rw [hb] at h1; cases h1; rfl),
           fun hs => by rw [(hC φ).mpr hs]⟩
  · cases evalBoolCircuit C (encodeCNF3 n m φ); exact Or.inl rfl; exact Or.inr rfl

/-! ## Part 8: Constructive `BVec` Multilinear Algebra, `#SAT`/`SAT3` Degrees, and `MonodromyRankSeparation` -/

inductive BVec : Nat → Type where
  | nil  : BVec 0
  | cons : Bool → {N : Nat} → BVec N → BVec (N + 1)
  deriving DecidableEq, Repr

def BVec.get : {N : Nat} → BVec N → Fin N → Bool
  | 0, .nil, i          => i.elim0
  | N + 1, .cons b t, i =>
    if h : i.val = 0 then b
    else t.get ⟨i.val - 1, sub_one_lt_of_lt_succ h i.isLt⟩

def BVec.ofFn : (N : Nat) → (Fin N → Bool) → BVec N
  | 0, _     => .nil
  | N + 1, f => .cons (f ⟨0, Nat.zero_lt_succ N⟩) (BVec.ofFn N (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

theorem BVec.get_ofFn : ∀ (N : Nat) (f : Fin N → Bool) (i : Fin N), (BVec.ofFn N f).get i = f i
  | 0, _, i => i.elim0
  | N + 1, f, i => by
    simp only [BVec.ofFn, BVec.get]
    by_cases h0 : i.val = 0
    · rw [dif_pos h0]; exact congrArg f (Fin.ext h0.symm)
    · rw [dif_neg h0, BVec.get_ofFn N _ _]
      exact congrArg f (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)))

def BVec.allTrue : (N : Nat) → BVec N
  | 0     => .nil
  | N + 1 => .cons true (BVec.allTrue N)

def subsetB : {N : Nat} → BVec N → BVec N → Bool
  | 0, .nil, .nil                  => true
  | _ + 1, .cons s₀ st, .cons x₀ xt => (!s₀ || x₀) && subsetB st xt

def weightB : {N : Nat} → BVec N → Nat
  | 0, .nil          => 0
  | _ + 1, .cons b t => (if b then 1 else 0) + weightB t

theorem weightB_allTrue : ∀ N : Nat, weightB (BVec.allTrue N) = N
  | 0     => rfl
  | N + 1 => by simp only [BVec.allTrue, weightB, weightB_allTrue N, Nat.add_comm 1 N]; rfl

def sumB : (N : Nat) → (BVec N → Int) → Int
  | 0, f     => f .nil
  | N + 1, f => sumB N (fun t => f (.cons false t)) + sumB N (fun t => f (.cons true t))

private theorem sumB_congr (N : Nat) {f g : BVec N → Int} (h : ∀ x, f x = g x) : sumB N f = sumB N g := by
  induction N with
  | zero => exact h .nil
  | succ N ih => simp only [sumB]; rw [ih (fun t => h (.cons false t)), ih (fun t => h (.cons true t))]

private theorem sumB_add (N : Nat) (f g : BVec N → Int) : sumB N (fun S => f S + g S) = sumB N f + sumB N g := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sumB]
    rw [ih (fun t => f (.cons false t)) (fun t => g (.cons false t)),
        ih (fun t => f (.cons true t)) (fun t => g (.cons true t))]
    rw [Int.add_assoc, Int.add_left_comm (sumB N (fun t => g (.cons false t))), ← Int.add_assoc]

private theorem sumB_zero (N : Nat) : sumB N (fun _ => 0) = 0 := by
  induction N with | zero => rfl | succ N ih => simp [sumB, ih]

private theorem sumB_neg (N : Nat) (f : BVec N → Int) : sumB N (fun S => -f S) = -sumB N f := by
  induction N with | zero => rfl | succ N ih => simp only [sumB, ih, Int.neg_add]

def evalMLB (N : Nat) (c : BVec N → Int) (x : BVec N) : Int :=
  sumB N (fun S => c S * (if subsetB S x then 1 else 0))

private theorem evalMLB_add (N : Nat) (c₁ c₂ : BVec N → Int) (x : BVec N) :
    evalMLB N (fun S => c₁ S + c₂ S) x = evalMLB N c₁ x + evalMLB N c₂ x := by
  unfold evalMLB
  rw [sumB_congr N (g := fun S => c₁ S * (if subsetB S x then 1 else 0) + c₂ S * (if subsetB S x then 1 else 0))
    (fun S => Int.add_mul _ _ _), sumB_add]

private theorem evalMLB_sub (N : Nat) (c₁ c₂ : BVec N → Int) (x : BVec N) :
    evalMLB N (fun S => c₁ S - c₂ S) x = evalMLB N c₁ x - evalMLB N c₂ x := by
  unfold evalMLB
  rw [sumB_congr N (g := fun S => c₁ S * (if subsetB S x then 1 else 0) + -(c₂ S * (if subsetB S x then 1 else 0)))
    (fun S => by dsimp only; rw [Int.sub_eq_add_neg, Int.add_mul, Int.neg_mul]), sumB_add, sumB_neg, ← Int.sub_eq_add_neg]

private theorem evalMLB_succ_false (N : Nat) (c : BVec (N + 1) → Int) (x' : BVec N) :
    evalMLB (N + 1) c (.cons false x') = evalMLB N (fun S' => c (.cons false S')) x' := by
  simp only [evalMLB, sumB]
  rw [sumB_congr N (g := fun S' => c (.cons false S') * (if subsetB S' x' then 1 else 0)) (fun _ => rfl),
      sumB_congr N (g := fun _ => (0 : Int)) (fun S' => by change c (.cons true S') * 0 = 0; exact Int.mul_zero _),
      sumB_zero, Int.add_zero]

private theorem evalMLB_succ_true (N : Nat) (c : BVec (N + 1) → Int) (x' : BVec N) :
    evalMLB (N + 1) c (.cons true x') = evalMLB N (fun S' => c (.cons false S') + c (.cons true S')) x' := by
  simp only [evalMLB, sumB]
  rw [sumB_congr N (g := fun S' => c (.cons false S') * (if subsetB S' x' then 1 else 0)) (fun _ => rfl),
      sumB_congr N (g := fun S' => c (.cons true S') * (if subsetB S' x' then 1 else 0)) (fun _ => rfl),
      ← sumB_add]
  exact sumB_congr N (fun S' => (Int.add_mul _ _ _).symm)

def mobiusB : (N : Nat) → (BVec N → Int) → BVec N → Int
  | 0, f, .nil               => f .nil
  | N + 1, f, .cons true St  => mobiusB N (fun x' => f (.cons true x') - f (.cons false x')) St
  | N + 1, f, .cons false St => mobiusB N (fun x' => f (.cons false x')) St

private theorem mobiusB_congr : (N : Nat) → {f g : BVec N → Int} → (∀ x, f x = g x) →
    ∀ S, mobiusB N f S = mobiusB N g S
  | 0, _, _, h, .nil => h .nil
  | N + 1, _, _, h, .cons b St => by
    cases b
    · exact mobiusB_congr N (fun x' => h (.cons false x')) St
    · exact mobiusB_congr N (fun x' => by dsimp only; rw [h (.cons true x'), h (.cons false x')]) St

theorem mobiusB_eval (N : Nat) (f : BVec N → Int) (x : BVec N) : evalMLB N (mobiusB N f) x = f x := by
  induction N with
  | zero => cases x; rfl
  | succ N ih =>
    cases x with
    | cons b x' =>
      cases b
      · rw [evalMLB_succ_false]
        exact ih (fun y => f (.cons false y)) x'
      · rw [evalMLB_succ_true, evalMLB_add, ih (fun y => f (.cons false y)) x',
            ih (fun y => f (.cons true y) - f (.cons false y)) x', Int.sub_eq_add_neg,
            Int.add_comm (f (.cons true x')), ← Int.add_assoc, int_add_neg_self, Int.zero_add]

theorem multilinear_zeroB (N : Nat) (c : BVec N → Int) (h : ∀ x, evalMLB N c x = 0) :
    ∀ S, c S = 0 := by
  induction N with
  | zero => intro S; cases S; have h0 := h .nil; simpa [evalMLB, sumB, subsetB] using h0
  | succ N ih =>
    have hc0 : ∀ S', c (.cons false S') = 0 := ih _ (fun x' => by rw [← evalMLB_succ_false]; exact h (.cons false x'))
    have hc1 : ∀ S', c (.cons true S') = 0 := fun S' => by
      have h01 := ih _ (fun x' => by rw [← evalMLB_succ_true]; exact h (.cons true x')) S'
      rw [hc0 S', Int.zero_add] at h01; exact h01
    intro S; cases S with | cons b S' => cases b; exact hc0 S'; exact hc1 S'

theorem multilinear_uniqueB (N : Nat) (c₁ c₂ : BVec N → Int) (h : ∀ x, evalMLB N c₁ x = evalMLB N c₂ x) :
    ∀ S, c₁ S = c₂ S := fun S => by
  have hz := multilinear_zeroB N (fun S' => c₁ S' - c₂ S') (fun x => by rw [evalMLB_sub, h x, Int.sub_self]) S
  exact int_eq_of_sub_eq_zero hz

theorem mobiusB_add (N : Nat) (f g : BVec N → Int) (S : BVec N) :
    mobiusB N (fun x => f x + g x) S = mobiusB N f S + mobiusB N g S :=
  multilinear_uniqueB N _ _ (fun x => by rw [mobiusB_eval, evalMLB_add, mobiusB_eval, mobiusB_eval]) S

theorem mobiusB_zero (N : Nat) (S : BVec N) : mobiusB N (fun _ => 0) S = 0 :=
  multilinear_uniqueB N _ (fun _ => 0) (fun x => by
    rw [mobiusB_eval]; unfold evalMLB
    rw [sumB_congr N (g := fun _ => 0) (fun _ => Int.zero_mul _), sumB_zero]) S

def HasDegreeLeB (N d : Nat) (c : BVec N → Int) : Prop :=
  ∀ S : BVec N, c S ≠ 0 → weightB S ≤ d

theorem hasDegreeLeB_add {N d : Nat} {c₁ c₂ : BVec N → Int}
    (h₁ : HasDegreeLeB N d c₁) (h₂ : HasDegreeLeB N d c₂) : HasDegreeLeB N d (fun S => c₁ S + c₂ S) := by
  intro S hne
  by_cases hc1 : c₁ S = 0
  · rw [hc1, Int.zero_add] at hne; exact h₂ S hne
  · exact h₁ S hc1

theorem hasDegreeLeB_mono {N d₁ d₂ : Nat} {c : BVec N → Int} (hd : d₁ ≤ d₂) (h : HasDegreeLeB N d₁ c) :
    HasDegreeLeB N d₂ c := fun S hne => Nat.le_trans (h S hne) hd

private theorem mobiusB_const (N : Nat) (c : Int) (S : BVec N) :
    mobiusB N (fun _ => c) S = if weightB S = 0 then c else 0 := by
  induction N with
  | zero => cases S; rfl
  | succ N ih =>
    cases S with
    | cons b St =>
      cases b
      · simp only [mobiusB, weightB, Nat.zero_add]; exact ih St
      · simp only [mobiusB, weightB]
        rw [mobiusB_congr N (g := fun _ => 0) (fun _ => Int.sub_self c) St, mobiusB_zero]
        rw [if_neg (Nat.succ_ne_zero _)]

theorem hasDegreeLeB_const (N d : Nat) (c : Int) : HasDegreeLeB N d (mobiusB N (fun _ => c)) := by
  intro S hne; rw [mobiusB_const] at hne
  by_cases hw : weightB S = 0
  · rw [hw]; exact Nat.zero_le d
  · rw [if_neg hw] at hne; exact False.elim (hne rfl)

theorem hasDegreeLeB_zero_fn (N d : Nat) : HasDegreeLeB N d (mobiusB N (fun _ => 0)) :=
  fun S hne => by rw [mobiusB_zero] at hne; exact False.elim (hne rfl)

theorem hasDegreeLeB_mul :
    ∀ (N d₁ d₂ : Nat) (f g : BVec N → Int),
      HasDegreeLeB N d₁ (mobiusB N f) → HasDegreeLeB N d₂ (mobiusB N g) →
      HasDegreeLeB N (d₁ + d₂) (mobiusB N (fun x => f x * g x))
  | 0, _, _, _, _, _, _ => fun S _ => by cases S; exact Nat.zero_le _
  | N + 1, d₁, d₂, f, g, hf, hg => by
    let f₀ : BVec N → Int := fun x' => f (.cons false x'); let f₁ : BVec N → Int := fun x' => f (.cons true x')
    let g₀ : BVec N → Int := fun x' => g (.cons false x'); let g₁ : BVec N → Int := fun x' => g (.cons true x')
    let df : BVec N → Int := fun x' => f₁ x' - f₀ x'; let dg : BVec N → Int := fun x' => g₁ x' - g₀ x'
    have hf₀ : HasDegreeLeB N d₁ (mobiusB N f₀) := fun S' hne => hf (.cons false S') hne
    have hg₀ : HasDegreeLeB N d₂ (mobiusB N g₀) := fun S' hne => hg (.cons false S') hne
    intro S hne
    cases S with
    | cons b S' =>
      cases b
      · exact hasDegreeLeB_mul N d₁ d₂ f₀ g₀ hf₀ hg₀ S' hne
      · have hprod : ∀ x', f₁ x' * g₁ x' - f₀ x' * g₀ x' = df x' * g₀ x' + f₀ x' * dg x' + df x' * dg x' := by
          intro x'; simp only [df, dg]
          rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg,
              Int.add_mul, Int.mul_add, Int.add_mul, Int.mul_add, Int.mul_add,
              Int.neg_mul, Int.mul_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg]
          simp only [Int.add_assoc]
          rw [Int.add_left_comm (f₁ x' * g₀ x') (-(f₀ x' * g₀ x')), Int.add_comm (-(f₀ x' * g₀ x')) (f₀ x' * g₁ x'),
              Int.add_left_comm (-(f₀ x' * g₀ x')) (f₁ x' * g₁ x'), Int.add_left_comm (-(f₀ x' * g₀ x')) (-(f₁ x' * g₀ x')),
              Int.add_left_comm (-(f₀ x' * g₀ x')) (-(f₀ x' * g₁ x')), Int.add_left_comm (-(f₀ x' * g₀ x')) (f₀ x' * g₀ x'),
              int_neg_add_self, Int.add_zero,
              Int.add_left_comm (-(f₀ x' * g₀ x')) (f₁ x' * g₁ x'), Int.add_left_comm (-(f₀ x' * g₀ x')) (-(f₁ x' * g₀ x')),
              Int.add_left_comm (-(f₀ x' * g₀ x')) (-(f₀ x' * g₁ x')),
              Int.add_left_comm (f₀ x' * g₁ x') (f₁ x' * g₁ x'), Int.add_left_comm (f₀ x' * g₁ x') (-(f₁ x' * g₀ x')),
              Int.add_left_comm (f₀ x' * g₁ x') (-(f₀ x' * g₁ x')), int_add_neg_self, Int.add_zero,
              Int.add_left_comm (f₁ x' * g₀ x') (f₁ x' * g₁ x'), Int.add_left_comm (f₁ x' * g₀ x') (-(f₁ x' * g₀ x')),
              int_add_neg_self, Int.add_zero, Int.add_comm]
        have hm_eq : mobiusB (N + 1) (fun x => f x * g x) (.cons true S') =
            mobiusB N (fun x' => df x' * g₀ x') S' + mobiusB N (fun x' => f₀ x' * dg x') S' +
            mobiusB N (fun x' => df x' * dg x') S' := by
          simp only [mobiusB]; rw [mobiusB_congr N hprod S', mobiusB_add, mobiusB_add]
        rw [hm_eq] at hne
        have hdf : ∀ d₁', d₁ = d₁' + 1 → HasDegreeLeB N d₁' (mobiusB N df) := fun d₁' hd₁ S'' hne' => by
          have hm := hf (.cons true S'') hne'
          simp only [weightB] at hm; rw [hd₁, Nat.add_comm 1 (weightB S''), Nat.add_comm 1 d₁'] at hm
          exact Nat.le_of_add_le_add_right hm
        have hdg : ∀ d₂', d₂ = d₂' + 1 → HasDegreeLeB N d₂' (mobiusB N dg) := fun d₂' hd₂ S'' hne' => by
          have hm := hg (.cons true S'') hne'
          simp only [weightB] at hm; rw [hd₂, Nat.add_comm 1 (weightB S''), Nat.add_comm 1 d₂'] at hm
          exact Nat.le_of_add_le_add_right hm
        have hdf0 : d₁ = 0 → ∀ x', df x' = 0 := fun hd0 x' => by
          rw [← mobiusB_eval N df x']; unfold evalMLB
          rw [sumB_congr N (g := fun _ => 0) (fun S'' => by
            by_cases hs : mobiusB N df S'' = 0
            · dsimp only; rw [hs, Int.zero_mul]
            · have hm := hf (.cons true S'') hs; rw [hd0] at hm; cases hm), sumB_zero]
        have hdg0 : d₂ = 0 → ∀ x', dg x' = 0 := fun hd0 x' => by
          rw [← mobiusB_eval N dg x']; unfold evalMLB
          rw [sumB_congr N (g := fun _ => 0) (fun S'' => by
            by_cases hs : mobiusB N dg S'' = 0
            · dsimp only; rw [hs, Int.zero_mul]
            · have hm := hg (.cons true S'') hs; rw [hd0] at hm; cases hm), sumB_zero]
        change 1 + weightB S' ≤ d₁ + d₂
        cases d₁ with
        | zero =>
          have hdfz := hdf0 rfl
          rw [mobiusB_congr N (g := fun _ => 0) (fun x' => by dsimp only; rw [hdfz x', Int.zero_mul]) S',
              mobiusB_congr N (g := fun _ => 0) (fun x' => by dsimp only; rw [hdfz x', Int.zero_mul]) S',
              mobiusB_zero, Int.zero_add, Int.add_zero] at hne
          cases d₂ with
          | zero =>
            rw [mobiusB_congr N (g := fun _ => 0) (fun x' => by dsimp only; rw [hdg0 rfl x', Int.mul_zero]) S', mobiusB_zero] at hne
            exact False.elim (hne rfl)
          | succ d₂' =>
            have hb := hasDegreeLeB_mul N 0 d₂' f₀ dg hf₀ (hdg d₂' rfl) S' hne
            rw [Nat.zero_add] at hb ⊢; rw [Nat.add_comm 1 (weightB S')]; exact Nat.succ_le_succ hb
        | succ d₁' =>
          cases d₂ with
          | zero =>
            have hdgz := hdg0 rfl
            rw [mobiusB_congr N (g := fun _ => 0) (fun x' => by dsimp only; rw [hdgz x', Int.mul_zero]) S',
                mobiusB_congr N (g := fun _ => 0) (fun x' => by dsimp only; rw [hdgz x', Int.mul_zero]) S',
                mobiusB_zero, Int.add_zero, Int.add_zero] at hne
            have hb := hasDegreeLeB_mul N d₁' 0 df g₀ (hdf d₁' rfl) hg₀ S' hne
            rw [Nat.add_zero] at hb ⊢; rw [Nat.add_comm 1 (weightB S'), Nat.add_comm (d₁' + 1) 0, Nat.zero_add]
            exact Nat.succ_le_succ hb
          | succ d₂' =>
            have hm1 := hasDegreeLeB_mul N d₁' (d₂' + 1) df g₀ (hdf d₁' rfl) hg₀
            have hm2 := hasDegreeLeB_mono (by rw [Nat.add_assoc, Nat.add_comm 1 d₂', ← Nat.add_assoc])
              (hasDegreeLeB_mul N (d₁' + 1) d₂' f₀ dg hf₀ (hdg d₂' rfl))
            have hm3 := hasDegreeLeB_mono (Nat.add_le_add_left (Nat.le_succ d₂') d₁')
              (hasDegreeLeB_mul N d₁' d₂' df dg (hdf d₁' rfl) (hdg d₂' rfl))
            have hb := hasDegreeLeB_add (hasDegreeLeB_add hm1 hm2) hm3 S' hne
            rw [Nat.add_comm 1 (weightB S'), Nat.add_assoc d₁' 1 (d₂' + 1), Nat.add_comm 1 (d₂' + 1), ← Nat.add_assoc d₁']
            exact Nat.succ_le_succ hb

theorem hasDegreeLeB_sub {N d : Nat} {f g : BVec N → Int}
    (hf : HasDegreeLeB N d (mobiusB N f)) (hg : HasDegreeLeB N d (mobiusB N g)) :
    HasDegreeLeB N d (mobiusB N (fun x => f x - g x)) := by
  have hneg : HasDegreeLeB N d (mobiusB N (fun x => (-1 : Int) * g x)) := by
    simpa [Nat.zero_add] using hasDegreeLeB_mul N 0 d (fun _ => (-1 : Int)) g (hasDegreeLeB_const N 0 (-1)) hg
  intro S hne
  rw [mobiusB_congr N (g := fun x => f x + (-1 : Int) * g x) (fun x => by
    dsimp only; rw [Int.sub_eq_add_neg, ← Int.one_mul (g x), ← Int.neg_mul, Int.one_mul]) S, mobiusB_add] at hne
  exact hasDegreeLeB_add hf hneg S hne

theorem hasDegreeLeB_coord : (N : Nat) → (k : Fin N) →
    HasDegreeLeB N 1 (mobiusB N (fun x => if x.get k then 1 else 0))
  | 0, k => k.elim0
  | N + 1, k => by
    intro S hne
    cases S with
    | cons b St =>
      by_cases hk0 : k.val = 0
      · have hk : k = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext hk0
        rw [hk] at hne
        cases b
        · rw [mobiusB_congr N (g := fun _ => 0) (fun _ => rfl) St, mobiusB_zero] at hne; exact False.elim (hne rfl)
        · rw [mobiusB_congr N (g := fun _ => 1) (fun _ => rfl) St, mobiusB_const] at hne
          by_cases hw : weightB St = 0
          · change 1 + weightB St ≤ 1; rw [hw]; exact Nat.le_refl 1
          · rw [if_neg hw] at hne; exact False.elim (hne rfl)
      · let k' : Fin N := ⟨k.val - 1, sub_one_lt_of_lt_succ hk0 k.isLt⟩
        have heval : ∀ b₀ (x' : BVec N), (BVec.cons b₀ x').get k = x'.get k' := by
          intro b₀ x'; simp only [BVec.get, dif_neg hk0]; rfl
        cases b
        · rw [mobiusB_congr N (g := fun x' => if x'.get k' then 1 else 0) (fun x' => by dsimp only; rw [heval]) St] at hne
          exact hasDegreeLeB_coord N k' St hne
        · rw [mobiusB_congr N (g := fun _ => 0) (fun x' => by dsimp only; rw [heval, heval, Int.sub_self]) St,
              mobiusB_zero] at hne
          exact False.elim (hne rfl)

theorem hasDegreeLeB_sumB (N K d : Nat) (f : BVec K → BVec N → Int)
    (hf : ∀ w, HasDegreeLeB N d (mobiusB N (f w))) :
    HasDegreeLeB N d (mobiusB N (fun x => sumB K (fun w => f w x))) := by
  induction K with
  | zero => exact hf .nil
  | succ K ih =>
    have h0 := ih (fun w' => f (.cons false w')) (fun w' => hf _)
    have h1 := ih (fun w' => f (.cons true w')) (fun w' => hf _)
    intro S hne
    rw [mobiusB_congr N (g := fun x => sumB K (fun w' => f (.cons false w') x) + sumB K (fun w' => f (.cons true w') x))
      (fun _ => rfl) S, mobiusB_add] at hne
    exact hasDegreeLeB_add h0 h1 S hne

theorem hasDegreeLeB_sumFin (N M d : Nat) (f : Fin M → BVec N → Int)
    (hf : ∀ i, HasDegreeLeB N d (mobiusB N (f i))) :
    HasDegreeLeB N d (mobiusB N (fun x => sumFin (· + ·) 0 M (fun i => f i x))) := by
  induction M with
  | zero => exact hasDegreeLeB_zero_fn N d
  | succ M ih =>
    have h0 := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _)
    have h1 := hf ⟨M, Nat.lt_succ_self M⟩
    intro S hne
    rw [mobiusB_congr N (g := fun x => sumFin (· + ·) 0 M (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ x) +
      f ⟨M, Nat.lt_succ_self M⟩ x) (fun _ => rfl) S, mobiusB_add] at hne
    exact hasDegreeLeB_add h0 h1 S hne

theorem hasDegreeLeB_prodFin (N M d : Nat) (f : Fin M → BVec N → Int)
    (hf : ∀ i, HasDegreeLeB N d (mobiusB N (f i))) :
    HasDegreeLeB N (M * d) (mobiusB N (fun x => prodFin M (fun i => f i x))) := by
  induction M with
  | zero => exact hasDegreeLeB_const N (0 * d) 1
  | succ M ih =>
    have h0 := ih (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => hf _)
    have h1 := hf ⟨M, Nat.lt_succ_self M⟩
    rw [Nat.succ_mul]
    exact hasDegreeLeB_mul N (M * d) d _ _ h0 h1

def prodValB : {N : Nat} → BVec N → (Fin N → Int) → Int
  | 0, .nil, _        => 1
  | _ + 1, .cons s₀ St, y =>
    (if s₀ then y ⟨0, Nat.zero_lt_succ _⟩ else 1) * prodValB St (fun i => y ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

private theorem prodValB_eq_subsetB : {N : Nat} → (S x : BVec N) →
    prodValB S (fun i => if x.get i then 1 else 0) = if subsetB S x then 1 else 0
  | 0, .nil, .nil => rfl
  | _ + 1, .cons s₀ St, .cons x₀ xt => by
    simp only [prodValB, subsetB, BVec.get, dif_pos rfl]
    rw [prodValB_eq_subsetB St xt]
    cases s₀ <;> cases x₀ <;> cases subsetB St xt <;> rfl

private theorem hasDegreeLeB_prodValB_subst :
    ∀ (N K : Nat) (S : BVec N) (u : Fin N → BVec K → Int),
      (∀ i, HasDegreeLeB K 1 (mobiusB K (u i))) →
      HasDegreeLeB K (weightB S) (mobiusB K (fun p => prodValB S (fun i => u i p)))
  | 0, K, .nil, _, _ => hasDegreeLeB_const K 0 1
  | N + 1, K, .cons s₀ St, u, hu => by
    simp only [weightB, prodValB]
    have htail := hasDegreeLeB_prodValB_subst N K St (fun i => u ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (fun i => hu _)
    cases s₀
    · simp only [Bool.false_eq_true, if_neg (by decide), Int.one_mul, Nat.zero_add]; exact htail
    · simp only [if_pos rfl]
      exact hasDegreeLeB_mul K 1 (weightB St) (u ⟨0, Nat.zero_lt_succ N⟩) _ (hu ⟨0, Nat.zero_lt_succ N⟩) htail

theorem hasDegreeLeB_subst (N K d : Nat) (f : BVec N → Int) (ρ : BVec K → BVec N)
    (hf : HasDegreeLeB N d (mobiusB N f))
    (hρ : ∀ i : Fin N, HasDegreeLeB K 1 (mobiusB K (fun p => if (ρ p).get i then 1 else 0))) :
    HasDegreeLeB K d (mobiusB K (fun p => f (ρ p))) := by
  have heq : ∀ p : BVec K, f (ρ p) =
      sumB N (fun S => mobiusB N f S * prodValB S (fun i => if (ρ p).get i then 1 else 0)) := fun p => by
    rw [← mobiusB_eval N f (ρ p)]
    unfold evalMLB
    exact sumB_congr N (fun S => by dsimp only; rw [prodValB_eq_subsetB])
  intro S₀ hne₀
  rw [mobiusB_congr K heq S₀] at hne₀
  apply hasDegreeLeB_sumB K N d (fun S p => mobiusB N f S * prodValB S (fun i => if (ρ p).get i then 1 else 0)) _ S₀ hne₀
  intro S
  by_cases hc : mobiusB N f S = 0
  · intro S' hne'
    rw [mobiusB_congr K (g := fun _ => 0) (fun p => by dsimp only; rw [hc, Int.zero_mul]) S', mobiusB_zero] at hne'
    exact False.elim (hne' rfl)
  · have hmul := hasDegreeLeB_mul K 0 (weightB S) (fun _ => mobiusB N f S)
      (fun p => prodValB S (fun i => if (ρ p).get i then 1 else 0))
      (hasDegreeLeB_const K 0 (mobiusB N f S))
      (hasDegreeLeB_prodValB_subst N K S (fun i p => if (ρ p).get i then 1 else 0) hρ)
    rw [Nat.zero_add] at hmul
    exact hasDegreeLeB_mono (hf S hc) hmul

private theorem bit_pos_lt (n m : Nat) (cIdx : Fin m) (lIdx : Fin 3) (bit : Nat) (hbit : bit < n + 1) :
    cIdx.val * (3 * (n + 1)) + lIdx.val * (n + 1) + bit < m * (3 * (n + 1)) := by
  have h1 : cIdx.val * (3 * (n + 1)) + lIdx.val * (n + 1) + bit <
      cIdx.val * (3 * (n + 1)) + (lIdx.val + 1) * (n + 1) := by
    rw [Nat.succ_mul, Nat.add_assoc]; exact Nat.add_lt_add_left hbit _
  have h3 : cIdx.val * (3 * (n + 1)) + (lIdx.val + 1) * (n + 1) ≤ (cIdx.val + 1) * (3 * (n + 1)) := by
    rw [Nat.succ_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_right (n + 1) lIdx.isLt) _
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h3 (Nat.mul_le_mul_right _ cIdx.isLt))

def varBit {n m : Nat} (cIdx : Fin m) (lIdx : Fin 3) (i : Fin n) : Fin (m * (3 * (n + 1))) :=
  ⟨cIdx.val * (3 * (n + 1)) + lIdx.val * (n + 1) + i.val, bit_pos_lt n m cIdx lIdx i.val (Nat.lt_succ_of_lt i.isLt)⟩

def polBit {n m : Nat} (cIdx : Fin m) (lIdx : Fin 3) : Fin (m * (3 * (n + 1))) :=
  ⟨cIdx.val * (3 * (n + 1)) + lIdx.val * (n + 1) + n, bit_pos_lt n m cIdx lIdx n (Nat.lt_succ_self n)⟩

def litEvalBits (n m : Nat) (cIdx : Fin m) (lIdx : Fin 3) (w : Fin n → Bool)
    (bits : Fin (m * (3 * (n + 1))) → Bool) : Int :=
  sumFin (· + ·) 0 n (fun i => (if bits (varBit cIdx lIdx i) then 1 else 0) *
    (if w i then (if bits (polBit cIdx lIdx) then 1 else 0) else 1 - (if bits (polBit cIdx lIdx) then 1 else 0)))

def clauseEvalBits (n m : Nat) (cIdx : Fin m) (w : Fin n → Bool) (bits : Fin (m * (3 * (n + 1))) → Bool) : Int :=
  1 - (1 - litEvalBits n m cIdx ⟨0, by decide⟩ w bits) *
      ((1 - litEvalBits n m cIdx ⟨1, by decide⟩ w bits) * (1 - litEvalBits n m cIdx ⟨2, by decide⟩ w bits))

def satCountPolyB (n m : Nat) (v : BVec (m * (3 * (n + 1)))) : Int :=
  sumB n (fun w => prodFin m (fun cIdx => clauseEvalBits n m cIdx w.get v.get))

theorem satCountPolyB_degree_le (n m : Nat) :
    HasDegreeLeB (m * (3 * (n + 1))) (6 * m) (mobiusB (m * (3 * (n + 1))) (satCountPolyB n m)) := by
  let N := m * (3 * (n + 1))
  apply hasDegreeLeB_sumB N n (6 * m); intro w
  have hprod := hasDegreeLeB_prodFin N m 6 (fun cIdx v => clauseEvalBits n m cIdx w.get v.get) (fun cIdx => by
    have hlit : ∀ lIdx : Fin 3, HasDegreeLeB N 2 (mobiusB N (fun v => litEvalBits n m cIdx lIdx w.get v.get)) := fun lIdx => by
      apply hasDegreeLeB_sumFin N n 2; intro i
      have hv := hasDegreeLeB_coord N (varBit cIdx lIdx i)
      have hp : HasDegreeLeB N 1 (mobiusB N (fun v => if w.get i then (if v.get (polBit cIdx lIdx) then 1 else 0)
          else 1 - (if v.get (polBit cIdx lIdx) then 1 else 0))) := by
        cases hwv : w.get i
        · exact hasDegreeLeB_sub (hasDegreeLeB_const N 1 1) (hasDegreeLeB_coord N (polBit cIdx lIdx))
        · exact hasDegreeLeB_coord N (polBit cIdx lIdx)
      exact hasDegreeLeB_mul N 1 1 _ _ hv hp
    have h0 := hasDegreeLeB_sub (hasDegreeLeB_const N 2 1) (hlit ⟨0, by decide⟩)
    have h1 := hasDegreeLeB_sub (hasDegreeLeB_const N 2 1) (hlit ⟨1, by decide⟩)
    have h2 := hasDegreeLeB_sub (hasDegreeLeB_const N 2 1) (hlit ⟨2, by decide⟩)
    exact hasDegreeLeB_sub (hasDegreeLeB_const N 6 1) (hasDegreeLeB_mul N 2 4 _ _ h0 (hasDegreeLeB_mul N 2 2 _ _ h1 h2)))
  rwa [Nat.mul_comm m 6] at hprod

private theorem encodeCNF3_bit {n m : Nat} (φ : Fin m → Clause3 n)
    (cIdx : Fin m) (lIdx : Fin 3) (bit : Nat) (hbit : bit < n + 1) :
    let k : Fin (m * (3 * (n + 1))) :=
      ⟨cIdx.val * (3 * (n + 1)) + lIdx.val * (n + 1) + bit, bit_pos_lt n m cIdx lIdx bit hbit⟩
    let c := φ cIdx
    let l := if lIdx.val = 0 then c.l₁ else if lIdx.val = 1 then c.l₂ else c.l₃
    encodeCNF3 n m φ k = if bit < n then decide (bit = l.var.val) else l.pos := by
  simp only [encodeCNF3]
  have hpos_np1 : 0 < n + 1 := Nat.succ_pos n
  have hpos_stride : 0 < 3 * (n + 1) := Nat.mul_pos (by decide) hpos_np1
  have hrem_lt : lIdx.val * (n + 1) + bit < 3 * (n + 1) := by
    have h1 : lIdx.val * (n + 1) + bit < (lIdx.val + 1) * (n + 1) := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left hbit _
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right (n + 1) lIdx.isLt)
  have hsum : cIdx.val * (3 * (n + 1)) + lIdx.val * (n + 1) + bit =
      (3 * (n + 1)) * cIdx.val + (lIdx.val * (n + 1) + bit) := by rw [Nat.mul_comm cIdx.val, Nat.add_assoc]
  have hcDiv : (cIdx.val * (3 * (n + 1)) + lIdx.val * (n + 1) + bit) / (3 * (n + 1)) = cIdx.val := by
    rw [hsum, Nat.mul_add_div hpos_stride, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
  have hcMod : (cIdx.val * (3 * (n + 1)) + lIdx.val * (n + 1) + bit) % (3 * (n + 1)) = lIdx.val * (n + 1) + bit := by
    rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hlDiv : (lIdx.val * (n + 1) + bit) / (n + 1) = lIdx.val := by
    rw [Nat.mul_comm lIdx.val (n + 1), Nat.mul_add_div hpos_np1, Nat.div_eq_of_lt hbit, Nat.add_zero]
  have hbMod : (lIdx.val * (n + 1) + bit) % (n + 1) = bit := by
    rw [Nat.mul_comm lIdx.val (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hbit]
  rw [hcDiv, hcMod, hlDiv, hbMod, dif_pos cIdx.isLt]; rfl

def orIntB (K : Nat) (p : BVec K) : Int := if allFin K (fun i => !(p.get i)) then 0 else 1

private theorem allFin_consB (K : Nat) (b : Bool) (p' : BVec K) :
    allFin (K + 1) (fun i => !((BVec.cons b p').get i)) = (!b) && allFin K (fun i => !(p'.get i)) := by
  apply bool_eq_of_true_iff; constructor
  · intro h; have hall := (allFin_true_iff _).mp h
    have hb := hall ⟨0, Nat.zero_lt_succ K⟩
    have hp := (allFin_true_iff _).mpr (fun i => hall ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    rw [hb, hp]; rfl
  · intro h; cases hb : !b
    · rw [hb, Bool.false_and] at h; cases h
    · rw [hb, Bool.true_and] at h
      apply allFin_eq_true_of; intro i
      by_cases h0 : i.val = 0
      · have hi : i = ⟨0, Nat.zero_lt_succ K⟩ := Fin.ext h0; rw [hi]; exact hb
      · exact (allFin_true_iff _).mp h ⟨i.val - 1, sub_one_lt_of_lt_succ h0 i.isLt⟩

theorem mobiusB_orInt_top_nonzero :
    ∀ n : Nat, mobiusB (n + 1) (orIntB (n + 1)) (BVec.allTrue (n + 1)) ≠ 0
  | 0 => by decide
  | n + 1 => by
    have htop0 : ∀ x' : BVec (n + 1), orIntB (n + 2) (.cons true x') = 1 := fun x' => by
      unfold orIntB; rw [allFin_consB]; rfl
    have htop1 : ∀ x' : BVec (n + 1), orIntB (n + 2) (.cons false x') = orIntB (n + 1) x' := fun x' => by
      unfold orIntB; rw [allFin_consB]; rfl
    have hm : mobiusB (n + 2) (orIntB (n + 2)) (BVec.allTrue (n + 2)) =
        mobiusB (n + 1) (fun x' => 1 - orIntB (n + 1) x') (BVec.allTrue (n + 1)) :=
      mobiusB_congr (n + 1) (fun x' => by dsimp only; rw [htop0 x', htop1 x']) (BVec.allTrue (n + 1))
    have hc0 : mobiusB (n + 1) (fun _ => (1 : Int)) (BVec.allTrue (n + 1)) = 0 := by
      rw [mobiusB_const, weightB_allTrue]; rw [if_neg (Nat.succ_ne_zero n)]
    have hneg : mobiusB (n + 1) (fun x' => -orIntB (n + 1) x') (BVec.allTrue (n + 1)) =
        -mobiusB (n + 1) (orIntB (n + 1)) (BVec.allTrue (n + 1)) := by
      have hz : mobiusB (n + 1) (fun x' => orIntB (n + 1) x' + -orIntB (n + 1) x') (BVec.allTrue (n + 1)) = 0 := by
        rw [mobiusB_congr (n + 1) (g := fun _ => 0) (fun x' => int_add_neg_self _) _, mobiusB_zero]
      rw [mobiusB_add] at hz
      have := congrArg (· + -mobiusB (n + 1) (orIntB (n + 1)) (BVec.allTrue (n + 1))) hz
      rw [Int.add_comm (mobiusB (n + 1) (orIntB (n + 1)) _), Int.add_assoc,
          int_add_neg_self, Int.add_zero, Int.zero_add] at this
      exact this
    have hdiff : mobiusB (n + 1) (fun x' => 1 - orIntB (n + 1) x') (BVec.allTrue (n + 1)) =
        -mobiusB (n + 1) (orIntB (n + 1)) (BVec.allTrue (n + 1)) := by
      rw [mobiusB_congr (n + 1) (g := fun x' => (1 : Int) + -orIntB (n + 1) x')
            (fun x' => Int.sub_eq_add_neg 1 (orIntB (n + 1) x')) _,
          mobiusB_add, hc0, Int.zero_add, hneg]
    rw [hm, hdiff]
    intro hn
    have hp : mobiusB (n + 1) (orIntB (n + 1)) (BVec.allTrue (n + 1)) = 0 := by
      have := congrArg Neg.neg hn; simpa [Int.neg_neg] using this
    exact mobiusB_orInt_top_nonzero n hp

def chainClause (n : Nat) (hn : 1 ≤ n) (c : Fin (n + 1)) (pol : Bool) : Clause3 n :=
  if hc0 : c.val = 0 then ⟨⟨⟨0, hn⟩, true⟩, ⟨⟨0, hn⟩, true⟩, ⟨⟨0, hn⟩, !pol⟩⟩
  else if hcn : c.val < n then
    let prev : Fin n := ⟨c.val - 1, Nat.lt_of_lt_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero hc0) Nat.zero_lt_one) hcn⟩
    ⟨⟨prev, false⟩, ⟨⟨c.val, hcn⟩, true⟩, ⟨⟨c.val, hcn⟩, !pol⟩⟩
  else
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
    ⟨⟨last, false⟩, ⟨last, false⟩, ⟨last, pol⟩⟩

def chainCNF (n : Nat) (hn : 1 ≤ n) (p : Fin (n + 1) → Bool) : Fin (n + 1) → Clause3 n :=
  fun c => chainClause n hn c (p c)

private def scanFirstTrue (K : Nat) (p : Fin K → Bool) :
    (k : Nat) → (hk : k ≤ K) →
    (allFin k (fun i => !(p ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩)) = false) →
    ∃ c : Fin K, p c = true
  | 0, _, h => by cases h
  | k + 1, hk, h =>
    cases hpv : p ⟨k, hk⟩
    · have htail : allFin k (fun i => !(p ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩)) = false := by
        simpa [allFin, hpv] using h
      exact scanFirstTrue K p k (Nat.le_of_succ_le hk) htail
    · exact ⟨⟨k, hk⟩, hpv⟩

private theorem chainCNF_sat_iff (n : Nat) (hn : 1 ≤ n) (p : Fin (n + 1) → Bool) :
    IsSatisfiable3 n (n + 1) (chainCNF n hn p) ↔ ∃ c : Fin (n + 1), p c = true := by
  constructor
  · intro ⟨w, hw⟩
    cases hpall : allFin (n + 1) (fun c => !(p c))
    · exact scanFirstTrue (n + 1) p (n + 1) (Nat.le_refl _) hpall
    · have hall_np := (allFin_true_iff _).mp hpall
      have hp_false : ∀ c, p c = false := fun c => by cases hpc : p c; rfl; have := hall_np c; rw [hpc] at this; cases this
      have hall := (allFin_true_iff _).mp hw
      have htrue : ∀ i : Nat, (hi : i < n) → w ⟨i, hi⟩ = true := by
        intro i; induction i with
        | zero =>
          intro hi; have h0 := hall ⟨0, Nat.zero_lt_succ n⟩
          simp only [chainCNF, chainClause, dif_pos rfl, evalClause3, evalLit, hp_false ⟨0, Nat.zero_lt_succ n⟩] at h0
          simpa using h0
        | succ i ih =>
          intro hi; have hlt : i < n := Nat.lt_trans (Nat.lt_succ_self i) hi
          have hci := hall ⟨i + 1, Nat.lt_succ_of_lt hi⟩
          simp only [chainCNF, chainClause, dif_neg (Nat.succ_ne_zero i), dif_pos hi,
                     evalClause3, evalLit, hp_false ⟨i + 1, Nat.lt_succ_of_lt hi⟩] at hci
          have hprev : (⟨(i + 1) - 1, Nat.lt_of_lt_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero (Nat.succ_ne_zero i)) Nat.zero_lt_one) hi⟩ : Fin n) = ⟨i, hlt⟩ := Fin.ext rfl
          rw [hprev, ih hlt] at hci; simpa using hci
      have hlast := hall ⟨n, Nat.lt_succ_self n⟩
      simp only [chainCNF, chainClause, dif_neg (Nat.ne_of_gt hn), dif_neg (Nat.lt_irrefl n),
                 evalClause3, evalLit, hp_false ⟨n, Nat.lt_succ_self n⟩] at hlast
      rw [htrue (n - 1) (Nat.sub_lt hn Nat.zero_lt_one)] at hlast; cases hlast
  · rintro ⟨c₀, hc₀⟩
    refine ⟨fun i => decide (i.val < c₀.val), allFin_eq_true_of _ (fun c => ?_)⟩
    by_cases hcc0 : c = c₀
    · subst hcc0; simp only [chainCNF, chainClause]; split
      · simp [evalClause3, evalLit, hc₀]; cases decide (0 < c.val) <;> rfl
      · simp [evalClause3, evalLit, hc₀]; cases decide (c.val < c.val) <;> rfl
      · simp [evalClause3, evalLit, hc₀]; cases decide (n - 1 < c.val) <;> rfl
    · simp only [chainCNF, chainClause]
      by_cases hc_0 : c.val = 0
      · rw [dif_pos hc_0]; have h0lt : 0 < c₀.val := Nat.pos_of_ne_zero (fun h0 => hcc0 (Fin.ext (hc_0.trans h0.symm)))
        simp [evalClause3, evalLit, h0lt]
      · rw [dif_neg hc_0]
        by_cases hcn : c.val < n
        · rw [dif_pos hcn]; simp only [evalClause3, evalLit]
          by_cases hlt : c.val < c₀.val
          · simp [hlt]
          · have hgt : c₀.val < c.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (fun h => hcc0 (Fin.ext h.symm))
            have hnot : ¬ (c.val - 1 < c₀.val) := Nat.not_lt_of_le (Nat.sub_le_sub_right (Nat.succ_le_of_lt hgt) 1)
            simp [hnot]
        · rw [dif_neg hcn]
          have hcn_eq : c.val = n := Nat.le_antisymm (Nat.le_of_lt_succ c.isLt) (Nat.le_of_not_lt hcn)
          have hlt0 : c₀.val < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ c₀.isLt) (fun h => hcc0 (Fin.ext (hcn_eq.trans h.symm)))
          have hnot : ¬ (n - 1 < c₀.val) := Nat.not_lt_of_le (Nat.sub_le_sub_right (Nat.succ_le_of_lt hlt0) 1)
          simp [evalClause3, evalLit, hnot]

theorem sat3_multilinear_degree_gt_n (n : Nat) (hn : 1 ≤ n)
    (C : BoolCircuit ((n + 1) * (3 * (n + 1)))) (hC : DecidesSAT3 n (n + 1) C) :
    ¬ HasDegreeLeB ((n + 1) * (3 * (n + 1))) n
        (mobiusB ((n + 1) * (3 * (n + 1))) (fun v => if evalBoolCircuit C v.get then 1 else 0)) := by
  intro hdeg
  let N := (n + 1) * (3 * (n + 1))
  let ρ : BVec (n + 1) → BVec N := fun p => BVec.ofFn N (encodeCNF3 n (n + 1) (chainCNF n hn p.get))
  have hρ : ∀ k : Fin N, HasDegreeLeB (n + 1) 1 (mobiusB (n + 1) (fun p => if (ρ p).get k then 1 else 0)) := by
    intro k S hne
    let strideC := 3 * (n + 1); let cIdx := k.val / strideC; let rem := k.val % strideC
    let lIdx := rem / (n + 1); let bit := rem % (n + 1)
    have hc : cIdx < n + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact k.isLt)
    rw [mobiusB_congr (n + 1) (fun p => by
      dsimp only; rw [BVec.get_ofFn]; simp only [encodeCNF3, dif_pos hc, chainCNF]) S] at hne
    by_cases hbn : bit < n
    · rw [mobiusB_congr (n + 1) (fun p => by dsimp only; rw [if_pos hbn]) S] at hne
      by_cases hl0 : lIdx = 0
      · rw [mobiusB_congr (n + 1) (fun p => by dsimp only; rw [if_pos hl0]) S] at hne
        simp only [chainClause] at hne; split at hne <;> exact hasDegreeLeB_const (n + 1) 1 _ S hne
      · by_cases hl1 : lIdx = 1
        · rw [mobiusB_congr (n + 1) (fun p => by dsimp only; rw [if_neg hl0, if_pos hl1]) S] at hne
          simp only [chainClause] at hne; split at hne <;> exact hasDegreeLeB_const (n + 1) 1 _ S hne
        · rw [mobiusB_congr (n + 1) (fun p => by dsimp only; rw [if_neg hl0, if_neg hl1]) S] at hne
          simp only [chainClause] at hne; split at hne <;> exact hasDegreeLeB_const (n + 1) 1 _ S hne
    · rw [mobiusB_congr (n + 1) (fun p => by dsimp only; rw [if_neg hbn]) S] at hne
      by_cases hl0 : lIdx = 0
      · rw [mobiusB_congr (n + 1) (fun p => by dsimp only; rw [if_pos hl0]) S] at hne
        simp only [chainClause] at hne; split at hne <;> exact hasDegreeLeB_const (n + 1) 1 _ S hne
      · by_cases hl1 : lIdx = 1
        · rw [mobiusB_congr (n + 1) (fun p => by dsimp only; rw [if_neg hl0, if_pos hl1]) S] at hne
          simp only [chainClause] at hne; split at hne <;> exact hasDegreeLeB_const (n + 1) 1 _ S hne
        · rw [mobiusB_congr (n + 1) (fun p => by dsimp only; rw [if_neg hl0, if_neg hl1]) S] at hne
          simp only [chainClause] at hne
          by_cases hc0 : cIdx = 0
          · rw [mobiusB_congr (n + 1) (fun p => by dsimp only; rw [dif_pos hc0]) S] at hne
            have hsub := hasDegreeLeB_sub (hasDegreeLeB_const (n + 1) 1 1) (hasDegreeLeB_coord (n + 1) ⟨cIdx, hc⟩)
            rw [mobiusB_congr (n + 1) (fun p => by
              dsimp only; cases p.get ⟨cIdx, hc⟩ <;> rfl) S] at hsub
            exact hsub S hne
          · by_cases hcn : cIdx < n
            · rw [mobiusB_congr (n + 1) (fun p => by dsimp only; rw [dif_neg hc0, dif_pos hcn]) S] at hne
              have hsub := hasDegreeLeB_sub (hasDegreeLeB_const (n + 1) 1 1) (hasDegreeLeB_coord (n + 1) ⟨cIdx, hc⟩)
              rw [mobiusB_congr (n + 1) (fun p => by
                dsimp only; cases p.get ⟨cIdx, hc⟩ <;> rfl) S] at hsub
              exact hsub S hne
            · rw [mobiusB_congr (n + 1) (fun p => by dsimp only; rw [dif_neg hc0, dif_neg hcn]) S] at hne
              exact hasDegreeLeB_coord (n + 1) ⟨cIdx, hc⟩ S hne
  have hsub := hasDegreeLeB_subst N (n + 1) n (fun v => if evalBoolCircuit C v.get then 1 else 0) ρ hdeg hρ
  have hor_eq : ∀ p : BVec (n + 1), (if evalBoolCircuit C (ρ p).get then (1 : Int) else 0) = orIntB (n + 1) p := by
    intro p
    rw [evalBoolCircuit_congr C (BVec.get_ofFn N (encodeCNF3 n (n + 1) (chainCNF n hn p.get)))]
    unfold orIntB
    cases hall : allFin (n + 1) (fun i => !(p.get i))
    · have hex := scanFirstTrue (n + 1) p.get (n + 1) (Nat.le_refl _) hall
      rw [(hC (chainCNF n hn p.get)).mpr ((chainCNF_sat_iff n hn p.get).mpr hex)]; rfl
    · have hnone : ¬ ∃ c : Fin (n + 1), p.get c = true := fun ⟨c, hc⟩ => by
        have hnp := (allFin_true_iff _).mp hall c; rw [hc] at hnp; cases hnp
      cases hv : evalBoolCircuit C (encodeCNF3 n (n + 1) (chainCNF n hn p.get))
      · rfl
      · exact False.elim (hnone ((chainCNF_sat_iff n hn p.get).mp ((hC (chainCNF n hn p.get)).mp hv)))
  have hbound := hsub (BVec.allTrue (n + 1)) (by
    rw [mobiusB_congr (n + 1) hor_eq (BVec.allTrue (n + 1))]
    exact mobiusB_orInt_top_nonzero n)
  rw [weightB_allTrue] at hbound
  exact Nat.not_succ_le_self n hbound

def gateResidual {N : Nat} : {M : Nat} → ArithDAG N M → (Fin N → Int) → (Fin M → Int) → Fin M → Int
  | 0, .empty, _, _, j => j.elim0
  | M + 1, .push A op, x, w, j =>
    if h : j.val < M then gateResidual A x (fun k => w ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) ⟨j.val, h⟩
    else w ⟨M, Nat.lt_succ_self M⟩ - evalArithOp x (fun k => w ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) op

theorem evalArithWires_satisfies_gateResidual {N : Nat} :
    {M : Nat} → (A : ArithDAG N M) → (x : Fin N → Int) → ∀ j : Fin M, gateResidual A x (evalArithWires A x) j = 0
  | 0, .empty, _, j => j.elim0
  | M + 1, .push A op, x, j => by
    simp only [gateResidual]
    have heq : ∀ k : Fin M, evalArithWires (.push A op) x ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = evalArithWires A x k :=
      fun k => evalArithWires_push_lt A op x k
    by_cases h : j.val < M
    · rw [dif_pos h]
      have hres := evalArithWires_satisfies_gateResidual A x ⟨j.val, h⟩
      -- transport gateResidual via congruence on front wires
      have hgr : ∀ (w₁ w₂ : Fin M → Int), (∀ k, w₁ k = w₂ k) →
          ∀ j', gateResidual A x w₁ j' = gateResidual A x w₂ j' := by
        clear h hres j; induction A with
        | empty => intro _ _ _ j'; exact j'.elim0
        | @push K A' op' ih =>
          intro w₁ w₂ hw j'; simp only [gateResidual]
          by_cases hj : j'.val < K
          · rw [dif_pos hj, dif_pos hj]; exact ih _ _ (fun k => hw _) ⟨j'.val, hj⟩
          · rw [dif_neg hj, dif_neg hj, hw ⟨K, Nat.lt_succ_self K⟩]
            cases op' with
            | const _ => rfl
            | add g₁ g₂ => simp only [evalArithOp]; rw [evalRef_congr (fun _ => rfl) (fun k => hw _) g₁, evalRef_congr (fun _ => rfl) (fun k => hw _) g₂]
            | sub g₁ g₂ => simp only [evalArithOp]; rw [evalRef_congr (fun _ => rfl) (fun k => hw _) g₁, evalRef_congr (fun _ => rfl) (fun k => hw _) g₂]
            | mul g₁ g₂ => simp only [evalArithOp]; rw [evalRef_congr (fun _ => rfl) (fun k => hw _) g₁, evalRef_congr (fun _ => rfl) (fun k => hw _) g₂]
      rw [hgr _ _ heq ⟨j.val, h⟩]; exact hres
    · rw [dif_neg h, evalArithWires_push_last]
      have hop : evalArithOp x (fun k : Fin M => evalArithWires (.push A op) x ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) op =
                 evalArithOp x (evalArithWires A x) op := by
        cases op with
        | const _ => rfl
        | add g₁ g₂ => simp only [evalArithOp]; rw [evalRef_congr (fun _ => rfl) heq g₁, evalRef_congr (fun _ => rfl) heq g₂]
        | sub g₁ g₂ => simp only [evalArithOp]; rw [evalRef_congr (fun _ => rfl) heq g₁, evalRef_congr (fun _ => rfl) heq g₂]
        | mul g₁ g₂ => simp only [evalArithOp]; rw [evalRef_congr (fun _ => rfl) heq g₁, evalRef_congr (fun _ => rfl) heq g₂]
      rw [hop, Int.sub_self]

theorem gateResidual_unique {N : Nat} :
    {M : Nat} → (A : ArithDAG N M) → (x : Fin N → Int) → (w : Fin M → Int) →
    (∀ j : Fin M, gateResidual A x w j = 0) → ∀ j : Fin M, w j = evalArithWires A x j
  | 0, .empty, _, _, _, j => j.elim0
  | M + 1, .push A op, x, w, hres, j => by
    let wFront : Fin M → Int := fun k => w ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩
    have ih := gateResidual_unique A x wFront (fun k => by
      have hk := hres ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩; simp only [gateResidual, dif_pos k.isLt] at hk; exact hk)
    by_cases h : j.val < M
    · exact (ih ⟨j.val, h⟩).trans (evalArithWires_push_lt A op x ⟨j.val, h⟩).symm
    · have heq : j = ⟨M, Nat.lt_succ_self M⟩ :=
        Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_lt h))
      have hlast := hres ⟨M, Nat.lt_succ_self M⟩; simp only [gateResidual, dif_neg (Nat.lt_irrefl M)] at hlast
      have heq_last := int_eq_of_sub_eq_zero hlast
      have hop : evalArithOp x wFront op = evalArithOp x (evalArithWires A x) op := by
        cases op with
        | const _ => rfl
        | add g₁ g₂ => simp only [evalArithOp]; rw [evalRef_congr (fun _ => rfl) ih g₁, evalRef_congr (fun _ => rfl) ih g₂]
        | sub g₁ g₂ => simp only [evalArithOp]; rw [evalRef_congr (fun _ => rfl) ih g₁, evalRef_congr (fun _ => rfl) ih g₂]
        | mul g₁ g₂ => simp only [evalArithOp]; rw [evalRef_congr (fun _ => rfl) ih g₁, evalRef_congr (fun _ => rfl) ih g₂]
      rw [heq, heq_last, hop, evalArithWires_push_last]

theorem gateResidual_jacobian_lower_unitriangular {N : Nat} :
    {M : Nat} → (A : ArithDAG N M) → (x : Fin N → Int) →
    ∀ (w₁ w₂ : Fin M → Int) (j : Fin M),
      (∀ k : Fin M, k.val ≤ j.val → w₁ k = w₂ k) → gateResidual A x w₁ j = gateResidual A x w₂ j
  | 0, .empty, _, _, _, j, _ => j.elim0
  | M + 1, .push A op, x, w₁, w₂, j, hle => by
    simp only [gateResidual]
    by_cases hj : j.val < M
    · rw [dif_pos hj, dif_pos hj]
      exact gateResidual_jacobian_lower_unitriangular A x _ _ ⟨j.val, hj⟩ (fun k hk =>
        hle ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ (Nat.le_trans hk (Nat.le_of_lt hj)))
    · rw [dif_neg hj, dif_neg hj]
      have heq : j.val = M := Nat.le_antisymm (Nat.le_of_lt_succ j.isLt) (Nat.le_of_not_lt hj)
      have hM := hle ⟨M, Nat.lt_succ_self M⟩ (Nat.le_of_eq heq.symm)
      have hfront : ∀ k : Fin M, w₁ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = w₂ ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ :=
        fun k => hle ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ (Nat.le_trans (Nat.le_of_lt k.isLt) (Nat.le_of_eq heq.symm))
      rw [hM]
      cases op with
      | const _ => rfl
      | add g₁ g₂ => simp only [evalArithOp]; rw [evalRef_congr (fun _ => rfl) hfront g₁, evalRef_congr (fun _ => rfl) hfront g₂]
      | sub g₁ g₂ => simp only [evalArithOp]; rw [evalRef_congr (fun _ => rfl) hfront g₁, evalRef_congr (fun _ => rfl) hfront g₂]
      | mul g₁ g₂ => simp only [evalArithOp]; rw [evalRef_congr (fun _ => rfl) hfront g₁, evalRef_congr (fun _ => rfl) hfront g₂]

theorem arith_iff_quadSystem {N : Nat} (A : ArithCircuit N) (x : Fin N → Int) (target : Int) :
    evalArithCircuit A x = target ↔
    ∃ w : Fin A.size → Int, (∀ j : Fin A.size, gateResidual A.gates x w j = 0) ∧ evalRef x w A.out = target := by
  constructor
  · intro h; exact ⟨evalArithWires A.gates x, evalArithWires_satisfies_gateResidual A.gates x, h⟩
  · rintro ⟨w, hres, hout⟩
    rw [← evalRef_congr (fun _ => rfl) (gateResidual_unique A.gates x w hres) A.out]; exact hout

theorem sat3_iff_arithQuadSystem {n m : Nat} (A : ArithCircuit (m * (3 * (n + 1))))
    (hA : DecidesSAT3Arith n m A) (φ : Fin m → Clause3 n) :
    IsSatisfiable3 n m φ ↔
    ∃ w : Fin A.size → Int,
      (∀ j : Fin A.size, gateResidual A.gates (boolToIntVec (encodeCNF3 n m φ)) w j = 0) ∧
      evalRef (boolToIntVec (encodeCNF3 n m φ)) w A.out = 1 :=
  Iff.trans (hA φ).1.symm (arith_iff_quadSystem A _ 1)

structure GrammarCancellationObstruction where
  inv : {N : Nat} → BoolCircuit N → Nat
  circuit_upper : ∃ c₀ k₀ : Nat, ∀ (N : Nat) (C : BoolCircuit N), inv C ≤ c₀ * C.size ^ k₀ + c₀
  sat3_lower : ∀ (c k : Nat), ∃ (n m : Nat), 1 ≤ n ∧ 2 ≤ m ∧
    ∀ (C : BoolCircuit (m * (3 * (n + 1)))), DecidesSAT3 n m C → c * (n + m) ^ k + c < inv C

structure MonodromyRankSeparation where
  rankInv : {N : Nat} → (M : Nat) → ArithDAG N M → GateRef N M → Nat
  poly_bound : ∃ c₀ k₀ : Nat, ∀ (N M : Nat) (A : ArithDAG N M) (out : GateRef N M),
    rankInv M A out ≤ c₀ * M ^ k₀ + c₀
  sat3_exponential_gap : ∀ (c k : Nat), ∃ (n m : Nat), 1 ≤ n ∧ 2 ≤ m ∧
    ∀ (A : ArithCircuit (m * (3 * (n + 1)))),
      (∀ φ : Fin m → Clause3 n,
        (IsSatisfiable3 n m φ ↔
          ∃ w : Fin A.size → Int,
            (∀ j : Fin A.size, gateResidual A.gates (boolToIntVec (encodeCNF3 n m φ)) w j = 0) ∧
            evalRef (boolToIntVec (encodeCNF3 n m φ)) w A.out = 1) ∧
        (evalArithCircuit A (boolToIntVec (encodeCNF3 n m φ)) = 0 ∨
         evalArithCircuit A (boolToIntVec (encodeCNF3 n m φ)) = 1)) →
      c * (n + m) ^ k + c < rankInv A.size A.gates A.out

def monodromyToGrammarObstruction (S : MonodromyRankSeparation) : GrammarCancellationObstruction where
  inv C := let A := boolToArith C; S.rankInv A.size A.gates A.out
  circuit_upper := by
    rcases S.poly_bound with ⟨c₀, k₀, hUp⟩
    let C₁ := c₀ * 4 ^ k₀ + c₀
    refine ⟨C₁, k₀, fun N C => ?_⟩
    have hA := hUp N (3 * C.size + 1) (boolToArith C).gates (boolToArith C).out
    change S.rankInv (boolToArith C).size (boolToArith C).gates (boolToArith C).out ≤ C₁ * C.size ^ k₀ + C₁
    by_cases h0 : C.size = 0
    · rw [h0, Nat.mul_zero, Nat.zero_add, Nat.one_pow, Nat.mul_one] at hA
      have h1 : c₀ + c₀ ≤ C₁ := Nat.add_le_add_right
        (by simpa [Nat.mul_one] using Nat.mul_le_mul_left c₀ (nat_one_le_pow 4 k₀ (by decide))) c₀
      exact Nat.le_trans hA (Nat.le_trans h1 (Nat.le_add_left C₁ _))
    · have hle4 : 3 * C.size + 1 ≤ 4 * C.size := by
        rw [show 4 * C.size = 3 * C.size + C.size from by rw [Nat.succ_mul]]
        exact Nat.add_le_add_left (Nat.pos_of_ne_zero h0) _
      have hpow : (3 * C.size + 1) ^ k₀ ≤ 4 ^ k₀ * C.size ^ k₀ := by
        rw [← nat_mul_pow]; exact nat_pow_mono_base k₀ hle4
      have hmul : c₀ * (3 * C.size + 1) ^ k₀ + c₀ ≤ (c₀ * 4 ^ k₀) * C.size ^ k₀ + c₀ := by
        have hm := Nat.mul_le_mul_left c₀ hpow; rw [← Nat.mul_assoc] at hm; exact Nat.add_le_add_right hm c₀
      exact Nat.le_trans hA (Nat.le_trans hmul
        (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right _ c₀)) (Nat.le_add_left c₀ _)))
  sat3_lower := by
    intro c k; rcases S.sat3_exponential_gap c k with ⟨n, m, hn, hm, hLow⟩
    refine ⟨n, m, hn, hm, fun C hC => hLow (boolToArith C) (fun φ => ?_)⟩
    exact ⟨sat3_iff_arithQuadSystem (boolToArith C) (boolToArith_decides C hC) φ, (boolToArith_decides C hC φ).2⟩

theorem monodromy_implies_SAT3_NotIn_P_poly (S : MonodromyRankSeparation) : SAT3_NotIn_P_poly := by
  intro ⟨c, k, hPoly⟩
  let O := monodromyToGrammarObstruction S
  rcases O.circuit_upper with ⟨c₀, k₀, hUp⟩
  rcases O.sat3_lower (c₀ * (2 * c) ^ k₀ + c₀) (k * k₀) with ⟨n, m, hn, hm, hLow⟩
  rcases hPoly n m hn hm with ⟨C, hSize, hDec⟩
  have hnm1 : 1 ≤ n + m := Nat.le_trans hn (Nat.le_add_right n m)
  have hSize2 : C.size ≤ (2 * c) * (n + m) ^ k := by
    have hc : c ≤ c * (n + m) ^ k := by simpa [Nat.mul_one] using Nat.mul_le_mul_left c (nat_one_le_pow (n + m) k hnm1)
    rw [Nat.two_mul, Nat.add_mul] at *; exact Nat.le_trans hSize (Nat.add_le_add_left hc _)
  have hPowK0 : C.size ^ k₀ ≤ (2 * c) ^ k₀ * (n + m) ^ (k * k₀) := by
    have t := nat_pow_mono_base k₀ hSize2; rw [nat_mul_pow, nat_pow_mul] at t; exact t
  have hUpper : O.inv C ≤ (c₀ * (2 * c) ^ k₀ + c₀) * (n + m) ^ (k * k₀) + (c₀ * (2 * c) ^ k₀ + c₀) := by
    have h1 := hUp (m * (3 * (n + 1))) C
    have hm0 := Nat.mul_le_mul_left c₀ hPowK0; rw [← Nat.mul_assoc] at hm0
    exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add_right hm0 c₀)
      (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right _ c₀)) (Nat.le_add_left c₀ _)))
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hLow C hDec) hUpper)

theorem monodromy_implies_not_SAT3_In_P (S : MonodromyRankSeparation) : ¬ SAT3_In_P :=
  SAT3_NotIn_P_poly_implies_not_SAT3_In_P (monodromy_implies_SAT3_NotIn_P_poly S)

/-! ## Part 9: Constructive Boundary Refutations on `MonodromyRankSeparation` -/

private def buildLitTerm (n m : Nat) (cIdx : Fin m) (lIdx : Fin 3) (w : Fin n → Bool) (s : CSt (m * (3 * (n + 1)))) :
    { p : CSt (m * (3 * (n + 1))) × RawRef (m * (3 * (n + 1))) // Extends s p.1 ∧ p.2.lt p.1.rg.length ∧
      (∀ φ : Fin m → Clause3 n, let c := φ cIdx
        let l := if lIdx.val = 0 then c.l₁ else if lIdx.val = 1 then c.l₂ else c.l₃
        evalRawRef (encodeCNF3 n m φ) (evalRev (encodeCNF3 n m φ) p.1.rg) p.2 = evalLit w l) } :=
  let N := m * (3 * (n + 1))
  let terms := buildFinInv s n 2
    (fun i s_cur r => ∀ φ : Fin m → Clause3 n, let c := φ cIdx
      let l := if lIdx.val = 0 then c.l₁ else if lIdx.val = 1 then c.l₂ else c.l₃
      evalRawRef (encodeCNF3 n m φ) (evalRev (encodeCNF3 n m φ) s_cur.rg) r = (decide (i.val = l.var.val) && evalLit w l))
    (fun _ _ _ r hr hext hp φ => (hext.evalRawRef r hr _).trans (hp φ))
    (fun i s_cur _ =>
      let vRef : RawRef N := .inl (varBit cIdx lIdx i); let pRef : RawRef N := .inl (polBit cIdx lIdx)
      if hwi : w i then
        let res := pushRaw s_cur (.and vRef pRef) ⟨trivial, trivial⟩
        ⟨res.1, res.2.1, res.2.2.1, by rw [res.2.2.2.1]; exact Nat.le_add_right _ 2, fun φ => by
          rw [res.2.2.2.2 (encodeCNF3 n m φ)]; simp only [evalRawGate, evalRawRef]
          have hv' : encodeCNF3 n m φ (varBit cIdx lIdx i) = decide (i.val = (if lIdx.val = 0 then (φ cIdx).l₁ else if lIdx.val = 1 then (φ cIdx).l₂ else (φ cIdx).l₃).var.val) := by
            simpa [varBit, i.isLt] using encodeCNF3_bit φ cIdx lIdx i.val (Nat.lt_succ_of_lt i.isLt)
          have hp' : encodeCNF3 n m φ (polBit cIdx lIdx) = (if lIdx.val = 0 then (φ cIdx).l₁ else if lIdx.val = 1 then (φ cIdx).l₂ else (φ cIdx).l₃).pos := by
            simpa [polBit, Nat.lt_irrefl] using encodeCNF3_bit φ cIdx lIdx n (Nat.lt_succ_self n)
          rw [hv', hp']
          by_cases hi : i.val = (if lIdx.val = 0 then (φ cIdx).l₁ else if lIdx.val = 1 then (φ cIdx).l₂ else (φ cIdx).l₃).var.val
          · have hvar : (if lIdx.val = 0 then (φ cIdx).l₁ else if lIdx.val = 1 then (φ cIdx).l₂ else (φ cIdx).l₃).var = i := Fin.ext hi.symm
            rw [decide_eq_true hi, Bool.true_and]; unfold evalLit; rw [hvar]
            cases (if lIdx.val = 0 then (φ cIdx).l₁ else if lIdx.val = 1 then (φ cIdx).l₂ else (φ cIdx).l₃).pos <;> simp [hwi]
          · have hdf : decide (i.val = (if lIdx.val = 0 then (φ cIdx).l₁ else if lIdx.val = 1 then (φ cIdx).l₂ else (φ cIdx).l₃).var.val) = false := by
              cases hd : decide (i.val = (if lIdx.val = 0 then (φ cIdx).l₁ else if lIdx.val = 1 then (φ cIdx).l₂ else (φ cIdx).l₃).var.val)
              · rfl
              · exact absurd (of_decide_eq_true hd) hi
            rw [hdf, Bool.false_and, Bool.false_and]⟩
      else
        let g1 := pushRaw s_cur (.not pRef) trivial; let g2 := pushRaw g1.1.1 (.and vRef g1.1.2) ⟨trivial, g1.2.2.1⟩
        ⟨g2.1, Extends.trans g1.2.1 g2.2.1, g2.2.2.1, by rw [g2.2.2.2.1, g1.2.2.2.1]; exact Nat.le_refl _, fun φ => by
          rw [g2.2.2.2.2 (encodeCNF3 n m φ)]; simp only [evalRawGate, evalRawRef]; rw [g1.2.2.2.2 (encodeCNF3 n m φ)]; simp only [evalRawGate, evalRawRef]
          have hv' : encodeCNF3 n m φ (varBit cIdx lIdx i) = decide (i.val = (if lIdx.val = 0 then (φ cIdx).l₁ else if lIdx.val = 1 then (φ cIdx).l₂ else (φ cIdx).l₃).var.val) := by
            simpa [varBit, i.isLt] using encodeCNF3_bit φ cIdx lIdx i.val (Nat.lt_succ_of_lt i.isLt)
          have hp' : encodeCNF3 n m φ (polBit cIdx lIdx) = (if lIdx.val = 0 then (φ cIdx).l₁ else if lIdx.val = 1 then (φ cIdx).l₂ else (φ cIdx).l₃).pos := by
            simpa [polBit, Nat.lt_irrefl] using encodeCNF3_bit φ cIdx lIdx n (Nat.lt_succ_self n)
          rw [hv', hp']
          by_cases hi : i.val = (if lIdx.val = 0 then (φ cIdx).l₁ else if lIdx.val = 1 then (φ cIdx).l₂ else (φ cIdx).l₃).var.val
          · have hvar : (if lIdx.val = 0 then (φ cIdx).l₁ else if lIdx.val = 1 then (φ cIdx).l₂ else (φ cIdx).l₃).var = i := Fin.ext hi.symm
            have hwf : w i = false := by cases hwv : w i; rfl; exact absurd hwv hwi
            rw [decide_eq_true hi, Bool.true_and]; unfold evalLit; rw [hvar]
            cases (if lIdx.val = 0 then (φ cIdx).l₁ else if lIdx.val = 1 then (φ cIdx).l₂ else (φ cIdx).l₃).pos <;> simp [hwf]
          · have hdf : decide (i.val = (if lIdx.val = 0 then (φ cIdx).l₁ else if lIdx.val = 1 then (φ cIdx).l₂ else (φ cIdx).l₃).var.val) = false := by
              cases hd : decide (i.val = (if lIdx.val = 0 then (φ cIdx).l₁ else if lIdx.val = 1 then (φ cIdx).l₂ else (φ cIdx).l₃).var.val)
              · rfl
              · exact absurd (of_decide_eq_true hd) hi
            rw [hdf, Bool.false_and, Bool.false_and]⟩)
  let orRes := buildOrList terms.1.1 (finToList n terms.1.2) (fun r hr => by
    rcases finToList_mem n terms.1.2 r hr with ⟨i, rfl⟩; exact terms.2.2.1 i)
  ⟨orRes.1, Extends.trans terms.2.1 orRes.2.1, orRes.2.2.1, fun φ => by
    rw [orRes.2.2.2.2 (encodeCNF3 n m φ)]; apply bool_eq_of_true_iff
    let c := φ cIdx; let l := if lIdx.val = 0 then c.l₁ else if lIdx.val = 1 then c.l₂ else c.l₃
    constructor
    · intro h; rcases (finToList_any n terms.1.2 _).mp h with ⟨i, hi⟩; rw [terms.2.2.2.2 i φ] at hi
      cases hd : decide (i.val = l.var.val)
      · rw [hd, Bool.false_and] at hi; cases hi
      · rw [hd, Bool.true_and] at hi; exact hi
    · intro hl; apply (finToList_any n terms.1.2 _).mpr; refine ⟨l.var, ?_⟩
      rw [terms.2.2.2.2 l.var φ, decide_eq_true rfl, Bool.true_and]; exact hl⟩

private def buildClauseEval (n m : Nat) (cIdx : Fin m) (w : Fin n → Bool) (s : CSt (m * (3 * (n + 1)))) :
    { p : CSt (m * (3 * (n + 1))) × RawRef (m * (3 * (n + 1))) // Extends s p.1 ∧ p.2.lt p.1.rg.length ∧
      (∀ φ : Fin m → Clause3 n, evalRawRef (encodeCNF3 n m φ) (evalRev (encodeCNF3 n m φ) p.1.rg) p.2 = evalClause3 w (φ cIdx)) } :=
  let r1 := buildLitTerm n m cIdx ⟨0, by decide⟩ w s
  let r2 := buildLitTerm n m cIdx ⟨1, by decide⟩ w r1.1.1
  let r3 := buildLitTerm n m cIdx ⟨2, by decide⟩ w r2.1.1
  let o1 := pushRaw r3.1.1 (.or r1.1.2 r2.1.2)
    ⟨RawRef.lt_mono _ r1.2.2.1 (Extends.trans r2.2.1 r3.2.1).1, RawRef.lt_mono _ r2.2.2.1 r3.2.1.1⟩
  let o2 := pushRaw o1.1.1 (.or o1.1.2 r3.1.2) ⟨o1.2.2.1, RawRef.lt_mono _ r3.2.2.1 o1.2.1.1⟩
  ⟨o2.1, Extends.trans r1.2.1 (Extends.trans r2.2.1 (Extends.trans r3.2.1 (Extends.trans o1.2.1 o2.2.1))), o2.2.2.1, fun φ => by
    rw [o2.2.2.2 (encodeCNF3 n m φ)]; simp only [evalRawGate]
    rw [o1.2.1.evalRawRef r3.1.2 r3.2.2.1 (encodeCNF3 n m φ), o1.2.2.2 (encodeCNF3 n m φ)]; simp only [evalRawGate]
    rw [(Extends.trans r2.2.1 r3.2.1).evalRawRef r1.1.2 r1.2.2.1 (encodeCNF3 n m φ),
        r3.2.1.evalRawRef r2.1.2 r2.2.2.1 (encodeCNF3 n m φ), r1.2.2.2 φ, r2.2.2.2 φ, r3.2.2.2 φ]; rfl⟩

private def buildCNFRec (n m : Nat) : (k : Nat) → (hk : k ≤ m) → (w : Fin n → Bool) →
    (s : CSt (m * (3 * (n + 1)))) →
    { p : CSt (m * (3 * (n + 1))) × RawRef (m * (3 * (n + 1))) // Extends s p.1 ∧ p.2.lt p.1.rg.length ∧
      (∀ φ : Fin m → Clause3 n,
        evalRawRef (encodeCNF3 n m φ) (evalRev (encodeCNF3 n m φ) p.1.rg) p.2 =
          allFin k (fun i => evalClause3 w (φ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩))) }
  | 0, _, _, s => let res := pushRaw s (.const true) trivial
    ⟨res.1, res.2.1, res.2.2.1, fun φ => by rw [res.2.2.2 (encodeCNF3 n m φ)]; rfl⟩
  | k + 1, hk, w, s =>
    let ih := buildCNFRec n m k (Nat.le_of_succ_le hk) w s
    let cl := buildClauseEval n m ⟨k, hk⟩ w ih.1.1
    let res := pushRaw cl.1.1 (.and ih.1.2 cl.1.2) ⟨RawRef.lt_mono _ ih.2.2.1 cl.2.1.1, cl.2.2.1⟩
    ⟨res.1, Extends.trans ih.2.1 (Extends.trans cl.2.1 res.2.1), res.2.2.1, fun φ => by
      rw [res.2.2.2 (encodeCNF3 n m φ)]; simp only [evalRawGate, allFin]
      rw [cl.2.1.evalRawRef ih.1.2 ih.2.2.1 (encodeCNF3 n m φ), ih.2.2.2 φ, cl.2.2.2 φ]⟩

private def buildAssignLoop (n m : Nat) : (a : Nat) → (s : CSt (m * (3 * (n + 1)))) →
    { p : CSt (m * (3 * (n + 1))) × RawRef (m * (3 * (n + 1))) // Extends s p.1 ∧ p.2.lt p.1.rg.length ∧
      (∀ φ : Fin m → Clause3 n,
        evalRawRef (encodeCNF3 n m φ) (evalRev (encodeCNF3 n m φ) p.1.rg) p.2 = true ↔
        ∃ b : Nat, b < a ∧ evalCNF3 φ (decodeAssignNat n b) = true) }
  | 0, s => let res := pushRaw s (.const false) trivial
    ⟨res.1, res.2.1, res.2.2.1, fun φ => by
      rw [res.2.2.2 (encodeCNF3 n m φ)]; exact ⟨fun h => by cases h, fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)⟩⟩
  | a + 1, s =>
    let ih := buildAssignLoop n m a s
    let cur := buildCNFRec n m m (Nat.le_refl m) (decodeAssignNat n a) ih.1.1
    let res := pushRaw cur.1.1 (.or ih.1.2 cur.1.2) ⟨RawRef.lt_mono _ ih.2.2.1 cur.2.1.1, cur.2.2.1⟩
    ⟨res.1, Extends.trans ih.2.1 (Extends.trans cur.2.1 res.2.1), res.2.2.1, fun φ => by
      rw [res.2.2.2 (encodeCNF3 n m φ)]; simp only [evalRawGate]
      rw [cur.2.1.evalRawRef ih.1.2 ih.2.2.1 (encodeCNF3 n m φ), cur.2.2.2 φ]
      have hcnf : allFin m (fun i : Fin m => evalClause3 (decodeAssignNat n a) (φ i)) = evalCNF3 φ (decodeAssignNat n a) := rfl
      rw [hcnf]; constructor
      · intro h; cases hih : evalRawRef (encodeCNF3 n m φ) (evalRev (encodeCNF3 n m φ) ih.1.1.rg) ih.1.2
        · rw [hih, Bool.false_or] at h; exact ⟨a, Nat.lt_succ_self a, h⟩
        · rcases (ih.2.2.2 φ).mp hih with ⟨b, hba, hb⟩; exact ⟨b, Nat.lt_succ_of_lt hba, hb⟩
      · rintro ⟨b, hba, hb⟩
        by_cases heq : b = a
        · rw [← heq, hb, Bool.or_true]
        · rw [(ih.2.2.2 φ).mpr ⟨b, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hba) heq, hb⟩, Bool.true_or]⟩

def bruteSAT3 (n m : Nat) : BoolCircuit (m * (3 * (n + 1))) :=
  let res := buildAssignLoop n m (2 ^ n) ⟨[], .nil⟩
  ⟨res.1.1.rg.length, compileRev res.1.1.rg res.1.1.wf, compileRef res.1.2 res.2.2.1⟩

theorem bruteSAT3_decides (n m : Nat) : DecidesSAT3 n m (bruteSAT3 n m) := by
  intro φ; unfold bruteSAT3 evalBoolCircuit
  let res := buildAssignLoop n m (2 ^ n) ⟨[], .nil⟩
  rw [evalRef_compileRef res.1.1.rg res.1.1.wf (encodeCNF3 n m φ) res.1.2 res.2.2.1]
  have hr := res.2.2.2 φ
  constructor
  · intro h; rcases hr.mp h with ⟨b, _, hb⟩; exact ⟨decodeAssignNat n b, hb⟩
  · rintro ⟨w, hw⟩; apply hr.mpr; refine ⟨encodeAssignNat n w, encodeAssignNat_lt n w, ?_⟩
    unfold evalCNF3; apply allFin_eq_true_of; intro i
    have hde := decode_encodeAssignNat n w
    have hcl : evalClause3 (decodeAssignNat n (encodeAssignNat n w)) (φ i) = evalClause3 w (φ i) := by
      simp only [evalClause3, evalLit]; rw [hde (φ i).l₁.var, hde (φ i).l₂.var, hde (φ i).l₃.var]
    rw [hcl]; exact (allFin_true_iff _).mp hw i

theorem no_input_bounded_monodromy_separation (S : MonodromyRankSeparation)
    (hInputBound : ∀ (N M : Nat) (A : ArithDAG N M) (out : GateRef N M), S.rankInv M A out ≤ N) : False := by
  rcases S.sat3_exponential_gap 4 3 with ⟨n, m, hn, hm, hGap⟩
  let A := boolToArith (bruteSAT3 n m)
  have hDec : DecidesSAT3Arith n m A := boolToArith_decides (bruteSAT3 n m) (bruteSAT3_decides n m)
  have hLow := hGap A (fun φ => ⟨sat3_iff_arithQuadSystem A hDec φ, (hDec φ).2⟩)
  have hUp : S.rankInv A.size A.gates A.out ≤ m * (3 * (n + 1)) := hInputBound _ A.size A.gates A.out
  have hN_le : m * (3 * (n + 1)) ≤ 3 * (n + m) ^ 2 := by
    have hmul := Nat.mul_le_mul (Nat.le_add_left m n)
      (Nat.mul_le_mul_left 3 (Nat.add_le_add_left (Nat.le_trans (by decide : 1 ≤ 2) hm) n))
    rw [Nat.mul_left_comm, Nat.pow_two]; exact hmul
  have hsq_le : (n + m) ^ 2 ≤ (n + m) ^ 3 :=
    nat_pow_le_pow_exp (n + m) 2 3 (Nat.le_trans hn (Nat.le_add_right n m)) (by decide)
  have h4 : 3 * (n + m) ^ 2 ≤ 4 * (n + m) ^ 3 + 4 :=
    Nat.le_trans (Nat.mul_le_mul_left 3 hsq_le)
      (Nat.le_trans (Nat.mul_le_mul_right ((n + m) ^ 3) (by decide : 3 ≤ 4)) (Nat.le_add_right _ 4))
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hLow (Nat.le_trans hUp (Nat.le_trans hN_le h4)))

def pairBits {n : Nat} (x y : Fin n → Bool) : Fin (2 * n) → Bool :=
  belnapDualInput (fun i => ⟨false, x i, y i, false⟩)

private def buildEqRec (n : Nat) : (k : Nat) → (hk : k ≤ n) →
    { p : CSt (2 * n) × RawRef (2 * n) // p.2.lt p.1.rg.length ∧ p.1.rg.length ≤ 6 * k + 1 ∧
      (∀ x y : Fin n → Bool, evalRawRef (pairBits x y) (evalRev (pairBits x y) p.1.rg) p.2 = true ↔
        ∀ i : Fin k, x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ = y ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) }
  | 0, _ =>
    let res := pushRaw ⟨[], .nil⟩ (.const true) trivial
    ⟨res.1, res.2.2.1, by rw [res.2.2.2.1]; exact Nat.le_refl _,
     fun x y => by rw [res.2.2.2.2 (pairBits x y)]; exact ⟨fun _ i => i.elim0, fun _ => rfl⟩⟩
  | k + 1, hk =>
    let ih := buildEqRec n k (Nat.le_of_succ_le hk); let s0 := ih.1.1; let acc := ih.1.2
    let rx : RawRef (2 * n) := .inl ⟨2 * k, two_mul_lt_two_mul hk⟩
    let ry : RawRef (2 * n) := .inl ⟨2 * k + 1, two_mul_succ_lt_two_mul hk⟩
    let g1 := pushRaw s0 (.and rx ry) ⟨trivial, trivial⟩
    let g2 := pushRaw g1.1.1 (.not rx) trivial; let g3 := pushRaw g2.1.1 (.not ry) trivial
    let g4 := pushRaw g3.1.1 (.and g2.1.2 g3.1.2) ⟨RawRef.lt_mono _ g2.2.2.1 g3.2.1.1, g3.2.2.1⟩
    let g5 := pushRaw g4.1.1 (.or g1.1.2 g4.1.2)
      ⟨RawRef.lt_mono _ g1.2.2.1 (Extends.trans g2.2.1 (Extends.trans g3.2.1 g4.2.1)).1, g4.2.2.1⟩
    let ext05 := Extends.trans g1.2.1 (Extends.trans g2.2.1 (Extends.trans g3.2.1 (Extends.trans g4.2.1 g5.2.1)))
    let g6 := pushRaw g5.1.1 (.and acc g5.1.2) ⟨RawRef.lt_mono _ ih.2.1 ext05.1, g5.2.2.1⟩
    refine ⟨g6.1, g6.2.2.1, ?_, fun x y => ?_⟩
    · rw [g6.2.2.2.1, g5.2.2.2.1, g4.2.2.2.1, g3.2.2.2.1, g2.2.2.2.1, g1.2.2.2.1]
      rw [show 6 * (k + 1) + 1 = (6 * k + 1) + 6 from by rw [Nat.mul_add, Nat.mul_one, Nat.add_right_comm]]
      exact Nat.add_le_add_right ih.2.2.1 6
    · rw [g6.2.2.2.2 (pairBits x y)]; simp only [evalRawGate]
      rw [ext05.evalRawRef acc ih.2.1 (pairBits x y), g5.2.2.2.2 (pairBits x y)]; simp only [evalRawGate]
      rw [(Extends.trans g2.2.1 (Extends.trans g3.2.1 g4.2.1)).evalRawRef g1.1.2 g1.2.2.1 (pairBits x y),
          g1.2.2.2 (pairBits x y), g4.2.2.2 (pairBits x y)]; simp only [evalRawGate]
      rw [g3.2.1.evalRawRef g2.1.2 g2.2.2.1 (pairBits x y), g2.2.2.2 (pairBits x y), g3.2.2.2 (pairBits x y)]
      simp only [evalRawGate, evalRawRef]
      have hpe := belnapDualInput_even (fun j => ⟨false, x j, y j, false⟩) ⟨k, hk⟩
      have hpo := belnapDualInput_odd (fun j => ⟨false, x j, y j, false⟩) ⟨k, hk⟩
      change pairBits x y ⟨2 * k, two_mul_lt_two_mul hk⟩ = x ⟨k, hk⟩ at hpe
      change pairBits x y ⟨2 * k + 1, two_mul_succ_lt_two_mul hk⟩ = y ⟨k, hk⟩ at hpo
      rw [hpe, hpo]
      constructor
      · intro h i
        cases ha : evalRawRef (pairBits x y) (evalRev (pairBits x y) s0.rg) acc
        · rw [ha, Bool.false_and] at h; cases h
        · rw [ha, Bool.true_and] at h
          by_cases hi : i.val = k
          · have heq : (⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext hi
            rw [heq]; cases hxk : x ⟨k, hk⟩ <;> cases hyk : y ⟨k, hk⟩
            · rfl
            · rw [hxk, hyk] at h; cases h
            · rw [hxk, hyk] at h; cases h
            · rfl
          · exact (ih.2.2.2 x y).mp ha ⟨i.val, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hi⟩
      · intro hall
        rw [(ih.2.2.2 x y).mpr (fun i => hall ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), Bool.true_and]
        have hkeq := hall ⟨k, Nat.lt_succ_self k⟩
        cases hxk : x ⟨k, hk⟩ <;> rw [hxk] at hkeq <;> rw [← hkeq] <;> rfl

def eqCircuit (n : Nat) : BoolCircuit (2 * n) :=
  let res := buildEqRec n n (Nat.le_refl n)
  ⟨res.1.1.rg.length, compileRev res.1.1.rg res.1.1.wf, compileRef res.1.2 res.2.1⟩

theorem eqCircuit_size_le (n : Nat) : (eqCircuit n).size ≤ 6 * n + 1 :=
  (buildEqRec n n (Nat.le_refl n)).2.2.1

theorem eqCircuit_sound (n : Nat) (x y : Fin n → Bool) :
    evalBoolCircuit (eqCircuit n) (pairBits x y) = true ↔ ∀ i : Fin n, x i = y i := by
  unfold eqCircuit evalBoolCircuit
  let res := buildEqRec n n (Nat.le_refl n)
  rw [evalRef_compileRef res.1.1.rg res.1.1.wf (pairBits x y) res.1.2 res.2.1]
  exact res.2.2.2 x y

private theorem nat_le_pow2 (m : Nat) : m ≤ 2 ^ m := by
  induction m with
  | zero => exact Nat.zero_le 1
  | succ m ih => rw [Nat.pow_succ, Nat.mul_two]; exact Nat.add_le_add ih (nat_one_le_pow 2 m (by decide))

private theorem two_mul_add_one_le_pow2 (t : Nat) (ht : 3 ≤ t) : 2 * t + 1 ≤ 2 ^ t := by
  induction ht with
  | refl => decide
  | @step t _ ih =>
    rw [Nat.pow_succ, Nat.mul_two, show 2 * (t + 1) + 1 = (2 * t + 1) + 2 from by rw [Nat.mul_add, Nat.mul_one]; rfl]
    exact Nat.add_le_add ih (Nat.le_trans (Nat.le_add_left 2 (2 * t)) ih)

private theorem pow2_beats_poly : ∀ K C t₀ : Nat, ∃ n : Nat, t₀ ≤ n ∧ C * (n + 1) ^ K < 2 ^ n
  | 0, C, t₀ => by
    refine ⟨t₀ + C + 1, Nat.le_trans (Nat.le_add_right t₀ C) (Nat.le_succ _), ?_⟩
    rw [Nat.pow_zero, Nat.mul_one]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_left C t₀) (Nat.lt_succ_self _)) (nat_le_pow2 _)
  | K + 1, C, t₀ => by
    rcases pow2_beats_poly K (C * 2 ^ K) (t₀ + 3) with ⟨t, ht_ge, ht_lt⟩
    have ht0 : t₀ ≤ 2 * t := Nat.le_trans (Nat.le_trans (Nat.le_add_right t₀ 3) ht_ge)
      (by rw [Nat.two_mul]; exact Nat.le_add_right t t)
    refine ⟨2 * t, ht0, ?_⟩
    have hpowK : (2 * t + 1) ^ K ≤ 2 ^ K * (t + 1) ^ K := by
      rw [← nat_mul_pow]; exact nat_pow_mono_base K (by rw [Nat.mul_add, Nat.mul_one]; exact Nat.le_succ _)
    have hleft : C * (2 * t + 1) ^ K < 2 ^ t := by
      have hm := Nat.mul_le_mul_left C hpowK; rw [← Nat.mul_assoc] at hm; exact Nat.lt_of_le_of_lt hm ht_lt
    have hmul := Nat.mul_lt_mul_of_pos_right hleft (Nat.succ_pos (2 * t))
    have hmul2 := Nat.mul_le_mul_left (2 ^ t) (two_mul_add_one_le_pow2 t (Nat.le_trans (Nat.le_add_left 3 t₀) ht_ge))
    have hp : 2 ^ t * 2 ^ t = 2 ^ (2 * t) := by rw [← Nat.pow_add, ← Nat.two_mul]
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.lt_of_lt_of_le hmul (hp ▸ hmul2)

theorem no_identity_matrix_rank_separation (S : MonodromyRankSeparation)
    (hEqExp : ∀ n : Nat, let A := boolToArith (eqCircuit n); 2 ^ n ≤ S.rankInv A.size A.gates A.out) : False := by
  rcases S.poly_bound with ⟨c₀, k₀, hPoly⟩
  have hBound : ∀ n : Nat, 2 ^ n ≤ (c₀ * 18 ^ k₀ + c₀) * (n + 1) ^ k₀ := fun n => by
    let A := boolToArith (eqCircuit n)
    have h1 := hEqExp n; have h2 := hPoly (2 * n) A.size A.gates A.out
    have hsz : A.size ≤ 18 * n + 4 := by
      change 3 * (eqCircuit n).size + 1 ≤ 18 * n + 4
      have hle := Nat.add_le_add_right (Nat.mul_le_mul_left 3 (eqCircuit_size_le n)) 1
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at hle; exact hle
    have h18 : 18 * n + 4 ≤ 18 * (n + 1) := by rw [Nat.mul_add, Nat.mul_one]; exact Nat.add_le_add_left (by decide : 4 ≤ 18) _
    have hpow : A.size ^ k₀ ≤ 18 ^ k₀ * (n + 1) ^ k₀ := by rw [← nat_mul_pow]; exact nat_pow_mono_base k₀ (Nat.le_trans hsz h18)
    have hm := Nat.mul_le_mul_left c₀ hpow; rw [← Nat.mul_assoc] at hm
    have h4 : (c₀ * 18 ^ k₀) * (n + 1) ^ k₀ + c₀ ≤ (c₀ * 18 ^ k₀ + c₀) * (n + 1) ^ k₀ := by
      rw [Nat.add_mul]; exact Nat.add_le_add_left (by simpa [Nat.mul_one] using Nat.mul_le_mul_left c₀ (nat_one_le_pow (n + 1) k₀ (Nat.succ_pos n))) _
    exact Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans (Nat.add_le_add_right hm c₀) h4))
  rcases pow2_beats_poly k₀ (c₀ * 18 ^ k₀ + c₀) 0 with ⟨n, _, hlt⟩
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (hBound n) hlt)

end Imscribing.Complexity.PvsNP

/-! ## Part 10: Axiom Audit & Finite Executable Checks -/

section Audit

open PrimaLogicaAppendOnlyTemplate
open Imscribing.Complexity.PvsNP

#print axioms mu_delta
#print axioms inc_noncommutative
#print axioms inc_total_fixed
#print axioms wind_information_monotone
#print axioms wind_four_to_total
#print axioms clone_TF_determined
#print axioms wind_not_in_clone
#print axioms frame_reassembles
#print axioms processLe_refl
#print axioms processLe_trans
#print axioms advance_preserves_information
#print axioms advance_ne_self
#print axioms run_four_starts_new_winding
#print axioms run_history_length
#print axioms run_four_carrier_total
#print axioms example_reaches_total
#print axioms example_completes_winding
#print axioms example_records_four_frames

#print axioms grammar_self_reentry
#print axioms addr_grammar
#print axioms addr_P
#print axioms addr_NP
#print axioms evalBoolCircuit16_classical
#print axioms evalBoolCircuit16_monotone_i
#print axioms sat3_decider_superposition_trap
#print axioms sat3_void_walks_to_total
#print axioms satTrace_pos_iff_IsSatisfiable3
#print axioms clause3_eight_states_weight
#print axioms sic_49_scalar_dual
#print axioms sic_49_dual_frame_identity
#print axioms sic_49_tensor_dual_frame
#print axioms evalCircuitTensorTrace_eq
#print axioms tmToCircuit_sound
#print axioms tmToCircuit_size_le
#print axioms SAT3_NotIn_P_poly_implies_not_SAT3_In_P
#print axioms dualRailCompile_eq_eval16_hasT
#print axioms dualRailCompile_classical
#print axioms boolToArith_sound
#print axioms mobiusB_eval
#print axioms multilinear_uniqueB
#print axioms hasDegreeLeB_mul
#print axioms satCountPolyB_degree_le
#print axioms mobiusB_orInt_top_nonzero
#print axioms sat3_multilinear_degree_gt_n
#print axioms gateResidual_jacobian_lower_unitriangular
#print axioms sat3_iff_arithQuadSystem
#print axioms monodromy_implies_SAT3_NotIn_P_poly
#print axioms monodromy_implies_not_SAT3_In_P
#print axioms bruteSAT3_decides
#print axioms no_input_bounded_monodromy_separation
#print axioms eqCircuit_size_le
#print axioms eqCircuit_sound
#print axioms no_identity_matrix_rank_separation

#eval show IO Unit from do
  for mask in [:16] do
    let x := match mask with
      | 0 => void
      | 1 => state true false false false
      | 2 => state false true false false
      | 3 => state true true false false
      | 4 => state false false true false
      | 5 => state true false true false
      | 6 => state false true true false
      | 7 => state true true true false
      | 8 => state false false false true
      | 9 => state true false false true
      | 10 => state false true false true
      | 11 => state true true false true
      | 12 => state false false true true
      | 13 => state true false true true
      | 14 => state false true true true
      | _ => total
    unless wind (wind (wind (wind x))) == total do
      throw <| IO.userError "information walk failed"
  unless crystalAddress theGrammar == 6541743 do
    throw <| IO.userError "grammar crystal address mismatch"
  unless crystalAddress imscP == 5546034 && crystalAddress imscNP == 1004264 do
    throw <| IO.userError "P/NP crystal address mismatch"
  IO.println "stock kernel: all 16 states reach total and crystal/complexity checks pass"

end Audit
