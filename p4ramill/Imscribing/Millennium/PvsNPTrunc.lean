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
