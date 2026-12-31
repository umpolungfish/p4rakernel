import Init

/-!
# Prima Logica with append-only unfolding

This is a standalone, kernel-independent template. It imports only `Init` and
contains the finite carrier, its three order readings, re-entry and split/fuse
maps, the information walk with its phase split across the isomorphic
constructivity/falsity readings, a constructive operator-family example, and the
append-only winding process with its history proofs.

The names are local to this file. A development that imports the project
modules should use `Imscribing.FiveLatticeConstructs.PrimaLogica` and
`Imscribing.FiveLatticeConstructs.AppendOnlyUnfolding` instead of copying this
template.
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
def total : Sixteen3 := state true true true true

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

/-! ### Phase split of the walk across the isomorphic constructivity readings

`wind` fills the four coordinates in the fixed priority `N, T, F, B`. The
constructivity order `leConstructivity` (B up, F up, T down, N down) is honored
exactly by the `{F, B}`-filling steps; its inverse orientation
`leConstructivityInverse` (T up, N up, F down, B down), the Shramko-Wansing
falsity order read so that going up makes a state less false, exactly by the
`{N, T}`-filling steps. The truth-side isomorphic pair `leTruth` /
`leTruthInverse` splits the same steps into the complementary pairs
`{T, B}` / `{N, F}`. Isomorphism preserves the order shape, not the route: the
coordinate swap conjugates `wind` to a different information walk, diverging
from the first step at the void, while every conjugate step still raises
information. -/

def swapNF_TB (x : Sixteen3) : Sixteen3 :=
  ⟨x.hasF, x.hasB, x.hasN, x.hasT⟩

def leConstructivityInverse (x y : Sixteen3) : Bool :=
  (!x.hasT || y.hasT) && (!x.hasN || y.hasN) &&
    (!y.hasF || x.hasF) && (!y.hasB || x.hasB)

def leTruthInverse (x y : Sixteen3) : Bool :=
  (!x.hasN || y.hasN) && (!x.hasF || y.hasF) &&
    (!y.hasT || x.hasT) && (!y.hasB || x.hasB)

theorem wind_threads_isomorphic_orders_differently :
    (∀ x y, leConstructivityInverse x y =
        leConstructivity (swapNF_TB x) (swapNF_TB y)) ∧
    (∀ x, leConstructivity x (wind x) =
        (x == total || (x.hasN && x.hasT && (!x.hasF || !x.hasB)))) ∧
    (∀ x, leConstructivityInverse x (wind x) =
        (x == total || !x.hasN || !x.hasT)) ∧
    (∀ x, leTruth x (wind x) =
        (x == total || (x.hasN && !x.hasT) ||
          (x.hasN && x.hasT && x.hasF && !x.hasB))) ∧
    (∀ x, leTruthInverse x (wind x) =
        (x == total || !x.hasN || (x.hasN && x.hasT && !x.hasF))) ∧
    (swapNF_TB (wind (swapNF_TB void)) ≠ wind void) ∧
    (∀ x, leI x (swapNF_TB (wind (swapNF_TB x))) = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    rcases x with ⟨n, t, f, b⟩
    rcases y with ⟨n', t', f', b'⟩
    cases n <;> cases t <;> cases f <;> cases b <;>
      cases n' <;> cases t' <;> cases f' <;> cases b' <;> rfl
  · intro x; rcases x with ⟨n, t, f, b⟩
    cases n <;> cases t <;> cases f <;> cases b <;> decide
  · intro x; rcases x with ⟨n, t, f, b⟩
    cases n <;> cases t <;> cases f <;> cases b <;> decide
  · intro x; rcases x with ⟨n, t, f, b⟩
    cases n <;> cases t <;> cases f <;> cases b <;> decide
  · intro x; rcases x with ⟨n, t, f, b⟩
    cases n <;> cases t <;> cases f <;> cases b <;> decide
  · decide
  · intro x; rcases x with ⟨n, t, f, b⟩
    cases n <;> cases t <;> cases f <;> cases b <;> decide

/-! ### A restricted family of operators

`Clone` is an example family generated by identity, constant maps, and pointwise
information joins. It cannot distinguish inputs that agree on the T and F
coordinates. The information walk can, because it adds missing coordinates.
-/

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

/-! ## Example process and executable finite check -/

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

#print axioms leI_refl
#print axioms leI_trans
#print axioms mu_delta
#print axioms inc_noncommutative
#print axioms inc_total_fixed
#print axioms wind_information_monotone
#print axioms wind_four_to_total
#print axioms wind_stage_three
#print axioms wind_four_void
#print axioms missing_coordinates_le_four
#print axioms wind_four_from_any
#print axioms wind_threads_isomorphic_orders_differently
#print axioms clone_TF_determined
#print axioms wind_not_in_clone
#print axioms winding_count_monotone
#print axioms one_winding_cycle
#print axioms frame_reassembles
#print axioms prefix_append_one
#print axioms prefix_refl
#print axioms prefix_trans
#print axioms processLe_refl
#print axioms processLe_trans
#print axioms advance_preserves_information
#print axioms advance_history
#print axioms advance_winding
#print axioms advance_carrier_at_total
#print axioms list_length_append_one
#print axioms advance_ne_self
#print axioms run_winding_projection
#print axioms run_four_starts_new_winding
#print axioms run_four_total_records_winding
#print axioms run_step_strict
#print axioms run_step_information
#print axioms run_history_length
#print axioms run_four_carrier_total
#print axioms run_from_total_carrier
#print axioms run_from_total_history_length
#print axioms total_is_not_terminal
#print axioms example_reaches_total
#print axioms example_completes_winding
#print axioms example_records_four_frames
#print axioms example_process_steps_are_strict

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
  IO.println "stock kernel: all 16 states reach total"

end PrimaLogicaAppendOnlyTemplate
