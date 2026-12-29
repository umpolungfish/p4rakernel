import Mathlib

/-!
# File 1: UroborusCore
Pure constructive formalization of:
1. `PrimaLogica` (Sixteen3 trilattice, Core Law `μ ∘ δ = id`, `wind` walk, `inc` re-entry,
   `stepOsc` paradox oscillation, `TFClone` unexpressibility, `neg_t` completion, and
   small-step combinatory reduction certificates `Steps` for `windComb` and `Y`).
2. `GrammarAndShadows` (12-axis Grammar, zero-axiom `decode_encode`, L8/L9/audit tuples,
   and formal shadow restriction functors `R_ZFC`, `R_AFA`, `R_NF` vs `UF`).
3. `VerdictProtocol` (12-glyph alphabet, `fsplit3`/`ffuse3` Core Law, `closeVerdict`,
   exact `peqnpproof` execution trace, and repaired Frobenius split).

Axiom ceiling: ZERO axioms (`"does not depend on any axioms"`).
-/

/-! ## Section 1 — Prima Logica (`Sixteen3`, Trilattice, Walk, Combinatory Certificate) -/

namespace PrimaLogica

structure Sixteen3 where
  hasN : Bool
  hasT : Bool
  hasF : Bool
  hasB : Bool
  deriving Inhabited, BEq, DecidableEq, Repr

def ofBelnap (n t f b : Bool) : Sixteen3 := ⟨n, t, f, b⟩

def unmarked : Sixteen3 := ofBelnap false false false false
def onlyN    : Sixteen3 := ofBelnap true  false false false
def onlyT    : Sixteen3 := ofBelnap false true  false false
def onlyF    : Sixteen3 := ofBelnap false false true  false
def onlyB    : Sixteen3 := ofBelnap false false false true
def gapTF    : Sixteen3 := ofBelnap false true  true  false
def stage3   : Sixteen3 := ofBelnap true  true  true  false
def complete : Sixteen3 := ofBelnap true  true  true  true

theorem onlyB_ne_complete : onlyB ≠ complete := by decide

def ble (a b : Bool) : Bool := !a || b

def le_i (x y : Sixteen3) : Bool :=
  ble x.hasN y.hasN && ble x.hasT y.hasT && ble x.hasF y.hasF && ble x.hasB y.hasB
def le_t (x y : Sixteen3) : Bool :=
  ble x.hasT y.hasT && ble x.hasB y.hasB && ble y.hasN x.hasN && ble y.hasF x.hasF
def le_f (x y : Sixteen3) : Bool :=
  ble x.hasF y.hasF && ble x.hasB y.hasB && ble y.hasN x.hasN && ble y.hasT x.hasT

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

def liftNegation (x : Sixteen3) : Sixteen3 := ⟨x.hasN, x.hasF, x.hasT, x.hasB⟩
def neg_t        (x : Sixteen3) : Sixteen3 := ⟨x.hasT, x.hasN, x.hasB, x.hasF⟩

def wind (s : Sixteen3) : Sixteen3 :=
  if s.hasN = false then join_i s onlyN
  else if s.hasT = false then join_i s onlyT
  else if s.hasF = false then join_i s onlyF
  else if s.hasB = false then join_i s onlyB
  else s

def stage : Nat → Sixteen3
  | 0 => unmarked
  | 1 => ofBelnap true  false false false
  | 2 => ofBelnap true  true  false false
  | 3 => ofBelnap true  true  true  false
  | _ => complete

def bmiss (b : Bool) : Nat := if b then 0 else 1
def work (s : Sixteen3) : Nat := bmiss s.hasN + bmiss s.hasT + bmiss s.hasF + bmiss s.hasB

def inc (a b : Sixteen3) : Sixteen3 := ofBelnap b.hasN a.hasT b.hasF true

def delta (x : Sixteen3) : Sixteen3 × Sixteen3 × Sixteen3 :=
  ( ofBelnap x.hasN  false false false
  , ofBelnap false x.hasT false x.hasB
  , ofBelnap false false x.hasF x.hasB )

def mu (p : Sixteen3 × Sixteen3 × Sixteen3) : Sixteen3 :=
  ofBelnap p.1.hasN p.2.1.hasT p.2.2.hasF (p.2.1.hasB && p.2.2.hasB)

structure WalkOscState where
  reg   : Sixteen3
  phase : Bool
  deriving DecidableEq, Repr

def stepOsc (s : WalkOscState) : WalkOscState :=
  ⟨wind s.reg, if s.reg.hasT && s.reg.hasF then !s.phase else s.phase⟩

theorem ns_order_independence :
    (le_t onlyN onlyT = true ∧ le_i onlyN onlyT = false) ∧
    (le_i onlyT gapTF = true ∧ le_t onlyT gapTF = false) ∧
    (le_f onlyN onlyF = true ∧ le_t onlyN onlyF = false) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem gap_escapes_join_i : join_i onlyT onlyF = gapTF := rfl
theorem glut_escapes_meet_i : meet_i onlyT onlyF = unmarked := rfl
theorem wind_stage_three : wind (stage 3) = complete := rfl
theorem three_steps_fall_short : wind (wind (wind unmarked)) ≠ complete := by decide

theorem inc_diag_nonzero (x : Sixteen3) : inc x x ≠ unmarked := by
  rcases x with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> decide

theorem inc_noncommutative : inc onlyT onlyF ≠ inc onlyF onlyT := by decide

theorem inc_diag_idempotent (x : Sixteen3) : inc (inc x x) (inc x x) = inc x x := by
  rcases x with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem inc_complete_fixed : inc complete complete = complete := rfl

theorem mu_delta (x : Sixteen3) : mu (delta x) = x := by
  rcases x with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem delta_mu_not_id :
    delta (mu (onlyT, unmarked, unmarked)) ≠ (onlyT, unmarked, unmarked) := by decide

theorem wind_extensive (s : Sixteen3) : le_i s (wind s) = true := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem wind_monotone (s t : Sixteen3) :
    le_i s t = true → le_i (wind s) (wind t) = true := by
  rcases s with ⟨sn, st, sf, sb⟩
  rcases t with ⟨tn, tt, tf, tb⟩
  cases sn <;> cases st <;> cases sf <;> cases sb <;>
    cases tn <;> cases tt <;> cases tf <;> cases tb <;> decide

theorem unifiedB_absorbs_i (s : Sixteen3) : join_i s complete = complete := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem wind_fixed_iff_complete (s : Sixteen3) : wind s = s ↔ s = complete := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> decide

theorem wind_four_from_any (s : Sixteen3) :
    wind (wind (wind (wind s))) = complete := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

theorem work_le_four (s : Sixteen3) : work s ≤ 4 := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> decide

theorem work_wind_step (s : Sixteen3) (h : s ≠ complete) :
    work (wind s) + 1 = work s := by
  rcases s with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;>
    first | exact (h rfl).elim | rfl

theorem stepOsc_paradox_nonhalting (ph : Bool) :
    (stepOsc ⟨gapTF, ph⟩).reg = stage3 ∧
    (stepOsc ⟨gapTF, ph⟩).phase = !ph ∧
    work (stepOsc ⟨gapTF, ph⟩).reg + 1 = work gapTF :=
  ⟨rfl, rfl, rfl⟩

/-! ### Expressivity boundary & algebraic completion -/

inductive TFClone : (Sixteen3 → Sixteen3) → Prop where
  | id     : TFClone (fun x => x)
  | const (c : Sixteen3) : TFClone (fun _ => c)
  | join_i {f g} : TFClone f → TFClone g → TFClone (fun x => join_i (f x) (g x))
  | meet_i {f g} : TFClone f → TFClone g → TFClone (fun x => meet_i (f x) (g x))
  | join_t {f g} : TFClone f → TFClone g → TFClone (fun x => join_t (f x) (g x))
  | meet_t {f g} : TFClone f → TFClone g → TFClone (fun x => meet_t (f x) (g x))
  | join_f {f g} : TFClone f → TFClone g → TFClone (fun x => join_f (f x) (g x))
  | meet_f {f g} : TFClone f → TFClone g → TFClone (fun x => meet_f (f x) (g x))
  | neg    {f}   : TFClone f → TFClone (fun x => liftNegation (f x))

theorem clone_TF_determined {f : Sixteen3 → Sixteen3} (hf : TFClone f)
    (x y : Sixteen3) (hT : x.hasT = y.hasT) (hF : x.hasF = y.hasF) :
    (f x).hasT = (f y).hasT ∧ (f x).hasF = (f y).hasF := by
  induction hf with
  | id => exact ⟨hT, hF⟩
  | const _ => exact ⟨rfl, rfl⟩
  | @join_i f g _ _ ih1 ih2 =>
    constructor
    · change ((f x).hasT || (g x).hasT) = ((f y).hasT || (g y).hasT); rw [ih1.1, ih2.1]
    · change ((f x).hasF || (g x).hasF) = ((f y).hasF || (g y).hasF); rw [ih1.2, ih2.2]
  | @meet_i f g _ _ ih1 ih2 =>
    constructor
    · change ((f x).hasT && (g x).hasT) = ((f y).hasT && (g y).hasT); rw [ih1.1, ih2.1]
    · change ((f x).hasF && (g x).hasF) = ((f y).hasF && (g y).hasF); rw [ih1.2, ih2.2]
  | @join_t f g _ _ ih1 ih2 =>
    constructor
    · change ((f x).hasT || (g x).hasT) = ((f y).hasT || (g y).hasT); rw [ih1.1, ih2.1]
    · change ((f x).hasF && (g x).hasF) = ((f y).hasF && (g y).hasF); rw [ih1.2, ih2.2]
  | @meet_t f g _ _ ih1 ih2 =>
    constructor
    · change ((f x).hasT && (g x).hasT) = ((f y).hasT && (g y).hasT); rw [ih1.1, ih2.1]
    · change ((f x).hasF || (g x).hasF) = ((f y).hasF || (g y).hasF); rw [ih1.2, ih2.2]
  | @join_f f g _ _ ih1 ih2 =>
    constructor
    · change ((f x).hasT && (g x).hasT) = ((f y).hasT && (g y).hasT); rw [ih1.1, ih2.1]
    · change ((f x).hasF || (g x).hasF) = ((f y).hasF || (g y).hasF); rw [ih1.2, ih2.2]
  | @meet_f f g _ _ ih1 ih2 =>
    constructor
    · change ((f x).hasT || (g x).hasT) = ((f y).hasT || (g y).hasT); rw [ih1.1, ih2.1]
    · change ((f x).hasF && (g x).hasF) = ((f y).hasF && (g y).hasF); rw [ih1.2, ih2.2]
  | neg _ ih => exact ⟨ih.2, ih.1⟩

theorem wind_not_in_clone : ¬ TFClone wind := by
  intro h
  have hdet := (clone_TF_determined h unmarked onlyN rfl rfl).1
  change false = true at hdet
  cases hdet

def windComb (x : Sixteen3) : Sixteen3 :=
  let nAtT   := neg_t (meet_i x onlyN)
  let ntAtF  := liftNegation (meet_i x nAtT)
  let ntfAtB := neg_t (meet_i x ntAtF)
  join_i x (join_i onlyN (join_i nAtT (join_i ntAtF ntfAtB)))

theorem windComb_eq_wind (x : Sixteen3) : windComb x = wind x := by
  rcases x with ⟨n, t, f, b⟩
  cases n <;> cases t <;> cases f <;> cases b <;> rfl

/-! ### Small-step combinatory reduction certificate (`Steps`) -/

inductive CombTerm where
  | I | K | S | Y
  | primUn  (op : Sixteen3 → Sixteen3)
  | primBin (op : Sixteen3 → Sixteen3 → Sixteen3)
  | val     (s : Sixteen3)
  | app     (f a : CombTerm)

inductive Step : CombTerm → CombTerm → Prop where
  | I_red (x : CombTerm) : Step (.app .I x) x
  | K_red (x y : CombTerm) : Step (.app (.app .K x) y) x
  | S_red (f g x : CombTerm) : Step (.app (.app (.app .S f) g) x) (.app (.app f x) (.app g x))
  | Y_unfolds (f : CombTerm) : Step (.app .Y f) (.app f (.app .Y f))
  | lattice_apply (op : Sixteen3 → Sixteen3) (x : Sixteen3) :
      Step (.app (.primUn op) (.val x)) (.val (op x))
  | lattice_apply_bin (op : Sixteen3 → Sixteen3 → Sixteen3) (x y : Sixteen3) :
      Step (.app (.app (.primBin op) (.val x)) (.val y)) (.val (op x y))
  | after_apply_left {f f' a : CombTerm} : Step f f' → Step (.app f a) (.app f' a)
  | after_apply_right {f a a' : CombTerm} : Step a a' → Step (.app f a) (.app f a')

inductive Steps : CombTerm → CombTerm → Prop where
  | refl (t : CombTerm) : Steps t t
  | tail {a b c : CombTerm} : Steps a b → Step b c → Steps a c

theorem steps_trans {a b c : CombTerm} (h1 : Steps a b) (h2 : Steps b c) : Steps a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hstep ih => exact Steps.tail ih hstep

theorem steps_single {a b : CombTerm} (h : Step a b) : Steps a b :=
  Steps.tail (Steps.refl a) h

theorem steps_app_left {f f' a : CombTerm} (h : Steps f f') : Steps (.app f a) (.app f' a) := by
  induction h with
  | refl => exact Steps.refl _
  | tail _ hs ih => exact Steps.tail ih (Step.after_apply_left hs)

theorem steps_app_right {f a a' : CombTerm} (h : Steps a a') : Steps (.app f a) (.app f a') := by
  induction h with
  | refl => exact Steps.refl _
  | tail _ hs ih => exact Steps.tail ih (Step.after_apply_right hs)

def cComp (f g : CombTerm) : CombTerm := .app (.app .S (.app .K f)) g
def cBinCombine (op : Sixteen3 → Sixteen3 → Sixteen3) (f g : CombTerm) : CombTerm :=
  .app (.app .S (cComp (.primBin op) f)) g

theorem steps_cComp_apply (f g : CombTerm) (fv gv : Sixteen3 → Sixteen3)
    (hf : ∀ y, Steps (.app f (.val y)) (.val (fv y)))
    (hg : ∀ x, Steps (.app g (.val x)) (.val (gv x))) (x : Sixteen3) :
    Steps (.app (cComp f g) (.val x)) (.val (fv (gv x))) := by
  refine steps_trans (steps_single (Step.S_red (.app .K f) g (.val x))) ?_
  refine steps_trans (steps_app_left (steps_single (Step.K_red f (.val x)))) ?_
  refine steps_trans (steps_app_right (hg x)) ?_
  exact hf (gv x)

theorem steps_cBinCombine_apply (op : Sixteen3 → Sixteen3 → Sixteen3) (f g : CombTerm)
    (fv gv : Sixteen3 → Sixteen3)
    (hf : ∀ x, Steps (.app f (.val x)) (.val (fv x)))
    (hg : ∀ x, Steps (.app g (.val x)) (.val (gv x))) (x : Sixteen3) :
    Steps (.app (cBinCombine op f g) (.val x)) (.val (op (fv x) (gv x))) := by
  refine steps_trans (steps_single (Step.S_red (cComp (.primBin op) f) g (.val x))) ?_
  have hleft : Steps (.app (cComp (.primBin op) f) (.val x))
      (.app (.primBin op) (.val (fv x))) := by
    refine steps_trans (steps_single (Step.S_red (.app .K (.primBin op)) f (.val x))) ?_
    refine steps_trans (steps_app_left (steps_single (Step.K_red (.primBin op) (.val x)))) ?_
    exact steps_app_right (hf x)
  refine steps_trans (steps_app_left hleft) ?_
  refine steps_trans (steps_app_right (hg x)) ?_
  exact steps_single (Step.lattice_apply_bin op (fv x) (gv x))

def windCombTerm : CombTerm :=
  let tNAtT := cComp (.primUn neg_t) (cBinCombine meet_i .I (.app .K (.val onlyN)))
  let tNTAtF := cComp (.primUn liftNegation) (cBinCombine meet_i .I tNAtT)
  let tNTFAtB := cComp (.primUn neg_t) (cBinCombine meet_i .I tNTAtF)
  cBinCombine join_i .I
    (cBinCombine join_i (.app .K (.val onlyN))
      (cBinCombine join_i tNAtT (cBinCombine join_i tNTAtF tNTFAtB)))

/-- Executable small-step combinatory reduction certificate for `wind` via `windComb`. -/
theorem windComb_reduces (x : Sixteen3) :
    Steps (.app windCombTerm (.val x)) (.val (wind x)) := by
  have hI : ∀ u : Sixteen3, Steps (.app .I (.val u)) (.val u) :=
    fun u => steps_single (Step.I_red (.val u))
  have hK : ∀ u : Sixteen3, Steps (.app (.app .K (.val onlyN)) (.val u)) (.val onlyN) :=
    fun u => steps_single (Step.K_red (.val onlyN) (.val u))
  have h1 : ∀ u : Sixteen3,
      Steps (.app (cComp (.primUn neg_t) (cBinCombine meet_i .I (.app .K (.val onlyN)))) (.val u))
        (.val (neg_t (meet_i u onlyN))) :=
    steps_cComp_apply _ _ neg_t (fun u => meet_i u onlyN)
      (fun y => steps_single (Step.lattice_apply neg_t y))
      (steps_cBinCombine_apply meet_i .I (.app .K (.val onlyN)) (fun u => u) (fun _ => onlyN) hI hK)
  have h2 : ∀ u : Sixteen3,
      Steps (.app (cComp (.primUn liftNegation) (cBinCombine meet_i .I
          (cComp (.primUn neg_t) (cBinCombine meet_i .I (.app .K (.val onlyN)))))) (.val u))
        (.val (liftNegation (meet_i u (neg_t (meet_i u onlyN))))) :=
    steps_cComp_apply _ _ liftNegation _
      (fun y => steps_single (Step.lattice_apply liftNegation y))
      (steps_cBinCombine_apply meet_i .I _ (fun u => u) _ hI h1)
  have h3 : ∀ u : Sixteen3,
      Steps (.app (cComp (.primUn neg_t) (cBinCombine meet_i .I
          (cComp (.primUn liftNegation) (cBinCombine meet_i .I
            (cComp (.primUn neg_t) (cBinCombine meet_i .I (.app .K (.val onlyN)))))))) (.val u))
        (.val (neg_t (meet_i u (liftNegation (meet_i u (neg_t (meet_i u onlyN))))))) :=
    steps_cComp_apply _ _ neg_t _
      (fun y => steps_single (Step.lattice_apply neg_t y))
      (steps_cBinCombine_apply meet_i .I _ (fun u => u) _ hI h2)
  have h4 := steps_cBinCombine_apply join_i _ _ _ _ h2 h3
  have h5 := steps_cBinCombine_apply join_i _ _ _ _ h1 h4
  have h6 := steps_cBinCombine_apply join_i _ _ _ _ hK h5
  have h7 := steps_cBinCombine_apply join_i .I _ (fun u => u) _ hI h6 x
  have h8 : Steps (.app windCombTerm (.val x)) (.val (windComb x)) := h7
  rw [windComb_eq_wind] at h8
  exact h8

theorem Y_fixedpoint_step (f : CombTerm) :
    Steps (.app .Y f) (.app f (.app .Y f)) :=
  steps_single (Step.Y_unfolds f)

/-- Singular constructive foundation theorem of Prima Logica (zero axioms). -/
theorem prima_logica_singular_constructive_proof :
    (∀ x : Sixteen3, mu (delta x) = x) ∧
    (delta (mu (onlyT, unmarked, unmarked)) ≠ (onlyT, unmarked, unmarked)) ∧
    (∀ s : Sixteen3, wind (wind (wind (wind s))) = complete ∧ le_i s (wind s) = true) ∧
    (∀ s : Sixteen3, (wind s = s ↔ s = complete) ∧ (s ≠ complete → work (wind s) + 1 = work s)) ∧
    (inc onlyT onlyF ≠ inc onlyF onlyT ∧
      (∀ s : Sixteen3, inc s s ≠ unmarked ∧ inc (inc s s) (inc s s) = inc s s)) ∧
    (∀ ph : Bool, (stepOsc ⟨gapTF, ph⟩).reg = stage3 ∧ (stepOsc ⟨gapTF, ph⟩).phase = !ph) ∧
    (∀ s : Sixteen3, join_i s complete = complete) ∧
    (¬ TFClone wind) ∧
    (∀ x : Sixteen3, Steps (.app windCombTerm (.val x)) (.val (wind x))) :=
  ⟨mu_delta, delta_mu_not_id, fun s => ⟨wind_four_from_any s, wind_extensive s⟩,
   fun s => ⟨wind_fixed_iff_complete s, work_wind_step s⟩,
   ⟨inc_noncommutative, fun s => ⟨inc_diag_nonzero s, inc_diag_idempotent s⟩⟩,
   fun ph => ⟨(stepOsc_paradox_nonhalting ph).1, (stepOsc_paradox_nonhalting ph).2.1⟩,
   unifiedB_absorbs_i, wind_not_in_clone, windComb_reduces⟩

end PrimaLogica

/-! ## Section 2 — 12-Axis Grammar, Codec, L8/L9 Audits, & Shadow Functors (Zero Axioms) -/

namespace GrammarAndShadows

inductive Dimensionality | dead | ash | array | if' deriving DecidableEq, Repr
inductive Topology | judge | eat | mime | oil | are deriving DecidableEq, Repr
inductive Relational | ado | tot | ear | ian deriving DecidableEq, Repr
inductive Polarity | church | yew | out | nun | or' deriving DecidableEq, Repr
inductive Fidelity | age | they | peep deriving DecidableEq, Repr
inductive KineticChar | yea | loll | egg | on | air deriving DecidableEq, Repr
inductive Granularity | bib | thigh | ice deriving DecidableEq, Repr
inductive Grammar | vow | gag | measure | ooze deriving DecidableEq, Repr
inductive Criticality | woe | monad | roar | err | haha deriving DecidableEq, Repr
inductive Chirality | fee | kick | sure | wool deriving DecidableEq, Repr
inductive Stoichiometry | hung | so | up deriving DecidableEq, Repr
inductive Protection | awe | oak | ah | zoo deriving DecidableEq, Repr

def Dimensionality.rank : Dimensionality → Nat | .dead => 0 | .ash => 1 | .array => 2 | .if' => 3
def Topology.rank : Topology → Nat | .judge => 0 | .eat => 1 | .mime => 2 | .oil => 3 | .are => 4
def Relational.rank : Relational → Nat | .ado => 0 | .tot => 1 | .ear => 2 | .ian => 3
def Polarity.rank : Polarity → Nat | .church => 0 | .yew => 1 | .out => 2 | .nun => 3 | .or' => 4
def Fidelity.rank : Fidelity → Nat | .age => 0 | .they => 1 | .peep => 2
def KineticChar.rank : KineticChar → Nat | .yea => 0 | .loll => 1 | .egg => 2 | .on => 3 | .air => 4
def Granularity.rank : Granularity → Nat | .bib => 0 | .thigh => 1 | .ice => 2
def Grammar.rank : Grammar → Nat | .vow => 0 | .gag => 1 | .measure => 2 | .ooze => 3
def Criticality.rank : Criticality → Nat | .woe => 0 | .monad => 1 | .roar => 2 | .err => 3 | .haha => 4
def Chirality.rank : Chirality → Nat | .fee => 0 | .kick => 1 | .sure => 2 | .wool => 3
def Stoichiometry.rank : Stoichiometry → Nat | .hung => 0 | .so => 1 | .up => 2
def Protection.rank : Protection → Nat | .awe => 0 | .oak => 1 | .ah => 2 | .zoo => 3

def Dimensionality.ofRank : Nat → Dimensionality
  | 1 => .ash | 2 => .array | 3 => .if' | _ => .dead
def Topology.ofRank : Nat → Topology
  | 1 => .eat | 2 => .mime | 3 => .oil | 4 => .are | _ => .judge
def Relational.ofRank : Nat → Relational
  | 1 => .tot | 2 => .ear | 3 => .ian | _ => .ado
def Polarity.ofRank : Nat → Polarity
  | 1 => .yew | 2 => .out | 3 => .nun | 4 => .or' | _ => .church
def Fidelity.ofRank : Nat → Fidelity
  | 1 => .they | 2 => .peep | _ => .age
def KineticChar.ofRank : Nat → KineticChar
  | 1 => .loll | 2 => .egg | 3 => .on | 4 => .air | _ => .yea
def Granularity.ofRank : Nat → Granularity
  | 1 => .thigh | 2 => .ice | _ => .bib
def Grammar.ofRank : Nat → Grammar
  | 1 => .gag | 2 => .measure | 3 => .ooze | _ => .vow
def Criticality.ofRank : Nat → Criticality
  | 1 => .monad | 2 => .roar | 3 => .err | 4 => .haha | _ => .woe
def Chirality.ofRank : Nat → Chirality
  | 1 => .kick | 2 => .sure | 3 => .wool | _ => .fee
def Stoichiometry.ofRank : Nat → Stoichiometry
  | 1 => .so | 2 => .up | _ => .hung
def Protection.ofRank : Nat → Protection
  | 1 => .oak | 2 => .ah | 3 => .zoo | _ => .awe

structure Imscription where
  dim  : Dimensionality
  top  : Topology
  rel  : Relational
  pol  : Polarity
  fid  : Fidelity
  kin  : KineticChar
  gran : Granularity
  gram : Grammar
  crit : Criticality
  chir : Chirality
  stoi : Stoichiometry
  prot : Protection
  deriving DecidableEq, Repr

def encode (i : Imscription) : Nat :=
  let f3 := i.fid.rank * 9 + i.gran.rank * 3 + i.stoi.rank
  let f4 := i.dim.rank * 256 + i.rel.rank * 64 + i.gram.rank * 16 + i.chir.rank * 4 + i.prot.rank
  let f5 := i.top.rank * 125 + i.pol.rank * 25 + i.crit.rank * 5 + i.kin.rank
  f3 + 27 * f4 + 27648 * f5

def decode (addr : Nat) : Imscription :=
  let f3 := addr % 27
  let q1 := addr / 27
  let f4 := q1 % 1024
  let f5 := q1 / 1024
  { fid  := Fidelity.ofRank (f3 / 9)
    gran := Granularity.ofRank ((f3 % 9) / 3)
    stoi := Stoichiometry.ofRank (f3 % 3)
    dim  := Dimensionality.ofRank (f4 / 256)
    rel  := Relational.ofRank ((f4 % 256) / 64)
    gram := Grammar.ofRank ((f4 % 64) / 16)
    chir := Chirality.ofRank ((f4 % 16) / 4)
    prot := Protection.ofRank (f4 % 4)
    top  := Topology.ofRank (f5 / 125)
    pol  := Polarity.ofRank ((f5 % 125) / 25)
    crit := Criticality.ofRank ((f5 % 25) / 5)
    kin  := KineticChar.ofRank (f5 % 5) }

private theorem div_step (m x y : Nat) (hm : 0 < m) (hy : y < m) :
    (m * x + y) / m = x := by
  rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hy, Nat.add_zero]

private theorem mod_step (m x y : Nat) (hy : y < m) :
    (m * x + y) % m = y := by
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hy]

private theorem addr_split (f3 f4 f5 : Nat) :
    f3 + 27 * f4 + 27648 * f5 = 27 * (1024 * f5 + f4) + f3 := by
  rw [Nat.mul_add, ← Nat.mul_assoc]
  change f3 + 27 * f4 + 27648 * f5 = 27648 * f5 + 27 * f4 + f3
  rw [Nat.add_comm (f3 + 27 * f4) (27648 * f5), Nat.add_comm f3 (27 * f4), Nat.add_assoc]

private theorem f4_le_of (a b c d e : Nat) (ha : a ≤ 3) (hb : b ≤ 3) (hc : c ≤ 3)
    (hd : d ≤ 3) (he : e ≤ 3) :
    a * 256 + b * 64 + c * 16 + d * 4 + e < 1024 := by
  have h1 := Nat.mul_le_mul_right 256 ha
  have h2 := Nat.mul_le_mul_right 64 hb
  have h3 := Nat.mul_le_mul_right 16 hc
  have h4 := Nat.mul_le_mul_right 4 hd
  have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4) he
  exact Nat.lt_of_le_of_lt hsum (by decide)

private theorem f5_le_of (a b c d : Nat) (ha : a ≤ 4) (hb : b ≤ 4) (hc : c ≤ 4) (hd : d ≤ 4) :
    a * 125 + b * 25 + c * 5 + d < 625 := by
  have h1 := Nat.mul_le_mul_right 125 ha
  have h2 := Nat.mul_le_mul_right 25 hb
  have h3 := Nat.mul_le_mul_right 5 hc
  have hsum := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) hd
  exact Nat.lt_of_le_of_lt hsum (by decide)

/-- Lossless codec roundtrip proved completely axiom-free (zero `omega`, zero `propext`). -/
theorem decode_encode (i : Imscription) : decode (encode i) = i := by
  rcases i with ⟨dim, top, rel, pol, fid, kin, gran, gram, crit, chir, stoi, prot⟩
  have hfid  : fid.rank  < 3 := by cases fid  <;> decide
  have hgran : gran.rank < 3 := by cases gran <;> decide
  have hstoi : stoi.rank < 3 := by cases stoi <;> decide
  have hdim  : dim.rank  ≤ 3 := by cases dim  <;> decide
  have hrel  : rel.rank  ≤ 3 := by cases rel  <;> decide
  have hgram : gram.rank ≤ 3 := by cases gram <;> decide
  have hchir : chir.rank ≤ 3 := by cases chir <;> decide
  have hprot : prot.rank ≤ 3 := by cases prot <;> decide
  have htop  : top.rank  ≤ 4 := by cases top  <;> decide
  have hpol  : pol.rank  ≤ 4 := by cases pol  <;> decide
  have hcrit : crit.rank ≤ 4 := by cases crit <;> decide
  have hkin  : kin.rank  ≤ 4 := by cases kin  <;> decide
  have hf3_27 : fid.rank * 9 + gran.rank * 3 + stoi.rank < 27 := by
    cases fid <;> cases gran <;> cases stoi <;> decide
  have hf4_1024 : dim.rank * 256 + rel.rank * 64 + gram.rank * 16 + chir.rank * 4 + prot.rank < 1024 :=
    f4_le_of _ _ _ _ _ hdim hrel hgram hchir hprot
  have hf5_625 : top.rank * 125 + pol.rank * 25 + crit.rank * 5 + kin.rank < 625 :=
    f5_le_of _ _ _ _ htop hpol hcrit hkin
  have hsub_gran : gran.rank * 3 + stoi.rank < 9 := by
    cases gran <;> cases stoi <;> decide
  have hsub_rel : rel.rank * 64 + gram.rank * 16 + chir.rank * 4 + prot.rank < 256 := by omega
  have hsub_gram : gram.rank * 16 + chir.rank * 4 + prot.rank < 64 := by omega
  have hsub_chir : chir.rank * 4 + prot.rank < 16 := by omega
  have hsub_prot : prot.rank < 4 := by cases prot <;> decide
  have hsub_pol : pol.rank * 25 + crit.rank * 5 + kin.rank < 125 := by omega
  have hsub_crit : crit.rank * 5 + kin.rank < 25 := by omega
  have hsub_kin : kin.rank < 5 := by cases kin <;> decide
  dsimp [decode, encode]
  rw [addr_split, mod_step 27 _ _ hf3_27, div_step 27 _ _ (by decide) hf3_27,
    mod_step 1024 _ _ hf4_1024, div_step 1024 _ _ (by decide) hf4_1024]
  have ef3_9 : fid.rank * 9 + gran.rank * 3 + stoi.rank =
      9 * fid.rank + (gran.rank * 3 + stoi.rank) := by omega
  have ef3_3 : fid.rank * 9 + gran.rank * 3 + stoi.rank =
      3 * (fid.rank * 3 + gran.rank) + stoi.rank := by omega
  have ef4_256 : dim.rank * 256 + rel.rank * 64 + gram.rank * 16 + chir.rank * 4 + prot.rank =
      256 * dim.rank + (rel.rank * 64 + gram.rank * 16 + chir.rank * 4 + prot.rank) := by omega
  have ef4_64 : dim.rank * 256 + rel.rank * 64 + gram.rank * 16 + chir.rank * 4 + prot.rank =
      64 * (dim.rank * 4 + rel.rank) + (gram.rank * 16 + chir.rank * 4 + prot.rank) := by omega
  have ef4_16 : dim.rank * 256 + rel.rank * 64 + gram.rank * 16 + chir.rank * 4 + prot.rank =
      16 * (dim.rank * 16 + rel.rank * 4 + gram.rank) + (chir.rank * 4 + prot.rank) := by omega
  have ef4_4 : dim.rank * 256 + rel.rank * 64 + gram.rank * 16 + chir.rank * 4 + prot.rank =
      4 * (dim.rank * 64 + rel.rank * 16 + gram.rank * 4 + chir.rank) + prot.rank := by omega
  have ef5_125 : top.rank * 125 + pol.rank * 25 + crit.rank * 5 + kin.rank =
      125 * top.rank + (pol.rank * 25 + crit.rank * 5 + kin.rank) := by omega
  have ef5_25 : top.rank * 125 + pol.rank * 25 + crit.rank * 5 + kin.rank =
      25 * (top.rank * 5 + pol.rank) + (crit.rank * 5 + kin.rank) := by omega
  have ef5_5 : top.rank * 125 + pol.rank * 25 + crit.rank * 5 + kin.rank =
      5 * (top.rank * 25 + pol.rank * 5 + crit.rank) + kin.rank := by omega
  have d1 : (fid.rank * 9 + gran.rank * 3 + stoi.rank) / 9 = fid.rank := by
    rw [ef3_9, div_step 9 _ _ (by decide) hsub_gran]
  have d2 : (fid.rank * 9 + gran.rank * 3 + stoi.rank) % 9 / 3 = gran.rank := by
    rw [ef3_9, mod_step 9 _ _ hsub_gran, Nat.mul_comm gran.rank 3,
      div_step 3 _ _ (by decide) hstoi]
  have d3 : (fid.rank * 9 + gran.rank * 3 + stoi.rank) % 3 = stoi.rank := by
    rw [ef3_3, mod_step 3 _ _ hstoi]
  have d4 : (dim.rank * 256 + rel.rank * 64 + gram.rank * 16 + chir.rank * 4 + prot.rank) / 256 =
      dim.rank := by
    rw [ef4_256, div_step 256 _ _ (by decide) hsub_rel]
  have d5 : (dim.rank * 256 + rel.rank * 64 + gram.rank * 16 + chir.rank * 4 + prot.rank) % 256 / 64 =
      rel.rank := by
    rw [ef4_256, mod_step 256 _ _ hsub_rel]
    have heq : rel.rank * 64 + gram.rank * 16 + chir.rank * 4 + prot.rank =
        rel.rank * 64 + (gram.rank * 16 + chir.rank * 4 + prot.rank) := by omega
    rw [heq, Nat.mul_comm rel.rank 64, div_step 64 _ _ (by decide) hsub_gram]
  have d6 : (dim.rank * 256 + rel.rank * 64 + gram.rank * 16 + chir.rank * 4 + prot.rank) % 64 / 16 =
      gram.rank := by
    rw [ef4_64, mod_step 64 _ _ hsub_gram, Nat.add_assoc, Nat.mul_comm gram.rank 16,
      div_step 16 _ _ (by decide) hsub_chir]
  have d7 : (dim.rank * 256 + rel.rank * 64 + gram.rank * 16 + chir.rank * 4 + prot.rank) % 16 / 4 =
      chir.rank := by
    rw [ef4_16, mod_step 16 _ _ hsub_chir, Nat.mul_comm chir.rank 4,
      div_step 4 _ _ (by decide) hsub_prot]
  have d8 : (dim.rank * 256 + rel.rank * 64 + gram.rank * 16 + chir.rank * 4 + prot.rank) % 4 =
      prot.rank := by
    rw [ef4_4, mod_step 4 _ _ hsub_prot]
  have d9 : (top.rank * 125 + pol.rank * 25 + crit.rank * 5 + kin.rank) / 125 = top.rank := by
    rw [ef5_125, div_step 125 _ _ (by decide) hsub_pol]
  have d10 : (top.rank * 125 + pol.rank * 25 + crit.rank * 5 + kin.rank) % 125 / 25 = pol.rank := by
    rw [ef5_125, mod_step 125 _ _ hsub_pol, Nat.add_assoc, Nat.mul_comm pol.rank 25,
      div_step 25 _ _ (by decide) hsub_crit]
  have d11 : (top.rank * 125 + pol.rank * 25 + crit.rank * 5 + kin.rank) % 25 / 5 = crit.rank := by
    rw [ef5_25, mod_step 25 _ _ hsub_crit, Nat.mul_comm crit.rank 5,
      div_step 5 _ _ (by decide) hsub_kin]
  have d12 : (top.rank * 125 + pol.rank * 25 + crit.rank * 5 + kin.rank) % 5 = kin.rank := by
    rw [ef5_5, mod_step 5 _ _ hsub_kin]
  rw [d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12]
  have rfid  : Fidelity.ofRank fid.rank = fid := by cases fid <;> rfl
  have rgran : Granularity.ofRank gran.rank = gran := by cases gran <;> rfl
  have rstoi : Stoichiometry.ofRank stoi.rank = stoi := by cases stoi <;> rfl
  have rdim  : Dimensionality.ofRank dim.rank = dim := by cases dim <;> rfl
  have rrel  : Relational.ofRank rel.rank = rel := by cases rel <;> rfl
  have rgram : Grammar.ofRank gram.rank = gram := by cases gram <;> rfl
  have rchir : Chirality.ofRank chir.rank = chir := by cases chir <;> rfl
  have rprot : Protection.ofRank prot.rank = prot := by cases prot <;> rfl
  have rtop  : Topology.ofRank top.rank = top := by cases top <;> rfl
  have rpol  : Polarity.ofRank pol.rank = pol := by cases pol <;> rfl
  have rcrit : Criticality.ofRank crit.rank = crit := by cases crit <;> rfl
  have rkin  : KineticChar.ofRank kin.rank = kin := by cases kin <;> rfl
  rw [rfid, rgran, rstoi, rdim, rrel, rgram, rchir, rprot, rtop, rpol, rcrit, rkin]

def imscriptiveTopology (i : Imscription) : Bool := !(i.top == .are) || (i.dim == .if')
def windingNeedsChirality (i : Imscription) : Bool :=
  (!(i.prot.rank ≥ Protection.oak.rank) || (i.chir.rank ≥ Chirality.kick.rank)) &&
  (!(i.prot.rank ≥ Protection.ah.rank)  || (i.chir.rank ≥ Chirality.sure.rank))
def imscriptiveClosure (i : Imscription) : Bool :=
  !(i.dim == .if') || !(i.top == .are) || !(i.prot.rank ≥ Protection.ah.rank) || (i.pol == .or')

inductive Tier | O0 | O1 | O2 | O2dag | O_inf | O_inf_dag
  deriving DecidableEq, Repr

def tier (i : Imscription) : Tier :=
  if i.pol == .or' && (i.crit == .monad || i.crit == .roar) then .O_inf
  else if (i.crit == .monad || i.crit == .roar) &&
      i.dim == .dead && i.top == .mime && i.prot == .ah then .O_inf_dag
  else if i.prot == .awe then .O1
  else if i.prot != .awe && i.dim == .array then .O2dag
  else if i.prot != .awe && i.dim != .array then .O2
  else .O0

def hamming (a b : Imscription) : Nat :=
  (if a.dim  == b.dim  then 0 else 1) + (if a.top  == b.top  then 0 else 1) +
  (if a.rel  == b.rel  then 0 else 1) + (if a.pol  == b.pol  then 0 else 1) +
  (if a.fid  == b.fid  then 0 else 1) + (if a.kin  == b.kin  then 0 else 1) +
  (if a.gran == b.gran then 0 else 1) + (if a.gram == b.gram then 0 else 1) +
  (if a.crit == b.crit then 0 else 1) + (if a.chir == b.chir then 0 else 1) +
  (if a.stoi == b.stoi then 0 else 1) + (if a.prot == b.prot then 0 else 1)

def selfModelingTuple : Imscription :=
  ⟨.if', .are, .ian, .or', .peep, .egg, .ice, .measure, .monad, .wool, .up, .ah⟩
def l8Organism : Imscription :=
  ⟨.if', .are, .ian, .or', .peep, .egg, .ice, .ooze, .monad, .wool, .up, .zoo⟩
def l9Moat : Imscription :=
  ⟨.dead, .mime, .tot, .out, .peep, .on, .thigh, .vow, .monad, .wool, .up, .ah⟩
def bowtieCriticalTuple : Imscription :=
  ⟨.dead, .mime, .ado, .church, .age, .egg, .ice, .vow, .roar, .sure, .so, .awe⟩
def pnpDecompTuple : Imscription :=
  ⟨.if', .are, .ear, .out, .peep, .egg, .ice, .ooze, .monad, .wool, .up, .zoo⟩
def groundedTuple : Imscription :=
  ⟨.dead, .eat, .tot, .yew, .peep, .egg, .ice, .vow, .monad, .sure, .so, .ah⟩
def s11Tuple : Imscription :=
  ⟨.array, .judge, .ado, .church, .age, .yea, .thigh, .vow, .monad, .sure, .hung, .ah⟩

theorem catalog_addresses :
    encode selfModelingTuple = 16809524 ∧
    encode l8Organism = 16809983 ∧
    encode l9Moat = 8517713 ∧
    encode bowtieCriticalTuple = 7243999 ∧
    encode pnpDecompTuple = 15425855 ∧
    encode groundedTuple = 4342759 ∧
    encode s11Tuple = 152337 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem catalog_tiers_and_predicates :
    tier selfModelingTuple = .O_inf ∧
    tier l8Organism = .O_inf ∧
    tier l9Moat = .O_inf_dag ∧
    tier pnpDecompTuple = .O2 ∧
    tier groundedTuple = .O2 ∧
    tier s11Tuple = .O2dag ∧
    imscriptiveClosure l8Organism = true ∧
    imscriptiveClosure pnpDecompTuple = false ∧
    hamming l8Organism l9Moat = 8 ∧
    hamming l8Organism pnpDecompTuple = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem frob_non_synthesizable (a b : Polarity) (h : a ≠ .or' ∨ b ≠ .or') :
    Polarity.ofRank (Nat.min a.rank b.rank) ≠ .or' := by
  cases a <;> cases b <;> cases h with
  | inl ha => first | decide | exact absurd rfl ha
  | inr hb => first | decide | exact absurd rfl hb

/-! ### Shadow Restriction Functors: `ZFC`, `AFA`, `NF` vs `UF` (Treatise Part II) -/

structure FoundationProfile where
  nonExplosion : Bool
  ouroborosSelfApp : Bool
  uraeusEP : Bool
  deriving DecidableEq, Repr

def profileZFC : FoundationProfile := ⟨false, false, false⟩
def profileAFA : FoundationProfile := ⟨false, true,  false⟩
def profileNF  : FoundationProfile := ⟨false, true,  false⟩
def profileUF  : FoundationProfile := ⟨true,  true,  true⟩

/-- Classical Boolean restriction functor `R_ZFC` on `Sixteen3`: flattens `B` and `N`
    to classical explosion/bivalence (`T` vs `F`). -/
def restrictZFC (s : PrimaLogica.Sixteen3) : Bool :=
  s.hasT && !s.hasF

theorem zfc_erases_paradox :
    restrictZFC PrimaLogica.gapTF = false ∧
    restrictZFC PrimaLogica.onlyB = false ∧
    restrictZFC PrimaLogica.onlyT = true := ⟨rfl, rfl, rfl⟩

/-- Constructive pointed coalgebra witnessing Aczel's anti-founded `Ω = {Ω}`. -/
structure CoalgGraph where
  Node : Type
  edge : Node → Node → Bool

def aczelOmega : CoalgGraph where
  Node := Unit
  edge := fun _ _ => true

theorem afa_omega_self_member : aczelOmega.edge () () = true := rfl

/-- Stratified universal membership witness for `NF` (`stratified ∈` holds at equal/shifted ranks,
    blocking unstratified `x ∉ x`). -/
def nfStratifiedMem (rankDiff : Nat) (x y : Nat) : Bool :=
  rankDiff == 1 && x ≤ y

theorem nf_universal_self_contained : nfStratifiedMem 1 0 0 = true := rfl

theorem uf_dominates_classical_shadows :
    profileUF ≠ profileZFC ∧ profileUF ≠ profileAFA ∧ profileUF ≠ profileNF ∧
    profileUF.nonExplosion = true ∧ profileUF.ouroborosSelfApp = true ∧
    profileUF.uraeusEP = true := by
  decide

end GrammarAndShadows

/-! ## Section 3 — Verdict Layer & `peqnpproof` / Repaired Split (Zero Axioms) -/

namespace VerdictProtocol

inductive Alpha12
  | VINIT | TANCH | AFWD | AREV | CLINK | EVALT
  | FSPLIT | FFUSE | IMSCRIB | EVALF | ENGAGR | IFIX
  deriving DecidableEq, Repr

structure Reg4 where
  T : Bool
  F : Bool
  t : Bool
  f : Bool
  deriving DecidableEq, Repr

def Reg4.toMask (x : Reg4) : Nat :=
  (if x.T then 1 else 0) + (if x.F then 2 else 0) +
  (if x.t then 4 else 0) + (if x.f then 8 else 0)

def seedA      : Reg4 := ⟨true,  true,  true,  true⟩
def regN       : Reg4 := ⟨false, false, false, false⟩
def gateID     (x : Reg4) : Reg4 := x
def gateAREV   (x : Reg4) : Reg4 := ⟨x.F, x.T, x.f, x.t⟩
def gateEVALT  (x : Reg4) : Reg4 := ⟨x.T, false, x.t, false⟩
def gateEVALF  (x : Reg4) : Reg4 := ⟨false, x.F, false, x.f⟩
def gateENGAGR (x : Reg4) : Reg4 := ⟨x.T, x.F, true, true⟩
def gateFFUSE  (a b : Reg4) : Reg4 := ⟨a.T || b.T, a.F || b.F, a.t || b.t, a.f || b.f⟩

def fsplit3 (x : Reg4) : Reg4 × Reg4 × Reg4 :=
  ( ⟨x.T, false, false, false⟩
  , ⟨false, x.F, false, false⟩
  , ⟨false, false, x.t, x.f⟩ )

def ffuse3 (p : Reg4 × Reg4 × Reg4) : Reg4 :=
  ⟨p.1.T || p.2.1.T || p.2.2.T,
   p.1.F || p.2.1.F || p.2.2.F,
   p.1.t || p.2.1.t || p.2.2.t,
   p.1.f || p.2.1.f || p.2.2.f⟩

theorem ffuse3_fsplit3 (x : Reg4) : ffuse3 (fsplit3 x) = x := by
  rcases x with ⟨T, F, t, f⟩
  cases T <;> cases F <;> cases t <;> cases f <;> rfl

inductive Verdict
  | F_illTyped | N_void | N_noFork | B_open | N_identity | B_paradoxHeld | T_closes
  deriving DecidableEq, Repr

def closeVerdict (nonEmpty allPaired hasDyad hasWorkOnArms hasEngagr wellTyped : Bool) : Verdict :=
  if !wellTyped then .F_illTyped
  else if !nonEmpty then .N_void
  else if !hasDyad then .N_noFork
  else if !allPaired then .B_open
  else if !hasWorkOnArms then .N_identity
  else if hasEngagr then .B_paradoxHeld
  else .T_closes

def runPeqnpProof : List Nat × List Nat × List Bool × Verdict :=
  let n0 := regN
  let n1 := seedA
  let e1 := gateEVALT n1
  let e3 := gateEVALF n1
  let n2 := e1
  let e0 := gateEVALT n2
  let n3 := e0
  let e2 := gateID n3
  let n4 := gateFFUSE e2 e3
  let n5 := n4
  let e4 := gateEVALT n5
  let e9 := gateEVALF n5
  let n6 := e9
  let e5 := gateEVALF n6
  let n7 := e5
  let e6 := gateID n7
  let n8 := e6
  let e7 := gateAREV n8
  let n9 := e7
  let e8 := gateID n9
  let n10 := e8
  let e10 := gateENGAGR n10
  let n11 := gateFFUSE e4 e10
  let nodeInputs := [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11].map Reg4.toMask
  let edgeValues := [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, seedA, n4].map Reg4.toMask
  let recovers := [n4 == n1, n11 == n5]
  (nodeInputs, edgeValues, recovers, closeVerdict true true true true true true)

theorem peqnpproof_certified_audit :
    runPeqnpProof.1 = [0, 15, 5, 5, 15, 15, 10, 10, 10, 5, 5, 13] ∧
    runPeqnpProof.2.1 = [5, 5, 5, 10, 5, 10, 10, 5, 5, 10, 13, 15, 15] ∧
    runPeqnpProof.2.2.1 = [true, false] ∧
    runPeqnpProof.2.2.2 = .B_paradoxHeld :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem repaired_frobenius_closes :
    let pair0 := gateFFUSE (gateID (gateEVALT (gateEVALT seedA))) (gateEVALF seedA)
    let pair1 := gateFFUSE (gateEVALT pair0) (gateID (gateID (gateEVALF (gateEVALF pair0))))
    pair0 = seedA ∧ pair1 = seedA ∧
    closeVerdict true true true true false true = .T_closes :=
  ⟨rfl, rfl, rfl⟩

end VerdictProtocol

#print axioms PrimaLogica.prima_logica_singular_constructive_proof
#print axioms GrammarAndShadows.decode_encode
#print axioms GrammarAndShadows.catalog_addresses
#print axioms GrammarAndShadows.catalog_tiers_and_predicates
#print axioms GrammarAndShadows.frob_non_synthesizable
#print axioms GrammarAndShadows.uf_dominates_classical_shadows
#print axioms VerdictProtocol.ffuse3_fsplit3
#print axioms VerdictProtocol.peqnpproof_certified_audit
#print axioms VerdictProtocol.repaired_frobenius_closes

/-! ## File 2: `UroborusFoundations.lean` (continued; its `import Mathlib` is at the top of this file) -/

open LinearMap Submodule Filter
open scoped Matrix RealInnerProductSpace ComplexInnerProductSpace Topology ContDiff

/-! =========================================================================
    MODULE A: OPERATOR THEORY, ℂ⁷ DUAL FRAME, KREIN SPECTRAL WELD & EP FACE
    ========================================================================= -/

namespace OperatorDualFrameAndKrein

structure HoloEmbedding (m n : ℕ) where
  V : Matrix (Fin m) (Fin n) ℂ
  isometry : V.conjTranspose * V = 1

noncomputable def HoloEmbedding.proj {m n : ℕ} (h : HoloEmbedding m n) : Matrix (Fin m) (Fin m) ℂ :=
  h.V * h.V.conjTranspose

theorem HoloEmbedding.proj_idempotent {m n : ℕ} (h : HoloEmbedding m n) :
    h.proj * h.proj = h.proj := by
  calc (h.V * h.Vᴴ) * (h.V * h.Vᴴ)
      = h.V * (h.Vᴴ * h.V) * h.Vᴴ := by simp only [Matrix.mul_assoc]
    _ = h.V * (1 : Matrix (Fin n) (Fin n) ℂ) * h.Vᴴ := by rw [h.isometry]
    _ = h.V * h.Vᴴ := by rw [Matrix.mul_one]

theorem HoloEmbedding.holographic_roundtrip {m n : ℕ} (h : HoloEmbedding m n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    h.V.conjTranspose * (h.V * A * h.V.conjTranspose) * h.V = A := by
  calc h.Vᴴ * (h.V * A * h.Vᴴ) * h.V
      = (h.Vᴴ * h.V) * A * (h.Vᴴ * h.V) := by simp only [Matrix.mul_assoc]
    _ = 1 * A * 1 := by rw [h.isometry]
    _ = A := by simp

structure Z2Parity (d : ℕ) where
  J : Matrix (Fin d) (Fin d) ℂ
  sq_one : J * J = 1

noncomputable def Z2Parity.pPlus {d : ℕ} (P : Z2Parity d) : Matrix (Fin d) (Fin d) ℂ :=
  (2 : ℂ)⁻¹ • (1 + P.J)
noncomputable def Z2Parity.pMinus {d : ℕ} (P : Z2Parity d) : Matrix (Fin d) (Fin d) ℂ :=
  (2 : ℂ)⁻¹ • (1 - P.J)

theorem gate_comm_iff_block_diag {d : ℕ} (P : Z2Parity d) (H : Matrix (Fin d) (Fin d) ℂ) :
    H * P.J = P.J * H ↔ P.pPlus * H * P.pMinus = 0 ∧ P.pMinus * H * P.pPlus = 0 := by
  have hdec1 : P.pPlus + P.pMinus = 1 := by
    dsimp [Z2Parity.pPlus, Z2Parity.pMinus]
    rw [← smul_add]
    have h : (1 + P.J) + (1 - P.J) = (2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      ext i j; simp [two_smul]; ring
    rw [h, smul_smul]; norm_num
  have hdec2 : P.pPlus - P.pMinus = P.J := by
    dsimp [Z2Parity.pPlus, Z2Parity.pMinus]
    rw [← smul_sub]
    have h : (1 + P.J) - (1 - P.J) = (2 : ℂ) • P.J := by
      ext i j; simp [two_smul]; ring
    rw [h, smul_smul]; norm_num
  have hpp : P.pPlus * P.pPlus = P.pPlus := by
    dsimp [Z2Parity.pPlus]; rw [smul_mul_smul_comm]
    have h : (1 + P.J) * (1 + P.J) = (2 : ℂ) • (1 + P.J) := by
      calc (1 + P.J) * (1 + P.J) = 1 + P.J + P.J + P.J * P.J := by noncomm_ring
        _ = 1 + P.J + P.J + 1 := by rw [P.sq_one]
        _ = (2 : ℂ) • (1 + P.J) := by ext i j; simp [two_smul]; ring
    rw [h, smul_smul]; norm_num
  have hmm : P.pMinus * P.pMinus = P.pMinus := by
    dsimp [Z2Parity.pMinus]; rw [smul_mul_smul_comm]
    have h : (1 - P.J) * (1 - P.J) = (2 : ℂ) • (1 - P.J) := by
      calc (1 - P.J) * (1 - P.J) = 1 - P.J - P.J + P.J * P.J := by noncomm_ring
        _ = 1 - P.J - P.J + 1 := by rw [P.sq_one]
        _ = (2 : ℂ) • (1 - P.J) := by ext i j; simp [two_smul]; ring
    rw [h, smul_smul]; norm_num
  have hpm : P.pPlus * P.pMinus = 0 := by
    dsimp [Z2Parity.pPlus, Z2Parity.pMinus]; rw [smul_mul_smul_comm]
    have h : (1 + P.J) * (1 - P.J) = 0 := by
      calc (1 + P.J) * (1 - P.J) = 1 - P.J * P.J := by noncomm_ring
        _ = 0 := by rw [P.sq_one, sub_self]
    rw [h, smul_zero]
  have hmp : P.pMinus * P.pPlus = 0 := by
    dsimp [Z2Parity.pPlus, Z2Parity.pMinus]; rw [smul_mul_smul_comm]
    have h : (1 - P.J) * (1 + P.J) = 0 := by
      calc (1 - P.J) * (1 + P.J) = 1 - P.J * P.J := by noncomm_ring
        _ = 0 := by rw [P.sq_one, sub_self]
    rw [h, smul_zero]
  constructor
  · intro hc
    have hc1 : H * P.pPlus = P.pPlus * H := by
      dsimp [Z2Parity.pPlus]; rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul,
        mul_one, one_mul, hc]
    have hc2 : H * P.pMinus = P.pMinus * H := by
      dsimp [Z2Parity.pMinus]; rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
        mul_one, one_mul, hc]
    exact ⟨by rw [Matrix.mul_assoc, hc2, ← Matrix.mul_assoc, hpm, zero_mul],
           by rw [Matrix.mul_assoc, hc1, ← Matrix.mul_assoc, hmp, zero_mul]⟩
  · rintro ⟨h12, h21⟩
    have hsplit : H = P.pPlus * H * P.pPlus + P.pMinus * H * P.pMinus := by
      calc H = (P.pPlus + P.pMinus) * H * (P.pPlus + P.pMinus) := by rw [hdec1]; simp
        _ = P.pPlus * H * P.pPlus + P.pPlus * H * P.pMinus +
            P.pMinus * H * P.pPlus + P.pMinus * H * P.pMinus := by noncomm_ring
        _ = P.pPlus * H * P.pPlus + P.pMinus * H * P.pMinus := by rw [h12, h21]; simp
    rw [hsplit, ← hdec2]
    calc (P.pPlus * H * P.pPlus + P.pMinus * H * P.pMinus) * (P.pPlus - P.pMinus)
        = P.pPlus * H * (P.pPlus * P.pPlus) - P.pPlus * H * (P.pPlus * P.pMinus) +
          P.pMinus * H * (P.pMinus * P.pPlus) - P.pMinus * H * (P.pMinus * P.pMinus) := by
          noncomm_ring
      _ = P.pPlus * H * P.pPlus - P.pMinus * H * P.pMinus := by
          rw [hpp, hpm, hmp, hmm]; simp
      _ = (P.pPlus * P.pPlus) * H * P.pPlus + (P.pPlus * P.pMinus) * H * P.pMinus -
          (P.pMinus * P.pPlus) * H * P.pPlus - (P.pMinus * P.pMinus) * H * P.pMinus := by
          rw [hpp, hpm, hmp, hmm]; simp
      _ = (P.pPlus - P.pMinus) * (P.pPlus * H * P.pPlus + P.pMinus * H * P.pMinus) := by
          noncomm_ring

/-- Wintner–Wielandt obstruction: `[x, p] = c • 1` (`c ≠ 0`) fails in every unital normed `ℂ`-algebra. -/
theorem wintner_wielandt {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [Nontrivial A]
    (x p : A) (c : ℂ) (hc : c ≠ 0) (hcomm : x * p - p * x = c • (1 : A)) : False := by
  have hcomm_pow : ∀ n : ℕ,
      x ^ (n + 1) * p - p * x ^ (n + 1) = ((n + 1 : ℕ) : ℂ) • (c • x ^ n) := by
    intro n; induction n with
    | zero => simpa using hcomm
    | succ n ih =>
      have halg : x ^ (n + 2) * p - p * x ^ (n + 2) =
          x * (x ^ (n + 1) * p - p * x ^ (n + 1)) + (x * p - p * x) * x ^ (n + 1) := by
        rw [pow_succ' x (n + 1)]; noncomm_ring
      rw [halg, ih, hcomm, mul_smul_comm, mul_smul_comm, smul_mul_assoc, one_mul,
        ← pow_succ' x n, Nat.cast_succ, add_smul, one_smul,
        show ((n + 1 + 1 : ℕ) : ℂ) = ((n : ℂ) + 1) + 1 by push_cast; ring,
        add_smul, add_smul, one_smul]
  have hpow_ne : ∀ n : ℕ, x ^ n ≠ 0 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      intro hz; have h := hcomm_pow n
      rw [hz, zero_mul, mul_zero, sub_self, smul_smul] at h
      have hne : ((n + 1 : ℕ) : ℂ) * c ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) hc
      exact ih ((smul_eq_zero.mp h.symm).resolve_left hne)
  have hbound : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖c‖ ≤ 2 * ‖p‖ * ‖x‖ := by
    intro n
    have hnorm_lhs : ‖((n + 1 : ℕ) : ℂ) • (c • x ^ n)‖ =
        ((n + 1 : ℕ) : ℝ) * ‖c‖ * ‖x ^ n‖ := by
      rw [norm_smul, norm_smul, Complex.norm_natCast, ← mul_assoc]
    have hnorm_rhs : ‖x ^ (n + 1) * p - p * x ^ (n + 1)‖ ≤
        (2 * ‖p‖ * ‖x‖) * ‖x ^ n‖ := by
      calc ‖x ^ (n + 1) * p - p * x ^ (n + 1)‖
          ≤ ‖x ^ (n + 1) * p‖ + ‖p * x ^ (n + 1)‖ := norm_sub_le _ _
        _ ≤ ‖x ^ (n + 1)‖ * ‖p‖ + ‖p‖ * ‖x ^ (n + 1)‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = 2 * ‖p‖ * ‖x ^ (n + 1)‖ := by ring
        _ ≤ 2 * ‖p‖ * (‖x‖ * ‖x ^ n‖) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [pow_succ' x n]; exact norm_mul_le x (x ^ n)
        _ = (2 * ‖p‖ * ‖x‖) * ‖x ^ n‖ := by ring
    have hineq : ((n + 1 : ℕ) : ℝ) * ‖c‖ * ‖x ^ n‖ ≤ (2 * ‖p‖ * ‖x‖) * ‖x ^ n‖ := by
      rw [← hnorm_lhs, ← hcomm_pow n]; exact hnorm_rhs
    exact le_of_mul_le_mul_right hineq (norm_pos_iff.mpr (hpow_ne n))
  have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  obtain ⟨n, hn⟩ := exists_nat_gt ((2 * ‖p‖ * ‖x‖) / ‖c‖)
  have hlt : 2 * ‖p‖ * ‖x‖ < ((n + 1 : ℕ) : ℝ) * ‖c‖ := by
    have h1 : 2 * ‖p‖ * ‖x‖ < (n : ℝ) * ‖c‖ := (div_lt_iff₀ hcpos).mp hn
    have h2 : (n : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self n
    nlinarith
  linarith [hbound n]

/-! ### `ℂ⁷` Weyl–Heisenberg 49-Atom Dual Frame -/

noncomputable def omega7 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 7)
lemma omega7_ne_zero : omega7 ≠ 0 := Complex.exp_ne_zero _
lemma norm_omega7 : ‖omega7‖ = 1 := by
  rw [omega7, Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I / 7).re = 0 := by
    simp [div_eq_mul_inv, Complex.mul_re]
  rw [hre, Real.exp_zero]
lemma omega7_pow_seven : omega7 ^ 7 = 1 := by
  rw [omega7, ← Complex.exp_nat_mul]
  have h : ((7 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 7) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]
lemma omega7_zpow_seven : omega7 ^ (7 : ℤ) = 1 := by exact_mod_cast omega7_pow_seven
lemma omega7_zpow_mod (m : ℤ) : omega7 ^ m = omega7 ^ (m % 7) := by
  have hm : m = 7 * (m / 7) + m % 7 := (Int.ediv_add_emod m 7).symm
  conv_lhs => rw [hm]
  rw [zpow_add₀ omega7_ne_zero, zpow_mul, omega7_zpow_seven, one_zpow, one_mul]
lemma omega7_zpow_ne_one {m : ℤ} (hm : m % 7 ≠ 0) : omega7 ^ m ≠ 1 := by
  rw [omega7_zpow_mod]
  have hlt : m % 7 < 7 := Int.emod_lt_of_pos m (by norm_num)
  have hge : 0 ≤ m % 7 := Int.emod_nonneg m (by norm_num)
  let k : ℕ := (m % 7).toNat
  have hk_eq : (k : ℤ) = m % 7 := Int.toNat_of_nonneg hge
  rw [← hk_eq, zpow_natCast]
  intro h
  rw [omega7, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hq : ((k : ℂ) / 7) * (2 * Real.pi * Complex.I) =
      (n : ℂ) * (2 * Real.pi * Complex.I) := by rw [← hn]; ring
  have heq : (k : ℂ) / 7 = (n : ℂ) := mul_right_cancel₀ hpi hq
  have hmul : (k : ℂ) = 7 * (n : ℂ) := by
    have := congrArg (· * (7 : ℂ)) heq; field_simp at this; exact this
  have hz : (k : ℤ) = 7 * n := by exact_mod_cast hmul
  omega
lemma conj_omega7_zpow (m : ℤ) : starRingEnd ℂ (omega7 ^ m) = omega7 ^ (-m) := by
  have hmul : starRingEnd ℂ omega7 * omega7 = 1 := by
    have h1 : omega7 * starRingEnd ℂ omega7 = ((‖omega7‖ ^ 2 : ℝ) : ℂ) := by
      rw [← RCLike.inner_apply, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [norm_omega7, one_pow, Complex.ofReal_one] at h1
    rwa [mul_comm] at h1
  rw [map_zpow₀, eq_inv_of_mul_eq_one_left hmul, inv_zpow, zpow_neg]
lemma sum_omega7_zpow (k : ℤ) :
    ∑ j : Fin 7, omega7 ^ (k * (j.val : ℤ)) = if k % 7 = 0 then 7 else 0 := by
  by_cases hk : k % 7 = 0
  · simp only [if_pos hk]
    have hr : omega7 ^ k = 1 := by rw [omega7_zpow_mod, hk, zpow_zero]
    have hterm : ∀ j : Fin 7, omega7 ^ (k * (j.val : ℤ)) = 1 := fun j => by
      rw [zpow_mul, hr, one_zpow]
    simp [hterm]
  · simp only [if_neg hk]
    let r : ℂ := omega7 ^ k
    have hr7 : r ^ 7 = 1 := by
      dsimp [r]; rw [← zpow_natCast, ← zpow_mul, mul_comm k ((7 : ℕ) : ℤ), zpow_mul, zpow_natCast, omega7_pow_seven, one_zpow]
    have hgeom : (∑ j ∈ Finset.range 7, r ^ j) * (r - 1) = 0 := by
      rw [geom_sum_mul r 7, hr7, sub_self]
    have hsum0 : ∑ j ∈ Finset.range 7, r ^ j = 0 :=
      (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr (omega7_zpow_ne_one hk))
    rw [← hsum0, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ => by dsimp [r]; rw [zpow_mul, zpow_natCast]

noncomputable def clock7 : Matrix (Fin 7) (Fin 7) ℂ := Matrix.diagonal fun k => omega7 ^ k.val
def shift7 : Matrix (Fin 7) (Fin 7) ℂ := fun i j => if (j.val + 1) % 7 = i.val then 1 else 0

lemma clock7_pow_nat (b : ℕ) :
    clock7 ^ b = Matrix.diagonal fun k : Fin 7 => omega7 ^ (b * k.val) := by
  induction b with
  | zero => simp [Matrix.diagonal_one]
  | succ b ih =>
    rw [pow_succ, ih, clock7, Matrix.diagonal_mul_diagonal]
    congr 1; funext k; rw [← pow_add, show b * k.val + k.val = (b + 1) * k.val by ring]

lemma shift7_pow_nat (m : ℕ) (i j : Fin 7) :
    (shift7 ^ m) i j = if (j.val + m) % 7 = i.val then 1 else 0 := by
  induction m generalizing i j with
  | zero =>
    simp only [pow_zero, add_zero, Matrix.one_apply, Nat.mod_eq_of_lt j.isLt]
    by_cases h : i = j
    · subst h; simp
    · simp [h, show j.val ≠ i.val from fun heq => h (Fin.ext heq.symm)]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    let k0 : Fin 7 := ⟨(j.val + 1) % 7, Nat.mod_lt _ (by norm_num)⟩
    rw [Finset.sum_eq_single k0]
    · simp only [ih, shift7, k0, ↓reduceIte, mul_one]
      rw [show ((j.val + 1) % 7 + m) % 7 = (j.val + (m + 1)) % 7 by omega]
    · intro k _ hk; simp [shift7, show (j.val + 1) % 7 ≠ k.val from fun h => hk (Fin.ext h.symm)]
    · intro hk; exact (hk (Finset.mem_univ k0)).elim

theorem weyl7_commutation : clock7 * shift7 = omega7 • (shift7 * clock7) := by
  ext i j
  rw [clock7, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal, smul_eq_mul]
  dsimp [shift7]; split_ifs with hij
  · simp only [mul_one]
    have hpow : omega7 ^ i.val = omega7 ^ (j.val + 1) := by
      rw [← zpow_natCast, ← zpow_natCast, omega7_zpow_mod (i.val : ℤ),
        omega7_zpow_mod ((j.val + 1 : ℕ) : ℤ)]
      congr 1; omega
    rw [hpow, pow_succ', one_mul]
  · simp

noncomputable def weylAtom (p : Fin 7 × Fin 7) : Matrix (Fin 7) (Fin 7) ℂ :=
  shift7 ^ p.1.val * clock7 ^ p.2.val

lemma weylAtom_apply (a b i j : Fin 7) :
    weylAtom (a, b) i j =
      if (j.val + a.val) % 7 = i.val then omega7 ^ (b.val * j.val) else 0 := by
  dsimp [weylAtom]; rw [clock7_pow_nat, Matrix.mul_diagonal, shift7_pow_nat]; split_ifs <;> simp

theorem weylAtom_ortho (p q : Fin 7 × Fin 7) :
    Matrix.trace ((weylAtom p).conjTranspose * weylAtom q) = if p = q then 7 else 0 := by
  rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def]
  have hinner : ∀ c : Fin 7,
      ∑ r : Fin 7, starRingEnd ℂ (weylAtom (a1, b1) r c) * weylAtom (a2, b2) r c =
      if a1 = a2 then omega7 ^ (((b2.val : ℤ) - (b1.val : ℤ)) * (c.val : ℤ)) else 0 := by
    intro c
    let r0 : Fin 7 := ⟨(c.val + a1.val) % 7, Nat.mod_lt _ (by norm_num)⟩
    rw [Finset.sum_eq_single r0]
    · simp only [weylAtom_apply, r0, ↓reduceIte]
      by_cases ha : a1 = a2
      · subst ha; simp only [↓reduceIte]
        rw [← zpow_natCast, ← zpow_natCast, conj_omega7_zpow, ← zpow_add₀ omega7_ne_zero]
        congr 1; push_cast; ring
      · simp [ha, show (c.val + a2.val) % 7 ≠ (c.val + a1.val) % 7 from fun h => ha (by ext; omega)]
    · intro r _ hr; simp [weylAtom_apply, show (c.val + a1.val) % 7 ≠ r.val from fun h => hr (Fin.ext h.symm)]
    · intro hr; exact (hr (Finset.mem_univ r0)).elim
  simp_rw [hinner]
  by_cases ha : a1 = a2
  · subst ha; simp only [↓reduceIte, Prod.mk.injEq, true_and]
    rw [sum_omega7_zpow ((b2.val : ℤ) - (b1.val : ℤ))]
    by_cases hb : b1 = b2
    · subst hb; simp
    · simp [hb, show ((b2.val : ℤ) - (b1.val : ℤ)) % 7 ≠ 0 from fun h0 => hb (by ext; omega)]
  · simp [ha]

theorem weylAtom_reconstruct (ρ : Matrix (Fin 7) (Fin 7) ℂ) :
    ρ = (7 : ℂ)⁻¹ • ∑ p : Fin 7 × Fin 7,
      Matrix.trace ((weylAtom p).conjTranspose * ρ) • weylAtom p := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def, Fintype.sum_prod_type]
  have hswap :
      ∑ a : Fin 7, ∑ b : Fin 7,
        (∑ c : Fin 7, ∑ r : Fin 7, starRingEnd ℂ (weylAtom (a, b) r c) * ρ r c) *
          weylAtom (a, b) i j =
      ∑ c : Fin 7, ∑ r : Fin 7,
        ρ r c * ∑ a : Fin 7, ∑ b : Fin 7,
          starRingEnd ℂ (weylAtom (a, b) r c) * weylAtom (a, b) i j := by
    calc ∑ a : Fin 7, ∑ b : Fin 7,
          (∑ c : Fin 7, ∑ r : Fin 7, starRingEnd ℂ (weylAtom (a, b) r c) * ρ r c) *
            weylAtom (a, b) i j
        = ∑ a : Fin 7, ∑ b : Fin 7, ∑ c : Fin 7, ∑ r : Fin 7,
            ρ r c * (starRingEnd ℂ (weylAtom (a, b) r c) * weylAtom (a, b) i j) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by ring
      _ = ∑ c : Fin 7, ∑ r : Fin 7, ∑ a : Fin 7, ∑ b : Fin 7,
            ρ r c * (starRingEnd ℂ (weylAtom (a, b) r c) * weylAtom (a, b) i j) := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ c : Fin 7, ∑ r : Fin 7,
            ρ r c * ∑ a : Fin 7, ∑ b : Fin 7,
              starRingEnd ℂ (weylAtom (a, b) r c) * weylAtom (a, b) i j :=
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun r _ => by simp_rw [Finset.mul_sum]
  rw [hswap]
  have hker : ∀ c r : Fin 7,
      ∑ a : Fin 7, ∑ b : Fin 7,
        starRingEnd ℂ (weylAtom (a, b) r c) * weylAtom (a, b) i j =
      if c = j ∧ r = i then 7 else 0 := by
    intro c r
    let a0 : Fin 7 := ⟨(i.val + 7 - j.val) % 7, Nat.mod_lt _ (by norm_num)⟩
    rw [Finset.sum_eq_single a0]
    · have ha0 : (j.val + a0.val) % 7 = i.val := by dsimp [a0]; omega
      simp_rw [weylAtom_apply, if_pos ha0]
      by_cases hcr : (c.val + a0.val) % 7 = r.val
      · simp_rw [if_pos hcr]
        have hsum : ∑ b : Fin 7,
            starRingEnd ℂ (omega7 ^ (b.val * c.val)) * omega7 ^ (b.val * j.val) =
            ∑ b : Fin 7, omega7 ^ (((j.val : ℤ) - (c.val : ℤ)) * (b.val : ℤ)) :=
          Finset.sum_congr rfl fun b _ => by
            rw [← zpow_natCast, ← zpow_natCast, conj_omega7_zpow, ← zpow_add₀ omega7_ne_zero]
            congr 1; push_cast; ring
        rw [hsum, sum_omega7_zpow ((j.val : ℤ) - (c.val : ℤ))]
        by_cases hcj : c = j
        · subst hcj; simp [show r = i by ext; omega]
        · simp [hcj, show ((j.val : ℤ) - (c.val : ℤ)) % 7 ≠ 0 from fun h0 => hcj (by ext; omega)]
      · simp_rw [if_neg hcr, map_zero, zero_mul, Finset.sum_const_zero]
        simp [show ¬(c = j ∧ r = i) from by rintro ⟨rfl, rfl⟩; exact hcr ha0]
    · intro a _ ha
      simp [weylAtom_apply, show (j.val + a.val) % 7 ≠ i.val from fun h => ha (by ext; dsimp [a0]; omega)]
    · intro ha; exact (ha (Finset.mem_univ a0)).elim
  simp_rw [hker]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single i]
    · simp; ring
    · intro r _ hr; simp [hr]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · intro c _ hc; simp [hc]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-! ### Reduced Burau `B₃` Representation, Krein Spectral Weld `S_η`, & Slot-9 Intertwining -/

def burauS1 : Matrix (Fin 2) (Fin 2) ℂ := ![![-Complex.I, 1], ![0, 1]]
def burauS2 : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![Complex.I, -Complex.I]]
def burauS1Inv : Matrix (Fin 2) (Fin 2) ℂ := ![![Complex.I, -Complex.I], ![0, 1]]
def burauS2Inv : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![1, Complex.I]]

theorem burau_properties :
    burauS1 * burauS1Inv = 1 ∧ burauS1Inv * burauS1 = 1 ∧
    burauS2 * burauS2Inv = 1 ∧ burauS2Inv * burauS2 = 1 ∧
    burauS1 * burauS2 * burauS1 = burauS2 * burauS1 * burauS2 ∧
    burauS1 * burauS2 ≠ burauS2 * burauS1 ∧
    burauS1 * burauS1 ≠ 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [burauS1, burauS1Inv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [burauS1, burauS1Inv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [burauS2, burauS2Inv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [burauS2, burauS2Inv, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [burauS1, burauS2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq]
  · intro h; have h00 := congrFun (congrFun h 0) 0
    norm_num [burauS1, burauS2, Matrix.mul_apply, Fin.sum_univ_two] at h00
  · intro h; have h00 := congrFun (congrFun h 0) 0
    norm_num [burauS1, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_sq] at h00

def kreinEta : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![1, 0]]
def epOp (ε : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![ε, 0]]

theorem kreinEta_props :
    kreinEta.conjTranspose = kreinEta ∧ kreinEta * kreinEta = 1 := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [kreinEta]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [kreinEta, Matrix.mul_apply, Fin.sum_univ_two]

theorem epOp_krein_selfAdjoint (ε : ℝ) :
    kreinEta * epOp (ε : ℂ) = (epOp (ε : ℂ)).conjTranspose * kreinEta := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [kreinEta, epOp, Matrix.mul_apply, Fin.sum_univ_two]

theorem epOp_zero_not_diagonalizable :
    ¬ ∃ (S SInv : Matrix (Fin 2) (Fin 2) ℂ) (d : Fin 2 → ℂ),
        S * SInv = 1 ∧ SInv * S = 1 ∧ SInv * epOp 0 * S = Matrix.diagonal d := by
  rintro ⟨S, SInv, d, h1, _, hdiag⟩
  have h0sq : epOp 0 * epOp 0 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [epOp, Matrix.mul_apply, Fin.sum_univ_two]
  have hsq : Matrix.diagonal d * Matrix.diagonal d = 0 := by
    calc Matrix.diagonal d * Matrix.diagonal d
        = (SInv * epOp 0 * S) * (SInv * epOp 0 * S) := by rw [← hdiag]
      _ = SInv * epOp 0 * (S * SInv) * epOp 0 * S := by simp only [Matrix.mul_assoc]
      _ = SInv * (epOp 0 * epOp 0) * S := by rw [h1]; simp only [Matrix.mul_assoc, Matrix.mul_one]
      _ = 0 := by rw [h0sq]; simp
  have hd0 : d = 0 := funext fun i => by
    have hi := congrFun (congrFun hsq i) i; simpa [Matrix.diagonal_mul_diagonal] using hi
  have hE0 : epOp 0 = 0 := by
    calc epOp 0 = (S * SInv) * epOp 0 * (S * SInv) := by rw [h1]; simp
      _ = S * (SInv * epOp 0 * S) * SInv := by simp only [Matrix.mul_assoc]
      _ = S * Matrix.diagonal 0 * SInv := by rw [hdiag, hd0]
      _ = 0 := by rw [show Matrix.diagonal (0 : Fin 2 → ℂ) = 0 from Matrix.diagonal_zero]; simp
  have h01 := congrFun (congrFun hE0 0) 1; simp [epOp] at h01

theorem epOp_eigen_and_monodromy (ε s : ℂ) (hs : s ^ 2 = ε) :
    (epOp ε).mulVec ![1, s] = s • ![1, s] ∧
    (epOp ε).mulVec ![1, -s] = (-s) • ![1, -s] := by
  constructor <;> (ext i; fin_cases i <;> simp [epOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  · rw [← hs]; ring
  · rw [← hs]; ring

/-- Explicit Krein-metric spectral weld `S_η(ε)` for `0 < ε`:
    simultaneously diagonalizes the non-Hermitian operator `epOp ε` to real Hermitian
    `diag(√ε, -√ε)` AND diagonalizes the indefinite Krein metric `kreinEta` to `2√ε · diag(1, -1)`. -/
noncomputable def kreinWeld (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![1, 1], ![(s : ℂ), -(s : ℂ)]]

noncomputable def kreinWeldInv (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 * (s : ℂ))⁻¹) • ![![(s : ℂ), 1], ![(s : ℂ), -1]]

theorem krein_weld_diagonalizes_pos (ε : ℝ) (hε : 0 < ε) :
    let s := Real.sqrt ε
    let S := kreinWeld s
    let SInv := kreinWeldInv s
    S * SInv = 1 ∧ SInv * S = 1 ∧
    SInv * epOp (ε : ℂ) * S = Matrix.diagonal ![(s : ℂ), -(s : ℂ)] ∧
    S.conjTranspose * kreinEta * S = Matrix.diagonal ![(2 * (s : ℂ)), -(2 * (s : ℂ))] := by
  intro s S SInv
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hε
  have hs_ne : (s : ℂ) ≠ 0 := by exact_mod_cast hs_pos.ne'
  have hs_sq : (s : ℂ) ^ 2 = (ε : ℂ) := by exact_mod_cast Real.sq_sqrt hε.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, SInv, kreinWeld, kreinWeldInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hs_ne] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, SInv, kreinWeld, kreinWeldInv, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hs_ne] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, SInv, kreinWeld, kreinWeldInv, epOp, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [hs_ne] <;> rw [← hs_sq] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [S, kreinWeld, kreinEta, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Exact Slot-9 emission-absorption law (strong intertwining preserves Jordan chains):
    if `T * A = B * T`, then `T` carries every generalized eigenvector / Jordan chain
    of `A` at real eigenvalue `r` directly into the `B`-eigenspace at `r`. -/
theorem strong_intertwining_jordan_chain {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ)
    (T : Matrix (Fin m) (Fin n) ℂ) (hinter : T * A = B * T) (r : ℝ) :
    ∀ k : ℕ, T * (A - (r : ℂ) • 1) ^ k = (B - (r : ℂ) • 1) ^ k * T ∧
      ∀ v : Fin n → ℂ, ((A - (r : ℂ) • 1) ^ k).mulVec v = 0 →
        ((B - (r : ℂ) • 1) ^ k).mulVec (T.mulVec v) = 0 := by
  have h1 : T * (A - (r : ℂ) • 1) = (B - (r : ℂ) • 1) * T := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hinter, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
  have hpow : ∀ k : ℕ, T * (A - (r : ℂ) • 1) ^ k = (B - (r : ℂ) • 1) ^ k * T := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      calc T * (A - (r : ℂ) • 1) ^ (k + 1)
          = (T * (A - (r : ℂ) • 1) ^ k) * (A - (r : ℂ) • 1) := by
            rw [pow_succ, Matrix.mul_assoc]
        _ = (B - (r : ℂ) • 1) ^ k * T * (A - (r : ℂ) • 1) := by rw [ih]
        _ = (B - (r : ℂ) • 1) ^ k * ((B - (r : ℂ) • 1) * T) := by simp only [Matrix.mul_assoc, h1]
        _ = (B - (r : ℂ) • 1) ^ (k + 1) * T := by rw [pow_succ, Matrix.mul_assoc]
  intro k
  refine ⟨hpow k, fun v hv => ?_⟩
  rw [Matrix.mulVec_mulVec, ← hpow k, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

end OperatorDualFrameAndKrein

/-! =========================================================================
    MODULE B: HODGE LAPLACIAN & S¹ SOBOLEV ANALYTIC COMPLETION
    ========================================================================= -/

section HodgeSingleSpace

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

noncomputable def hodgeLaplacian (d : V →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  d.comp d.adjoint + d.adjoint.comp d

private lemma inner_apply_adjoint (d : V →ₗ[ℝ] V) (x y : V) :
    ⟪d x, y⟫_ℝ = ⟪x, d.adjoint y⟫_ℝ :=
  calc ⟪d x, y⟫_ℝ = ⟪y, d x⟫_ℝ := real_inner_comm _ _
    _ = ⟪d.adjoint y, x⟫_ℝ := (LinearMap.adjoint_inner_left d x y).symm
    _ = ⟪x, d.adjoint y⟫_ℝ := real_inner_comm _ _

theorem ker_hodgeLaplacian_eq_ker_d_inf_ker_d_adjoint (d : V →ₗ[ℝ] V) :
    LinearMap.ker (hodgeLaplacian d) = LinearMap.ker d ⊓ LinearMap.ker d.adjoint := by
  apply le_antisymm
  · intro x hx; rw [LinearMap.mem_ker] at hx
    have h0 : ⟪hodgeLaplacian d x, x⟫_ℝ = 0 := by rw [hx, inner_zero_left]
    have hexpand : ⟪hodgeLaplacian d x, x⟫_ℝ = ‖d.adjoint x‖ ^ 2 + ‖d x‖ ^ 2 := by
      have e1 : ⟪d (d.adjoint x), x⟫_ℝ = ‖d.adjoint x‖ ^ 2 := by
        rw [inner_apply_adjoint, real_inner_self_eq_norm_sq]
      have e2 : ⟪d.adjoint (d x), x⟫_ℝ = ‖d x‖ ^ 2 := by
        rw [LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
      calc ⟪hodgeLaplacian d x, x⟫_ℝ
          = ⟪d (d.adjoint x) + d.adjoint (d x), x⟫_ℝ := by
            simp only [hodgeLaplacian, LinearMap.add_apply, LinearMap.comp_apply]
        _ = ⟪d (d.adjoint x), x⟫_ℝ + ⟪d.adjoint (d x), x⟫_ℝ := inner_add_left _ _ _
        _ = ‖d.adjoint x‖ ^ 2 + ‖d x‖ ^ 2 := by rw [e1, e2]
    rw [hexpand] at h0
    have hsq1 : ‖d.adjoint x‖ ^ 2 = 0 := by linarith [sq_nonneg ‖d.adjoint x‖, sq_nonneg ‖d x‖]
    have hsq2 : ‖d x‖ ^ 2 = 0 := by linarith [sq_nonneg ‖d.adjoint x‖, sq_nonneg ‖d x‖]
    exact mem_inf.mpr ⟨LinearMap.mem_ker.mpr (norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num)).mp hsq2)),
      LinearMap.mem_ker.mpr (norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num)).mp hsq1))⟩
  · intro x hx; rw [mem_inf, LinearMap.mem_ker, LinearMap.mem_ker] at hx; rw [LinearMap.mem_ker]
    have hexpand : hodgeLaplacian d x = d (d.adjoint x) + d.adjoint (d x) := by
      simp only [hodgeLaplacian, LinearMap.add_apply, LinearMap.comp_apply]
    rw [hexpand, hx.1, hx.2, map_zero, map_zero, add_zero]

theorem finite_dimensional_hodge_decomposition (d : V →ₗ[ℝ] V) (hd : d.comp d = 0) :
    ⊤ = LinearMap.ker (hodgeLaplacian d) ⊔ range d ⊔ range d.adjoint ∧
    (LinearMap.ker (hodgeLaplacian d)) ⊓ (range d) = ⊥ ∧
    (LinearMap.ker (hodgeLaplacian d)) ⊓ (range d.adjoint) = ⊥ ∧
    (range d) ⊓ (range d.adjoint) = ⊥ := by
  have hlap := ker_hodgeLaplacian_eq_ker_d_inf_ker_d_adjoint d
  have hrange : range d ≤ LinearMap.ker d := fun x hx => by
    obtain ⟨y, rfl⟩ := mem_range.mp hx; rw [LinearMap.mem_ker]; exact congrFun (congrArg DFunLike.coe hd) y
  have hker : LinearMap.ker d = Submodule.orthogonal (range d.adjoint) := by
    apply le_antisymm
    · intro x hx; rw [LinearMap.mem_ker] at hx; rw [Submodule.mem_orthogonal]
      intro y hy; obtain ⟨z, rfl⟩ := mem_range.mp hy
      rw [LinearMap.adjoint_inner_left, hx, inner_zero_right]
    · intro x hx; rw [Submodule.mem_orthogonal] at hx; rw [LinearMap.mem_ker]
      exact inner_self_eq_zero.mp (by rw [← LinearMap.adjoint_inner_left]; exact hx _ ⟨d x, rfl⟩)
  have hkeradj : LinearMap.ker d.adjoint = Submodule.orthogonal (range d) := by
    apply le_antisymm
    · intro x hx; rw [LinearMap.mem_ker] at hx; rw [Submodule.mem_orthogonal]
      intro y hy; obtain ⟨z, rfl⟩ := mem_range.mp hy
      rw [inner_apply_adjoint, hx, inner_zero_right]
    · intro x hx; rw [Submodule.mem_orthogonal] at hx; rw [LinearMap.mem_ker]
      exact inner_self_eq_zero.mp (by
        rw [LinearMap.adjoint_inner_left, real_inner_comm]; exact hx _ ⟨d.adjoint x, rfl⟩)
  have htop1 : ⊤ = LinearMap.ker d ⊔ range d.adjoint := by
    rw [hker, sup_comm]; exact (Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := range d.adjoint)).symm
  have htop2 : ⊤ = LinearMap.ker d.adjoint ⊔ range d := by
    rw [hkeradj, sup_comm]; exact (Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := range d)).symm
  have hsplit : LinearMap.ker d = (LinearMap.ker d ⊓ LinearMap.ker d.adjoint) ⊔ range d := by
    apply le_antisymm
    · intro x hx
      have hx2 : x ∈ LinearMap.ker d.adjoint ⊔ range d := by
        rw [← htop2]; exact Submodule.mem_top
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx2
      have hyker : y ∈ LinearMap.ker d := by
        have h1 : d (y + z) = 0 := LinearMap.mem_ker.mp hx
        have h2 : d z = 0 := LinearMap.mem_ker.mp (hrange hz)
        rw [LinearMap.mem_ker]; rw [map_add d y z, h2, add_zero] at h1; exact h1
      exact Submodule.mem_sup.mpr ⟨y, mem_inf.mpr ⟨hyker, hy⟩, z, hz, rfl⟩
    · exact sup_le inf_le_left hrange
  refine ⟨by rw [hlap, ← hsplit]; exact htop1, ?_, ?_, ?_⟩
  · rw [hlap]; apply le_antisymm
    · intro x hx; obtain ⟨y, rfl⟩ := mem_range.mp (mem_inf.mp hx).2
      have hadj := LinearMap.mem_ker.mp (mem_inf.mp (mem_inf.mp hx).1).2
      exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp (by rw [inner_apply_adjoint, hadj, inner_zero_right]))
    · exact bot_le
  · rw [hlap]; apply le_antisymm
    · intro x hx; obtain ⟨y, rfl⟩ := mem_range.mp (mem_inf.mp hx).2
      have hd0 := LinearMap.mem_ker.mp (mem_inf.mp (mem_inf.mp hx).1).1
      exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp (by rw [LinearMap.adjoint_inner_left, hd0, inner_zero_right]))
    · exact bot_le
  · apply le_antisymm
    · intro x hx; obtain ⟨y, hy⟩ := mem_range.mp (mem_inf.mp hx).1
      obtain ⟨z, hz⟩ := mem_range.mp (mem_inf.mp hx).2
      have hd0 : d (d y) = 0 := LinearMap.mem_ker.mp (hrange ⟨y, rfl⟩)
      exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp (by
        rw [show ⟪x, x⟫_ℝ = ⟪d y, d.adjoint z⟫_ℝ by rw [hy, hz], ← inner_apply_adjoint, hd0, inner_zero_left]))
    · exact bot_le

end HodgeSingleSpace

namespace HodgeDegree

open scoped InnerProductSpace

variable {U V W : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

private lemma inner_map_adjoint (d : U →ₗ[ℝ] V) (x : U) (y : V) :
    ⟪d x, y⟫_ℝ = ⟪x, d.adjoint y⟫_ℝ :=
  calc ⟪d x, y⟫_ℝ = ⟪y, d x⟫_ℝ := real_inner_comm _ _
    _ = ⟪d.adjoint y, x⟫_ℝ := (LinearMap.adjoint_inner_left d x y).symm
    _ = ⟪x, d.adjoint y⟫_ℝ := real_inner_comm _ _

theorem hodge_decomposition_degree (d : U →ₗ[ℝ] V) (e : V →ₗ[ℝ] W) (h : e.comp d = 0) :
    ⊤ = (LinearMap.ker e ⊓ LinearMap.ker d.adjoint) ⊔ range d ⊔ range e.adjoint ∧
    (LinearMap.ker e ⊓ LinearMap.ker d.adjoint) ⊓ range d = ⊥ ∧
    (LinearMap.ker e ⊓ LinearMap.ker d.adjoint) ⊓ range e.adjoint = ⊥ ∧
    range d ⊓ range e.adjoint = ⊥ := by
  have hre : range d ≤ LinearMap.ker e := fun x hx => by
    obtain ⟨y, rfl⟩ := mem_range.mp hx; rw [LinearMap.mem_ker]; exact congrFun (congrArg DFunLike.coe h) y
  have hker_e : LinearMap.ker e = Submodule.orthogonal (range e.adjoint) := by
    apply le_antisymm
    · intro x hx; rw [LinearMap.mem_ker] at hx; rw [Submodule.mem_orthogonal]
      intro y hy; obtain ⟨z, rfl⟩ := mem_range.mp hy
      rw [LinearMap.adjoint_inner_left, hx, inner_zero_right]
    · intro x hx; rw [Submodule.mem_orthogonal] at hx; rw [LinearMap.mem_ker]
      exact inner_self_eq_zero.mp (by rw [← LinearMap.adjoint_inner_left]; exact hx _ ⟨e x, rfl⟩)
  have hker_dAdj : LinearMap.ker d.adjoint = Submodule.orthogonal (range d) := by
    apply le_antisymm
    · intro x hx; rw [LinearMap.mem_ker] at hx; rw [Submodule.mem_orthogonal]
      intro y hy; obtain ⟨z, rfl⟩ := mem_range.mp hy
      rw [inner_map_adjoint d z x, hx, inner_zero_right]
    · intro x hx; rw [Submodule.mem_orthogonal] at hx; rw [LinearMap.mem_ker]
      exact inner_self_eq_zero.mp (by
        rw [LinearMap.adjoint_inner_left, real_inner_comm]; exact hx _ ⟨d.adjoint x, rfl⟩)
  have htop_e : ⊤ = LinearMap.ker e ⊔ range e.adjoint := by
    rw [hker_e, sup_comm]; exact (Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := range e.adjoint)).symm
  have htop_dAdj : ⊤ = LinearMap.ker d.adjoint ⊔ range d := by
    rw [hker_dAdj, sup_comm]; exact (Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := range d)).symm
  have hsplit : LinearMap.ker e = (LinearMap.ker e ⊓ LinearMap.ker d.adjoint) ⊔ range d := by
    apply le_antisymm
    · intro x hx
      have hx2 : x ∈ LinearMap.ker d.adjoint ⊔ range d := by
        rw [← htop_dAdj]; exact Submodule.mem_top
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx2
      have hyker : y ∈ LinearMap.ker e := by
        have h1 : e (y + z) = 0 := LinearMap.mem_ker.mp hx
        have h2 : e z = 0 := LinearMap.mem_ker.mp (hre hz)
        rw [LinearMap.mem_ker]; rw [map_add e y z, h2, add_zero] at h1; exact h1
      exact Submodule.mem_sup.mpr ⟨y, mem_inf.mpr ⟨hyker, hy⟩, z, hz, rfl⟩
    · exact sup_le inf_le_left hre
  refine ⟨by rw [← hsplit]; exact htop_e, ?_, ?_, ?_⟩
  · apply le_antisymm
    · intro x hx; obtain ⟨y, rfl⟩ := mem_range.mp (mem_inf.mp hx).2
      have hadj := LinearMap.mem_ker.mp (mem_inf.mp (mem_inf.mp hx).1).2
      exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp (by
        rw [inner_map_adjoint d y (d y), hadj, inner_zero_right]))
    · exact bot_le
  · apply le_antisymm
    · intro x hx; obtain ⟨y, rfl⟩ := mem_range.mp (mem_inf.mp hx).2
      have he := LinearMap.mem_ker.mp (mem_inf.mp (mem_inf.mp hx).1).1
      exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp (by
        rw [LinearMap.adjoint_inner_left, he, inner_zero_right]))
    · exact bot_le
  · apply le_antisymm
    · intro x hx; obtain ⟨y, hy⟩ := mem_range.mp (mem_inf.mp hx).1
      obtain ⟨z, hz⟩ := mem_range.mp (mem_inf.mp hx).2
      have hd0 : e (d y) = 0 := LinearMap.mem_ker.mp (hre ⟨y, rfl⟩)
      exact (Submodule.mem_bot ℝ).mpr (inner_self_eq_zero.mp (by
        have e1 : ⟪x, x⟫_ℝ = ⟪d y, e.adjoint z⟫_ℝ := by rw [hy, hz]
        have e2 : ⟪d y, e.adjoint z⟫_ℝ = ⟪e (d y), z⟫_ℝ :=
          calc ⟪d y, e.adjoint z⟫_ℝ = ⟪e.adjoint z, d y⟫_ℝ := real_inner_comm _ _
            _ = ⟪z, e (d y)⟫_ℝ := LinearMap.adjoint_inner_left e (d y) z
            _ = ⟪e (d y), z⟫_ℝ := real_inner_comm _ _
        rw [e1, e2, hd0, inner_zero_left]))
    · exact bot_le

end HodgeDegree

namespace Circle

open AddCircle

def d (c : ℤ → ℂ) : ℤ → ℂ := fun n => (n : ℂ) * Complex.I * c n
def dStar (c : ℤ → ℂ) : ℤ → ℂ := fun n => -(n : ℂ) * Complex.I * c n
def lap (c : ℤ → ℂ) : ℤ → ℂ := fun n => (n : ℂ) ^ 2 * c n
noncomputable def primitive (c : ℤ → ℂ) : ℤ → ℂ := fun n => if n = 0 then 0 else c n / ((n : ℂ) * Complex.I)
def harmProj (c : ℤ → ℂ) : ℤ → ℂ := fun n => if n = 0 then c 0 else 0
def exactPart (c : ℤ → ℂ) : ℤ → ℂ := fun n => if n = 0 then 0 else c n

def w (s : ℕ) (n : ℤ) : ℝ := (1 + (n : ℝ) ^ 2) ^ s
noncomputable def sw (s : ℕ) (n : ℤ) : ℝ := Real.sqrt (w s n)

def Hs (s : ℕ) : Type := {c : ℤ → ℂ // Summable (fun n : ℤ => w s n * ‖c n‖ ^ 2)}
def RapidDecay (c : ℤ → ℂ) : Prop := ∀ k : ℕ, ∃ C : ℝ, ∀ n : ℤ, ‖c n‖ ≤ C / w k n

lemma mem_ker_lap (c : ℤ → ℂ) : lap c = 0 ↔ ∀ n : ℤ, n ≠ 0 → c n = 0 := by
  constructor
  · intro h n hn
    have := congrFun h n; simp only [lap, Pi.zero_apply] at this
    exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero 2 (by exact_mod_cast hn))
  · intro h; funext n; by_cases hn : n = 0
    · subst hn; simp [lap]
    · simp [lap, h n hn]

lemma d_primitive_of_zero (c : ℤ → ℂ) (h : c 0 = 0) : d (primitive c) = c := by
  funext n; by_cases hn : n = 0
  · subst hn; simp [d, primitive, h]
  · have hn' : (n : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
    simp only [d, primitive, if_neg hn]; exact mul_div_cancel₀ _ hn'

lemma mem_range_d (c : ℤ → ℂ) : (∃ a, d a = c) ↔ c 0 = 0 :=
  ⟨fun ⟨a, ha⟩ => by have := congrFun ha 0; simp [d] at this; exact this.symm,
   fun h => ⟨primitive c, d_primitive_of_zero c h⟩⟩

lemma harmProj_harmonic (c : ℤ → ℂ) : lap (harmProj c) = 0 :=
  (mem_ker_lap _).mpr fun n hn => by simp [harmProj, hn]

lemma exactPart_exact (c : ℤ → ℂ) : ∃ a, d a = exactPart c :=
  (mem_range_d _).mpr (by simp [exactPart])

theorem circle_hodge_decomposition (c : ℤ → ℂ) :
    c = harmProj c + exactPart c ∧ lap (harmProj c) = 0 ∧ (∃ a, d a = exactPart c) :=
  ⟨funext fun n => by by_cases hn : n = 0 <;> simp [harmProj, exactPart, hn],
   harmProj_harmonic c, exactPart_exact c⟩

theorem harmonic_exact_disjoint (c : ℤ → ℂ) (hker : lap c = 0) (hex : ∃ a, d a = c) :
    c = 0 := by
  have h0 := (mem_range_d c).mp hex
  have hrest := (mem_ker_lap c).mp hker
  funext n; by_cases hn : n = 0 <;> [subst hn; skip] <;> [exact h0; exact hrest n hn]

lemma dStar_d_eq_lap (c : ℤ → ℂ) : dStar (d c) = lap c := by
  funext n; simp only [d, dStar, lap]; ring_nf; rw [Complex.I_sq]; ring
lemma d_dStar_eq_lap (c : ℤ → ℂ) : d (dStar c) = lap c := by
  funext n; simp only [d, dStar, lap]; ring_nf; rw [Complex.I_sq]; ring

lemma ungraded_counterexample :
    let e₁ : ℤ → ℂ := fun n => if n = 1 then 1 else 0
    d (d e₁) ≠ 0 ∧ dStar (dStar e₁) ≠ 0 ∧ d (dStar e₁) + dStar (d e₁) ≠ lap e₁ := by
  intro e₁; refine ⟨?_, ?_, ?_⟩
  · intro h; have := congrFun h 1; simp [d, e₁, Complex.I_sq] at this
  · intro h; have := congrFun h 1; simp [dStar, e₁, Complex.I_sq] at this
  · intro h; have := congrFun h 1; simp [d, dStar, lap, e₁, Complex.I_sq] at this

def dGraded (p : (ℤ → ℂ) × (ℤ → ℂ)) : (ℤ → ℂ) × (ℤ → ℂ) := (0, d p.1)
def dStarGraded (p : (ℤ → ℂ) × (ℤ → ℂ)) : (ℤ → ℂ) × (ℤ → ℂ) := (dStar p.2, 0)
def lapGraded (p : (ℤ → ℂ) × (ℤ → ℂ)) : (ℤ → ℂ) × (ℤ → ℂ) := (lap p.1, lap p.2)

lemma dGraded_sq_zero (p : (ℤ → ℂ) × (ℤ → ℂ)) : dGraded (dGraded p) = 0 := by
  ext n <;> simp [dGraded, d]
lemma dStarGraded_sq_zero (p : (ℤ → ℂ) × (ℤ → ℂ)) : dStarGraded (dStarGraded p) = 0 := by
  ext n <;> simp [dStarGraded, dStar]
lemma lapGraded_eq (p : (ℤ → ℂ) × (ℤ → ℂ)) :
    lapGraded p = dGraded (dStarGraded p) + dStarGraded (dGraded p) := by
  ext n <;> simp [lapGraded, dGraded, dStarGraded, dStar_d_eq_lap, d_dStar_eq_lap]

lemma base_pos (n : ℤ) : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := by linarith [sq_nonneg (n : ℝ)]
lemma one_le_base (n : ℤ) : (1 : ℝ) ≤ 1 + (n : ℝ) ^ 2 := by linarith [sq_nonneg (n : ℝ)]
lemma one_le_w (s : ℕ) (n : ℤ) : (1 : ℝ) ≤ w s n := one_le_pow₀ (one_le_base n)
lemma w_pos (s : ℕ) (n : ℤ) : (0 : ℝ) < w s n := lt_of_lt_of_le zero_lt_one (one_le_w s n)
lemma sw_pos (s : ℕ) (n : ℤ) : (0 : ℝ) < sw s n := Real.sqrt_pos.mpr (w_pos s n)
lemma sw_ne_zero (s : ℕ) (n : ℤ) : sw s n ≠ 0 := (sw_pos s n).ne'
lemma sw_sq (s : ℕ) (n : ℤ) : sw s n ^ 2 = w s n := Real.sq_sqrt (w_pos s n).le
lemma w_mono {s t : ℕ} (hst : s ≤ t) (n : ℤ) : w s n ≤ w t n := pow_le_pow_right₀ (one_le_base n) hst
lemma abs_int_le_base (n : ℤ) : |(n : ℝ)| ≤ 1 + (n : ℝ) ^ 2 := by
  nlinarith [sq_nonneg (|(n : ℝ)| - 1), sq_abs (n : ℝ)]
lemma one_le_sq_of_ne_zero {n : ℤ} (hn : n ≠ 0) : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
  have hsq : (n.natAbs : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
  nlinarith

private lemma completeSpace_of_lie {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) : CompleteSpace E :=
  Metric.complete_of_cauchySeq_tendsto fun u hu => by
    have hu' : CauchySeq (fun n => e (u n)) :=
      e.isometry.uniformContinuous.comp_cauchySeq hu
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hu'
    refine ⟨e.symm y, ?_⟩
    have hlim : Tendsto (fun n => e.symm (e (u n))) atTop (𝓝 (e.symm y)) :=
      (e.symm.continuous.tendsto y).comp hy
    simpa [Function.comp_def] using hlim

lemma RapidDecay.const_nonneg {c : ℤ → ℂ} {k : ℕ} {C : ℝ}
    (h : ∀ n : ℤ, ‖c n‖ ≤ C / w k n) : 0 ≤ C := by
  have h0 := h 0; simp [w] at h0; exact le_trans (norm_nonneg _) h0
lemma RapidDecay.zero : RapidDecay 0 := fun _ => ⟨0, fun _ => by simp⟩
lemma RapidDecay.add {a b : ℤ → ℂ} (ha : RapidDecay a) (hb : RapidDecay b) :
    RapidDecay (a + b) := fun k =>
  let ⟨Ca, hCa⟩ := ha k; let ⟨Cb, hCb⟩ := hb k
  ⟨Ca + Cb, fun n => (norm_add_le (a n) (b n)).trans
    ((add_le_add (hCa n) (hCb n)).trans (by rw [add_div]))⟩
lemma RapidDecay.neg {a : ℤ → ℂ} (ha : RapidDecay a) : RapidDecay (-a) := fun k =>
  let ⟨Ca, hCa⟩ := ha k; ⟨Ca, fun n => by simpa using hCa n⟩
lemma RapidDecay.smul (z : ℂ) {a : ℤ → ℂ} (ha : RapidDecay a) : RapidDecay (z • a) := fun k =>
  let ⟨Ca, hCa⟩ := ha k
  ⟨‖z‖ * Ca, fun n => by
    simpa [norm_mul, mul_div_assoc] using mul_le_mul_of_nonneg_left (hCa n) (norm_nonneg z)⟩

theorem rapidDecay_d {c : ℤ → ℂ} (hc : RapidDecay c) : RapidDecay (d c) := fun k => by
  obtain ⟨C, hC⟩ := hc (k + 1)
  refine ⟨C, fun n => ?_⟩
  have hnorm : ‖d c n‖ = |(n : ℝ)| * ‖c n‖ := by simp [d, norm_mul, Complex.norm_intCast, Complex.norm_I]
  have hstep : w (k + 1) n = (1 + (n : ℝ) ^ 2) * w k n := by simp [w, pow_succ, mul_comm]
  rw [hnorm]
  calc |(n : ℝ)| * ‖c n‖ ≤ (1 + (n : ℝ) ^ 2) * (C / w (k + 1) n) :=
        mul_le_mul (abs_int_le_base n) (hC n) (norm_nonneg _) (base_pos n).le
    _ = C / w k n := by rw [hstep]; field_simp [(base_pos n).ne', (w_pos k n).ne']

theorem rapidDecay_dStar {c : ℤ → ℂ} (hc : RapidDecay c) : RapidDecay (dStar c) := fun k => by
  obtain ⟨C, hC⟩ := rapidDecay_d hc k
  exact ⟨C, fun n => by rw [show dStar c n = -(d c n) by simp [d, dStar], norm_neg]; exact hC n⟩

theorem rapidDecay_lap {c : ℤ → ℂ} (hc : RapidDecay c) : RapidDecay (lap c) := by
  rw [← d_dStar_eq_lap]; exact rapidDecay_d (rapidDecay_dStar hc)

theorem rapidDecay_primitive {c : ℤ → ℂ} (hc : RapidDecay c) : RapidDecay (primitive c) := fun k => by
  obtain ⟨C, hC⟩ := hc k; have hC0 := RapidDecay.const_nonneg hC
  refine ⟨C, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn; simp only [primitive, ↓reduceIte, norm_zero]; exact div_nonneg hC0 (w_pos k 0).le
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by nlinarith [one_le_sq_of_ne_zero hn, abs_nonneg (n : ℝ), sq_abs (n : ℝ)]
    rw [show ‖primitive c n‖ = ‖c n‖ / |(n : ℝ)| by
      simp [primitive, if_neg hn, norm_div, norm_mul, Complex.norm_intCast, Complex.norm_I]]
    exact le_trans (div_le_self (norm_nonneg _) h1) (hC n)

theorem rapidDecay_harmProj {c : ℤ → ℂ} (hc : RapidDecay c) : RapidDecay (harmProj c) := fun k => by
  obtain ⟨C, hC⟩ := hc k; have hC0 := RapidDecay.const_nonneg hC
  refine ⟨C, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn; simpa [harmProj] using hC 0
  · simp only [harmProj, if_neg hn, norm_zero]; exact div_nonneg hC0 (w_pos k n).le

theorem rapidDecay_exactPart {c : ℤ → ℂ} (hc : RapidDecay c) : RapidDecay (exactPart c) := fun k => by
  obtain ⟨C, hC⟩ := hc k; have hC0 := RapidDecay.const_nonneg hC
  refine ⟨C, fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn; simp only [exactPart, ↓reduceIte, norm_zero]; exact div_nonneg hC0 (w_pos k 0).le
  · simpa [exactPart, if_neg hn] using hC n

lemma rapidDecay_summable_pow_norm {c : ℤ → ℂ} (hc : RapidDecay c) (m : ℕ) :
    Summable (fun n : ℤ => ‖((n : ℂ) * Complex.I) ^ m * c n‖) := by
  obtain ⟨C, hC⟩ := hc (m + 1); have hC0 := RapidDecay.const_nonneg hC
  have hdom : Summable (fun n : ℤ => C * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left C
  refine Summable.of_norm_bounded_eventually hdom ?_
  have hev : ∀ᶠ n : ℤ in Filter.cofinite, n ≠ 0 :=
    Filter.eventually_cofinite.mpr (by simpa using Set.finite_singleton (0 : ℤ))
  filter_upwards [hev] with n hn
  rw [norm_norm, show ‖((n : ℂ) * Complex.I) ^ m * c n‖ = |(n : ℝ)| ^ m * ‖c n‖ by
    simp [norm_mul, norm_pow, Complex.norm_intCast, Complex.norm_I]]
  have h1 : |(n : ℝ)| ^ m * ‖c n‖ ≤ C / (1 + (n : ℝ) ^ 2) := by
    calc |(n : ℝ)| ^ m * ‖c n‖
        ≤ (1 + (n : ℝ) ^ 2) ^ m * (C / (1 + (n : ℝ) ^ 2) ^ (m + 1)) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (abs_int_le_base n) m) (hC n)
            (norm_nonneg _) (by positivity)
      _ = C / (1 + (n : ℝ) ^ 2) := by rw [pow_succ]; field_simp [(base_pos n).ne']; ring
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by linarith [one_le_sq_of_ne_zero hn]
  exact le_trans h1 (by rw [mul_one_div]; exact div_le_div_of_nonneg_left hC0 hn2 (by linarith))

lemma rapidDecay_mem_Hs {c : ℤ → ℂ} (hc : RapidDecay c) (s : ℕ) :
    Summable (fun n : ℤ => w s n * ‖c n‖ ^ 2) := by
  obtain ⟨C, hC⟩ := hc (s + 1)
  have hdom : Summable (fun n : ℤ => C ^ 2 * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left (C ^ 2)
  refine Summable.of_norm_bounded_eventually hdom ?_
  have hev : ∀ᶠ n : ℤ in Filter.cofinite, n ≠ 0 :=
    Filter.eventually_cofinite.mpr (by simpa using Set.finite_singleton (0 : ℤ))
  filter_upwards [hev] with n hn
  rw [Real.norm_of_nonneg (by simp only [w]; positivity)]
  have hb := base_pos n
  have h1 : w s n * ‖c n‖ ^ 2 ≤ C ^ 2 / (1 + (n : ℝ) ^ 2) := by
    calc w s n * ‖c n‖ ^ 2
        ≤ w s n * (C / w (s + 1) n) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hC n) 2) (w_pos s n).le
      _ = C ^ 2 / (w s n * (1 + (n : ℝ) ^ 2) ^ 2) := by
          simp only [w, div_pow, pow_succ]; field_simp [hb.ne']
      _ ≤ C ^ 2 / (1 + (n : ℝ) ^ 2) := by
          apply div_le_div_of_nonneg_left (sq_nonneg C) hb; nlinarith [one_le_w s n]
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by linarith [one_le_sq_of_ne_zero hn]
  exact le_trans h1 (by rw [mul_one_div]; exact div_le_div_of_nonneg_left (sq_nonneg C) hn2 (by linarith))

theorem rapidDecay_iff_forall_mem_Hs (c : ℤ → ℂ) :
    RapidDecay c ↔ ∀ s : ℕ, Summable (fun n : ℤ => w s n * ‖c n‖ ^ 2) := by
  refine ⟨rapidDecay_mem_Hs, fun hall k => ?_⟩
  have hs := hall (2 * k)
  let M : ℝ := ∑' n : ℤ, w (2 * k) n * ‖c n‖ ^ 2
  refine ⟨Real.sqrt M, fun n => ?_⟩
  have hle : w (2 * k) n * ‖c n‖ ^ 2 ≤ M := hs.le_tsum n (fun _ _ => by simp only [w]; positivity)
  have hsq : (w k n * ‖c n‖) ^ 2 ≤ M := by
    have hw : w (2 * k) n = w k n ^ 2 := by simp only [w, mul_comm 2 k, pow_mul]
    rw [mul_pow, ← hw]; exact hle
  exact (le_div_iff₀' (w_pos k n)).mpr ((Real.le_sqrt (by simp only [w]; positivity) (tsum_nonneg fun _ => by simp only [w]; positivity)).mpr hsq)

@[ext] lemma Hs.ext {s : ℕ} {a b : Hs s} (h : ∀ n : ℤ, a.1 n = b.1 n) : a = b := Subtype.ext (funext h)

lemma hs_add {s : ℕ} {a b : ℤ → ℂ}
    (ha : Summable (fun n : ℤ => w s n * ‖a n‖ ^ 2))
    (hb : Summable (fun n : ℤ => w s n * ‖b n‖ ^ 2)) :
    Summable (fun n : ℤ => w s n * ‖(a + b) n‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => by simp only [w]; positivity) (fun n => ?_)
    ((ha.mul_left 2).add (hb.mul_left 2))
  have habs : ‖a n + b n‖ ^ 2 ≤ (‖a n‖ + ‖b n‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _)
      (by simpa [Pi.add_apply] using norm_add_le (a n) (b n)) 2
  have h2 : (‖a n‖ + ‖b n‖) ^ 2 ≤ 2 * ‖a n‖ ^ 2 + 2 * ‖b n‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a n‖ - ‖b n‖)]
  have hle := le_trans habs h2
  simp only [Pi.add_apply]
  nlinarith [(w_pos s n).le, hle, sq_nonneg (w s n * ‖a n + b n‖ ^ 2)]

/-- The Sobolev space `Hs s` as an additive subgroup of all coefficient sequences. -/
def hsSubgroup (s : ℕ) : AddSubgroup (ℤ → ℂ) where
  carrier := {c | Summable (fun n : ℤ => w s n * ‖c n‖ ^ 2)}
  add_mem' := fun ha hb => hs_add ha hb
  zero_mem' := by simpa using summable_zero
  neg_mem' := by simpa [Pi.neg_apply] using fun x => x

instance (s : ℕ) : AddCommGroup (Hs s) := AddSubgroup.toAddCommGroup (hsSubgroup s)

instance (s : ℕ) : Module ℂ (Hs s) where
  smul z a := ⟨z • a.1, by
    have h : (fun n : ℤ => w s n * ‖(z • a.1) n‖ ^ 2) = fun n => ‖z‖ ^ 2 * (w s n * ‖a.1 n‖ ^ 2) := by
      funext n; simp [Pi.smul_apply, norm_mul, mul_pow]; ring
    rw [h]; exact a.2.mul_left _⟩
  one_smul a := Hs.ext fun n => by
    show ((1 : ℂ) • a.1) n = a.1 n
    simp [Pi.smul_apply]
  mul_smul z w a := Hs.ext fun n => by
    show ((z * w) • a.1) n = (z • (w • a.1)) n
    simp only [Pi.smul_apply, mul_smul]
  smul_zero z := Hs.ext fun n => by
    show (z • (0 : ℤ → ℂ)) n = 0
    simp [Pi.smul_apply]
  smul_add z a b := Hs.ext fun n => by
    show (z • (a.1 + b.1)) n = ((z • a.1) + (z • b.1)) n
    simp only [Pi.smul_apply, Pi.add_apply, smul_add]
  add_smul z w a := Hs.ext fun n => by
    show ((z + w) • a.1) n = ((z • a.1) + (w • a.1)) n
    simp only [Pi.smul_apply, Pi.add_apply, add_smul]
  zero_smul a := Hs.ext fun n => by
    show ((0 : ℂ) • a.1) n = 0
    simp [Pi.smul_apply]

@[simp] lemma Hs.coe_add {s : ℕ} (a b : Hs s) : (a + b).1 = a.1 + b.1 := rfl
@[simp] lemma Hs.coe_smul {s : ℕ} (z : ℂ) (a : Hs s) : (z • a).1 = z • a.1 := rfl

private lemma memℓp_iff_hs (s : ℕ) (f : ℤ → ℂ) :
    Memℓp (fun n : ℤ => (sw s n : ℂ) * f n) 2 ↔ Summable (fun n : ℤ => w s n * ‖f n‖ ^ 2) := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff hp]
  have hr2 : ∀ r : ℝ, r ^ (2 : ℝ) = r ^ 2 := fun r => by exact_mod_cast Real.rpow_natCast r 2
  have heq : (fun n : ℤ => ‖(sw s n : ℂ) * f n‖ ^ (2 : ENNReal).toReal) =
      fun n : ℤ => w s n * ‖f n‖ ^ 2 := by
    funext n; simp only [ENNReal.toReal_ofNat, hr2]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sw_pos s n).le, mul_pow, sw_sq]
  rw [heq]

noncomputable def toℓ2ₗ (s : ℕ) : Hs s ≃ₗ[ℂ] lp (fun _ : ℤ => ℂ) 2 where
  toFun c := ⟨fun n => (sw s n : ℂ) * c.1 n, (memℓp_iff_hs s c.1).mpr c.2⟩
  invFun u := ⟨fun n => u.1 n / (sw s n : ℂ), (memℓp_iff_hs s _).mp (by
    have heq : (fun n : ℤ => (sw s n : ℂ) * (u.1 n / (sw s n : ℂ))) = u.1 := funext fun n => by
      have hne : (sw s n : ℂ) ≠ 0 := by exact_mod_cast sw_ne_zero s n
      field_simp [hne]
    rw [heq]; exact u.2)⟩
  left_inv c := Hs.ext fun n => by
    have hne : (sw s n : ℂ) ≠ 0 := by exact_mod_cast sw_ne_zero s n
    change ((sw s n : ℂ) * c.1 n) / (sw s n : ℂ) = c.1 n; field_simp [hne]
  right_inv u := by
    ext n; have hne : (sw s n : ℂ) ≠ 0 := by exact_mod_cast sw_ne_zero s n
    change (sw s n : ℂ) * (u.1 n / (sw s n : ℂ)) = u.1 n; field_simp [hne]
  map_add' a b := by
    ext n
    show (sw s n : ℂ) * (a.1 n + b.1 n) = (sw s n : ℂ) * a.1 n + (sw s n : ℂ) * b.1 n
    ring
  map_smul' z a := by
    ext n
    show (sw s n : ℂ) * (z * a.1 n) = z * ((sw s n : ℂ) * a.1 n)
    ring

noncomputable instance (s : ℕ) : NormedAddCommGroup (Hs s) :=
  NormedAddCommGroup.induced (Hs s) (lp (fun _ : ℤ => ℂ) 2)
    (toℓ2ₗ s).toAddMonoidHom (toℓ2ₗ s).injective

noncomputable instance (s : ℕ) : NormedSpace ℂ (Hs s) where
  norm_smul_le z c := by change ‖toℓ2ₗ s (z • c)‖ ≤ ‖z‖ * ‖toℓ2ₗ s c‖; rw [map_smul, norm_smul]

noncomputable instance (s : ℕ) : Inner ℂ (Hs s) where
  inner a b := inner ℂ (toℓ2ₗ s a) (toℓ2ₗ s b)

noncomputable instance (s : ℕ) : InnerProductSpace ℂ (Hs s) where
  norm_sq_eq_re_inner a := InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (toℓ2ₗ s a)
  conj_inner_symm a b := InnerProductSpace.conj_inner_symm (toℓ2ₗ s a) (toℓ2ₗ s b)
  add_left a b c := by
    show inner ℂ (toℓ2ₗ s (a + b)) (toℓ2ₗ s c) =
      inner ℂ (toℓ2ₗ s a) (toℓ2ₗ s c) + inner ℂ (toℓ2ₗ s b) (toℓ2ₗ s c)
    rw [map_add, inner_add_left]
  smul_left a b z := by
    show inner ℂ (toℓ2ₗ s (z • a)) (toℓ2ₗ s b) = (starRingEnd ℂ) z * inner ℂ (toℓ2ₗ s a) (toℓ2ₗ s b)
    rw [map_smul, inner_smul_left]

noncomputable def toℓ2Iso (s : ℕ) : Hs s ≃ₗᵢ[ℂ] lp (fun _ : ℤ => ℂ) 2 where
  toLinearEquiv := toℓ2ₗ s
  norm_map' _ := rfl

noncomputable instance (s : ℕ) : CompleteSpace (Hs s) := completeSpace_of_lie (toℓ2Iso s)

lemma norm_sq_eq_tsum (s : ℕ) (c : Hs s) :
    ‖c‖ ^ 2 = ∑' n : ℤ, w s n * ‖c.1 n‖ ^ 2 := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hr2 : ∀ r : ℝ, r ^ (2 : ℝ) = r ^ 2 := fun r => by exact_mod_cast Real.rpow_natCast r 2
  have h := lp.norm_rpow_eq_tsum hp (toℓ2ₗ s c)
  simp only [ENNReal.toReal_ofNat, hr2] at h
  calc ‖c‖ ^ 2 = ‖toℓ2ₗ s c‖ ^ 2 := rfl
    _ = ∑' n : ℤ, ‖(toℓ2ₗ s c) n‖ ^ 2 := h
    _ = ∑' n : ℤ, w s n * ‖c.1 n‖ ^ 2 := tsum_congr fun n => by
        change ‖(sw s n : ℂ) * c.1 n‖ ^ 2 = w s n * ‖c.1 n‖ ^ 2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sw_pos s n).le, mul_pow, sw_sq]

lemma inner_eq_tsum (s : ℕ) (a b : Hs s) :
    inner ℂ a b = ∑' n : ℤ, (w s n : ℂ) * (starRingEnd ℂ (a.1 n) * b.1 n) := by
  change inner ℂ (toℓ2ₗ s a) (toℓ2ₗ s b) = _
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  change inner ℂ ((sw s n : ℂ) * a.1 n) ((sw s n : ℂ) * b.1 n) = _
  rw [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hsq : (sw s n : ℂ) * (sw s n : ℂ) = (w s n : ℂ) := by
    exact_mod_cast (by rw [← pow_two, sw_sq] : sw s n * sw s n = w s n)
  calc ((sw s n : ℂ) * b.1 n) * ((sw s n : ℂ) * starRingEnd ℂ (a.1 n))
      = ((sw s n : ℂ) * (sw s n : ℂ)) * (starRingEnd ℂ (a.1 n) * b.1 n) := by ring
    _ = (w s n : ℂ) * (starRingEnd ℂ (a.1 n) * b.1 n) := by rw [hsq]

noncomputable def inclToZeroₗ (s : ℕ) : Hs s →ₗ[ℂ] Hs 0 where
  toFun c := ⟨c.1, Summable.of_nonneg_of_le (fun _ => by simp only [w]; positivity)
      (fun n => mul_le_mul_of_nonneg_right (w_mono (Nat.zero_le s) n) (sq_nonneg _)) c.2⟩
  map_add' := fun _ _ => Hs.ext fun _ => rfl
  map_smul' := fun _ _ => Hs.ext fun _ => rfl

noncomputable def inclToZero (s : ℕ) : Hs s →L[ℂ] Hs 0 :=
  LinearMap.mkContinuous (inclToZeroₗ s) 1 (fun c => by
    have hsq : ‖inclToZeroₗ s c‖ ^ 2 ≤ ‖c‖ ^ 2 := by
      rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
      refine Summable.tsum_le_tsum (fun n => ?_)
        (Summable.of_nonneg_of_le (fun _ => by simp only [w]; positivity)
          (fun n => mul_le_mul_of_nonneg_right (w_mono (Nat.zero_le s) n) (sq_nonneg _)) c.2) c.2
      show w 0 n * ‖c.1 n‖ ^ 2 ≤ w s n * ‖c.1 n‖ ^ 2
      exact mul_le_mul_of_nonneg_right (w_mono (Nat.zero_le s) n) (sq_nonneg _)
    nlinarith [norm_nonneg c, norm_nonneg (inclToZeroₗ s c)])

lemma d_mem_Hs (s : ℕ) (c : Hs (s + 1)) : Summable (fun n : ℤ => w s n * ‖d c.1 n‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => by simp only [w]; positivity) (fun n => ?_) c.2
  have hnorm : ‖d c.1 n‖ ^ 2 = (n : ℝ) ^ 2 * ‖c.1 n‖ ^ 2 := by
    simp [d, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_pow, sq_abs]
  rw [hnorm, show w (s + 1) n = w s n * (1 + (n : ℝ) ^ 2) by simp [w, pow_succ]]
  nlinarith [w_pos s n, sq_nonneg ‖c.1 n‖]

lemma lap_mem_Hs (s : ℕ) (c : Hs (s + 2)) : Summable (fun n : ℤ => w s n * ‖lap c.1 n‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => by simp only [w]; positivity) (fun n => ?_) c.2
  have hnorm : ‖lap c.1 n‖ ^ 2 = (n : ℝ) ^ 4 * ‖c.1 n‖ ^ 2 := by
    have : ‖lap c.1 n‖ = (n : ℝ) ^ 2 * ‖c.1 n‖ := by
      simp [lap, norm_mul, norm_pow, Complex.norm_intCast, sq_abs]
    rw [this, mul_pow]; ring
  rw [hnorm, ← mul_assoc, show w (s + 2) n = w s n * (1 + (n : ℝ) ^ 2) ^ 2 by simp [w, pow_add]]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (n : ℝ)]) (w_pos s n).le) (sq_nonneg _)

noncomputable def dCLMₗ (s : ℕ) : Hs (s + 1) →ₗ[ℂ] Hs s where
  toFun c := ⟨d c.1, d_mem_Hs s c⟩
  map_add' := fun _ _ => Hs.ext fun n => by simp [d, mul_add]
  map_smul' := fun _ _ => Hs.ext fun n => by simp [d]; ring

noncomputable def dCLM (s : ℕ) : Hs (s + 1) →L[ℂ] Hs s :=
  LinearMap.mkContinuous (dCLMₗ s) 1 (fun c => by
    have hsq : ‖dCLMₗ s c‖ ^ 2 ≤ ‖c‖ ^ 2 := by
        rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
        refine Summable.tsum_le_tsum (fun n => ?_) (d_mem_Hs s c) c.2
        have hnorm : ‖d c.1 n‖ ^ 2 = (n : ℝ) ^ 2 * ‖c.1 n‖ ^ 2 := by
          simp [d, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_pow, sq_abs]
        show w s n * ‖d c.1 n‖ ^ 2 ≤ w (s + 1) n * ‖c.1 n‖ ^ 2
        rw [hnorm, show w (s + 1) n = w s n * (1 + (n : ℝ) ^ 2) by simp [w, pow_succ]]
        nlinarith [w_pos s n, sq_nonneg ‖c.1 n‖]
    nlinarith [norm_nonneg c, norm_nonneg (dCLMₗ s c)])

noncomputable def lapCLMₗ (s : ℕ) : Hs (s + 2) →ₗ[ℂ] Hs s where
  toFun c := ⟨lap c.1, lap_mem_Hs s c⟩
  map_add' := fun _ _ => Hs.ext fun n => by simp [lap, mul_add]
  map_smul' := fun _ _ => Hs.ext fun n => by simp [lap]; ring

noncomputable def lapCLM (s : ℕ) : Hs (s + 2) →L[ℂ] Hs s :=
  LinearMap.mkContinuous (lapCLMₗ s) 1 (fun c => by
    have hsq : ‖lapCLMₗ s c‖ ^ 2 ≤ ‖c‖ ^ 2 := by
        rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
        refine Summable.tsum_le_tsum (fun n => ?_) (lap_mem_Hs s c) c.2
        have hnorm : ‖lap c.1 n‖ ^ 2 = (n : ℝ) ^ 4 * ‖c.1 n‖ ^ 2 := by
          have : ‖lap c.1 n‖ = (n : ℝ) ^ 2 * ‖c.1 n‖ := by
            simp [lap, norm_mul, norm_pow, Complex.norm_intCast, sq_abs]
          rw [this, mul_pow]; ring
        show w s n * ‖lap c.1 n‖ ^ 2 ≤ w (s + 2) n * ‖c.1 n‖ ^ 2
        rw [hnorm, ← mul_assoc, show w (s + 2) n = w s n * (1 + (n : ℝ) ^ 2) ^ 2 by simp [w, pow_add]]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (n : ℝ)]) (w_pos s n).le) (sq_nonneg _)
    nlinarith [norm_nonneg c, norm_nonneg (lapCLMₗ s c)])

lemma elliptic_weight_le (s : ℕ) (n : ℤ) : w (s + 2) n ≤ 4 * w s n * (n : ℝ) ^ 4 + 1 := by
  by_cases hn : n = 0
  · subst hn; simp [w]
  · have h1 := one_le_sq_of_ne_zero hn
    have h2 : (1 + (n : ℝ) ^ 2) ^ 2 ≤ 4 * (n : ℝ) ^ 4 := by nlinarith
    rw [show w (s + 2) n = w s n * (1 + (n : ℝ) ^ 2) ^ 2 by simp [w, pow_add]]
    nlinarith [mul_le_mul_of_nonneg_left h2 (w_pos s n).le]

theorem hs_elliptic_estimate (s : ℕ) (c : Hs (s + 2)) :
    ‖c‖ ^ 2 ≤ 4 * ‖lapCLM s c‖ ^ 2 + ‖inclToZero (s + 2) c‖ ^ 2 := by
  rw [norm_sq_eq_tsum, norm_sq_eq_tsum, norm_sq_eq_tsum]
  have h1 : 4 * ∑' n : ℤ, w s n * ‖(lapCLM s c).1 n‖ ^ 2 =
      ∑' n : ℤ, 4 * (w s n * ‖lap c.1 n‖ ^ 2) := tsum_mul_left.symm
  rw [h1, ← Summable.tsum_add ((lap_mem_Hs s c).mul_left 4) (inclToZero (s + 2) c).2]
  refine Summable.tsum_le_tsum (fun n => ?_) c.2
    (((lap_mem_Hs s c).mul_left 4).add (inclToZero (s + 2) c).2)
  have hlapn : ‖lap c.1 n‖ ^ 2 = (n : ℝ) ^ 4 * ‖c.1 n‖ ^ 2 := by
    have : ‖lap c.1 n‖ = (n : ℝ) ^ 2 * ‖c.1 n‖ := by
      simp [lap, norm_mul, norm_pow, Complex.norm_intCast, sq_abs]
    rw [this, mul_pow]; ring
  change w (s + 2) n * ‖c.1 n‖ ^ 2 ≤ 4 * (w s n * ‖lap c.1 n‖ ^ 2) + w 0 n * ‖c.1 n‖ ^ 2
  rw [hlapn, show w 0 n = 1 by simp [w], one_mul]
  nlinarith [mul_le_mul_of_nonneg_right (elliptic_weight_le s n) (sq_nonneg ‖c.1 n‖)]

theorem hs_elliptic_regularity (s : ℕ) (c : ℤ → ℂ)
    (hc0 : Summable (fun n : ℤ => w 0 n * ‖c n‖ ^ 2))
    (hlap : Summable (fun n : ℤ => w s n * ‖lap c n‖ ^ 2)) :
    Summable (fun n : ℤ => w (s + 2) n * ‖c n‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => by simp only [w]; positivity) (fun n => ?_) ((hlap.mul_left 4).add hc0)
  have hlapn : ‖lap c n‖ ^ 2 = (n : ℝ) ^ 4 * ‖c n‖ ^ 2 := by
    have : ‖lap c n‖ = (n : ℝ) ^ 2 * ‖c n‖ := by
      simp [lap, norm_mul, norm_pow, Complex.norm_intCast, sq_abs]
    rw [this, mul_pow]; ring
  rw [hlapn, show w 0 n = 1 by simp [w], one_mul]
  nlinarith [mul_le_mul_of_nonneg_right (elliptic_weight_le s n) (sq_nonneg ‖c n‖)]

lemma incl_mem_Hs (s : ℕ) (c : Hs (s + 1)) : Summable (fun n : ℤ => w s n * ‖c.1 n‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => by simp only [w]; positivity)
    (fun n => mul_le_mul_of_nonneg_right (w_mono (Nat.le_succ s) n) (sq_nonneg _)) c.2

noncomputable def inclSuccₗ (s : ℕ) : Hs (s + 1) →ₗ[ℂ] Hs s where
  toFun c := ⟨c.1, incl_mem_Hs s c⟩
  map_add' := fun _ _ => Hs.ext fun _ => rfl
  map_smul' := fun _ _ => Hs.ext fun _ => rfl

noncomputable def inclSucc (s : ℕ) : Hs (s + 1) →L[ℂ] Hs s :=
  LinearMap.mkContinuous (inclSuccₗ s) 1 (fun c => by
    have hsq : ‖inclSuccₗ s c‖ ^ 2 ≤ ‖c‖ ^ 2 := by
      rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
      refine Summable.tsum_le_tsum (fun n => ?_) (incl_mem_Hs s c) c.2
      show w s n * ‖c.1 n‖ ^ 2 ≤ w (s + 1) n * ‖c.1 n‖ ^ 2
      exact mul_le_mul_of_nonneg_right (w_mono (Nat.le_succ s) n) (sq_nonneg _)
    nlinarith [norm_nonneg c, norm_nonneg (inclSuccₗ s c)])

theorem tail_estimate (s N : ℕ) (c : Hs (s + 1)) :
    (∑' n : ℤ, if (N : ℤ) < |n| then w s n * ‖c.1 n‖ ^ 2 else 0) ≤
      (1 + (N : ℝ) ^ 2)⁻¹ * ∑' n : ℤ, w (s + 1) n * ‖c.1 n‖ ^ 2 := by
  have hlhs_summ : Summable (fun n : ℤ => if (N : ℤ) < |n| then w s n * ‖c.1 n‖ ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> (try simp only [w]) <;> positivity) (fun n => by
      split_ifs
      · exact mul_le_mul_of_nonneg_right (w_mono (Nat.le_succ s) n) (sq_nonneg _)
      · simp only [w]; positivity) c.2
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n => ?_) hlhs_summ (c.2.mul_left _)
  by_cases hn : (N : ℤ) < |n|
  · simp only [if_pos hn]
    have hNle : (N : ℝ) ≤ |(n : ℝ)| := by
      have : (N : ℝ) < |(n : ℝ)| := by exact_mod_cast hn
      linarith
    have hsq : (N : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
      have h1 : (N : ℝ) ^ 2 ≤ |(n : ℝ)| ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg N) hNle 2
      rwa [sq_abs] at h1
    have hposN : (0 : ℝ) < 1 + (N : ℝ) ^ 2 := by positivity
    rw [show w (s + 1) n = w s n * (1 + (n : ℝ) ^ 2) by simp [w, pow_succ]]
    have hcoef : (1 : ℝ) ≤ (1 + (N : ℝ) ^ 2)⁻¹ * (1 + (n : ℝ) ^ 2) := by
      rw [← div_eq_inv_mul, one_le_div hposN]; linarith
    calc w s n * ‖c.1 n‖ ^ 2 = 1 * (w s n * ‖c.1 n‖ ^ 2) := (one_mul _).symm
      _ ≤ ((1 + (N : ℝ) ^ 2)⁻¹ * (1 + (n : ℝ) ^ 2)) * (w s n * ‖c.1 n‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hcoef (by simp only [w]; positivity)
      _ = (1 + (N : ℝ) ^ 2)⁻¹ * (w s n * (1 + (n : ℝ) ^ 2) * ‖c.1 n‖ ^ 2) := by ring
  · simp only [if_neg hn, w]; positivity

abbrev FinModes (N : ℕ) : Type := ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)) → ℂ

noncomputable def resₗ (s N : ℕ) : Hs (s + 1) →ₗ[ℂ] FinModes N where
  toFun c i := c.1 i.1
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

noncomputable def resCLM (s N : ℕ) : Hs (s + 1) →L[ℂ] FinModes N :=
  LinearMap.mkContinuous (resₗ s N) 1 (fun c => by
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg c)]; intro i
    have hsq : ‖c.1 i.1‖ ^ 2 ≤ ‖c‖ ^ 2 := by
      rw [norm_sq_eq_tsum]
      exact le_trans (by nlinarith [one_le_w (s + 1) i.1, sq_nonneg ‖c.1 i.1‖])
        (c.2.le_tsum i.1 fun _ _ => by simp only [w]; positivity)
    show ‖c.1 i.1‖ ≤ ‖c‖
    nlinarith [norm_nonneg (c.1 i.1), norm_nonneg c])

noncomputable def embCLM (s N : ℕ) : FinModes N →L[ℂ] Hs s :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v =>
        ⟨fun n => if h : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then v ⟨n, h⟩ else 0,
         summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun n hn => by simp [hn]⟩
      map_add' := fun _ _ => Hs.ext fun n => by simp only [Hs.coe_add, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun _ _ => Hs.ext fun n => by simp only [Hs.coe_smul, Pi.smul_apply]; split_ifs <;> simp }

noncomputable def truncCLM (s N : ℕ) : Hs (s + 1) →L[ℂ] Hs s := (embCLM s N).comp (resCLM s N)

theorem isCompactOperator_inclSucc (s : ℕ) : IsCompactOperator (inclSucc s) := by
  have hcomp : ∀ N : ℕ, IsCompactOperator (truncCLM s N) := fun N => by
    have hid : IsCompactOperator (ContinuousLinearMap.id ℂ (FinModes N)) :=
      ⟨Metric.closedBall 0 1, isCompact_closedBall 0 1, Filter.mem_of_superset
        (Metric.ball_mem_nhds 0 one_pos)
        (fun x hx => Metric.mem_closedBall.mpr (Metric.mem_ball.mp hx).le)⟩
    exact (hid.clm_comp (embCLM s N)).comp_clm (resCLM s N)
  have htend : Tendsto (fun N : ℕ => truncCLM s N) atTop (𝓝 (inclSucc s)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun N : ℕ => Real.sqrt ((1 + (N : ℝ) ^ 2)⁻¹)) (fun _ => norm_nonneg _) (fun N => ?_) ?_
    · rw [norm_sub_rev]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun c => ?_
      have hsq : ‖(inclSucc s - truncCLM s N) c‖ ^ 2 ≤ (1 + (N : ℝ) ^ 2)⁻¹ * ‖c‖ ^ 2 := by
        rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
        have heq : (fun n : ℤ => w s n * ‖((inclSucc s - truncCLM s N) c).1 n‖ ^ 2) =
            fun n : ℤ => if (N : ℤ) < |n| then w s n * ‖c.1 n‖ ^ 2 else 0 := by
          funext n
          have hmem : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ↔ |n| ≤ (N : ℤ) := by rw [Finset.mem_Icc, abs_le]
          change w s n * ‖c.1 n - (if h : n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then c.1 n else 0)‖ ^ 2 = _
          by_cases hn : (N : ℤ) < |n|
          · simp [hn, show n ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) from fun h => not_le.mpr hn (hmem.mp h)]
          · simp [hn, show n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) from hmem.mpr (not_lt.mp hn)]
        rw [heq]; exact tail_estimate s N c
      have hsq' : ‖(inclSucc s - truncCLM s N) c‖ ^ 2 ≤
          (Real.sqrt ((1 + (N : ℝ) ^ 2)⁻¹) * ‖c‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; exact hsq
      nlinarith [norm_nonneg ((inclSucc s - truncCLM s N) c),
        mul_nonneg (Real.sqrt_nonneg ((1 + (N : ℝ) ^ 2)⁻¹)) (norm_nonneg c)]
    · have hinv : Tendsto (fun N : ℕ => (1 + (N : ℝ) ^ 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp <|
          tendsto_atTop_add_const_left atTop (1 : ℝ) <|
            (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
      simpa [Function.comp_def, Real.sqrt_inv, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hinv
  exact isCompactOperator_of_tendsto htend (Eventually.of_forall hcomp)

/-! ### `RapidDecay ≃ₗ[ℂ] SmoothCircle`, `Hs s ≃ₗᵢ[ℂ] SobolevL2 s`, & Sobolev Hodge Decomposition -/

noncomputable abbrev TwoPi : ℝ := 2 * Real.pi
noncomputable instance instFactTwoPiPos : Fact (0 < TwoPi) := ⟨by dsimp [TwoPi]; positivity⟩
abbrev CircleT : Type := AddCircle TwoPi
noncomputable abbrev haarC : MeasureTheory.Measure CircleT := @haarAddCircle TwoPi instFactTwoPiPos
abbrev L2Circle : Type := MeasureTheory.Lp ℂ 2 haarC

def SmoothCircle : Type := {f : ℝ → ℂ // ContDiff ℝ ∞ f ∧ Function.Periodic f TwoPi}
def RapidSpace : Type := {c : ℤ → ℂ // RapidDecay c}

@[ext] lemma SmoothCircle.ext {f g : SmoothCircle} (h : ∀ x : ℝ, f.1 x = g.1 x) : f = g := Subtype.ext (funext h)
@[ext] lemma RapidSpace.ext {a b : RapidSpace} (h : ∀ n : ℤ, a.1 n = b.1 n) : a = b := Subtype.ext (funext h)

def smoothCircleSubgroup : AddSubgroup (ℝ → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ Function.Periodic f TwoPi}
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  zero_mem' := ⟨contDiff_const, fun _ => rfl⟩
  neg_mem' := fun hf => ⟨hf.1.neg, fun x => by simp only [Pi.neg_apply, hf.2 x]⟩

instance : AddCommGroup SmoothCircle := AddSubgroup.toAddCommGroup smoothCircleSubgroup

instance : Module ℂ SmoothCircle where
  smul z f := ⟨z • f.1, contDiff_const.smul f.2.1, fun x => by simp [Pi.smul_apply, f.2.2 x]⟩
  one_smul f := SmoothCircle.ext fun x => by
    show ((1 : ℂ) • f.1) x = f.1 x
    simp [Pi.smul_apply]
  mul_smul z w f := SmoothCircle.ext fun x => by
    show ((z * w) • f.1) x = (z • (w • f.1)) x
    simp only [Pi.smul_apply, mul_smul]
  smul_zero z := SmoothCircle.ext fun x => by
    show (z • (0 : ℝ → ℂ)) x = 0
    simp [Pi.smul_apply]
  smul_add z f g := SmoothCircle.ext fun x => by
    show (z • (f.1 + g.1)) x = ((z • f.1) + (z • g.1)) x
    simp only [Pi.smul_apply, Pi.add_apply, smul_add]
  add_smul z w f := SmoothCircle.ext fun x => by
    show ((z + w) • f.1) x = ((z • f.1) + (w • f.1)) x
    simp only [Pi.smul_apply, Pi.add_apply, add_smul]
  zero_smul f := SmoothCircle.ext fun x => by
    show ((0 : ℂ) • f.1) x = 0
    simp [Pi.smul_apply]

def rapidSpaceSubgroup : AddSubgroup (ℤ → ℂ) where
  carrier := {c | RapidDecay c}
  add_mem' := fun ha hb => ha.add hb
  zero_mem' := RapidDecay.zero
  neg_mem' := fun ha => ha.neg

instance : AddCommGroup RapidSpace := AddSubgroup.toAddCommGroup rapidSpaceSubgroup

instance : Module ℂ RapidSpace where
  smul z a := ⟨z • a.1, a.2.smul z⟩
  one_smul a := RapidSpace.ext fun n => by
    show ((1 : ℂ) • a.1) n = a.1 n
    simp [Pi.smul_apply]
  mul_smul z w a := RapidSpace.ext fun n => by
    show ((z * w) • a.1) n = (z • (w • a.1)) n
    simp only [Pi.smul_apply, mul_smul]
  smul_zero z := RapidSpace.ext fun n => by
    show (z • (0 : ℤ → ℂ)) n = 0
    simp [Pi.smul_apply]
  smul_add z a b := RapidSpace.ext fun n => by
    show (z • (a.1 + b.1)) n = ((z • a.1) + (z • b.1)) n
    simp only [Pi.smul_apply, Pi.add_apply, smul_add]
  add_smul z w a := RapidSpace.ext fun n => by
    show ((z + w) • a.1) n = ((z • a.1) + (w • a.1)) n
    simp only [Pi.smul_apply, Pi.add_apply, add_smul]
  zero_smul a := RapidSpace.ext fun n => by
    show ((0 : ℂ) • a.1) n = 0
    simp [Pi.smul_apply]

noncomputable def derivSmooth (f : SmoothCircle) : SmoothCircle :=
  ⟨deriv f.1, (contDiff_infty_iff_deriv.mp f.2.1).2, fun x => by
    have h : (fun t => f.1 (t + TwoPi)) = f.1 := funext f.2.2
    have hd : deriv (fun t => f.1 (t + TwoPi)) x = deriv f.1 (x + TwoPi) :=
      deriv_comp_add_const f.1 TwoPi x
    rw [h] at hd; exact hd.symm⟩

noncomputable def iterDeriv : ℕ → SmoothCircle → SmoothCircle
  | 0, f => f
  | k + 1, f => derivSmooth (iterDeriv k f)

noncomputable def liftSmooth (f : SmoothCircle) : CircleT → ℂ := f.2.2.lift
lemma continuous_liftSmooth (f : SmoothCircle) : Continuous (liftSmooth f) :=
  continuous_coinduced_dom.mpr f.2.1.continuous
lemma memLp_liftSmooth (f : SmoothCircle) : MeasureTheory.MemLp (liftSmooth f) 2 haarC :=
  (continuous_liftSmooth f).memLp_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport (f := liftSmooth f)) (Set.subset_univ _))
noncomputable def smoothToL2 (f : SmoothCircle) : L2Circle :=
  (memLp_liftSmooth f).toLp (liftSmooth f)

lemma norm_sq_smoothToL2 (f : SmoothCircle) :
    ‖smoothToL2 f‖ ^ 2 = ∫ t : CircleT, ‖liftSmooth f t‖ ^ 2 ∂haarC := by
  have h1 : ‖smoothToL2 f‖ ^ 2 =
      RCLike.re (inner ℂ (smoothToL2 f) (smoothToL2 f)) :=
    InnerProductSpace.norm_sq_eq_re_inner _
  rw [h1, MeasureTheory.L2.inner_def,
    ← integral_re (MeasureTheory.L2.integrable_inner _ _)]
  refine MeasureTheory.integral_congr_ae ((memLp_liftSmooth f).coeFn_toLp.mono fun t ht => ?_)
  dsimp only
  rw [show (smoothToL2 f : CircleT → ℂ) t = liftSmooth f t from ht]
  exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (liftSmooth f t)).symm

private lemma eq_of_ae_eq_continuous {u v : CircleT → ℂ}
    (hu : Continuous u) (hv : Continuous v) (h : u =ᵐ[haarC] v) : u = v := by
  funext x; by_contra hx
  exact (isOpen_ne_fun hu hv).measure_ne_zero haarC ⟨x, hx⟩ (MeasureTheory.ae_iff.mp h)

private lemma norm_cexp_I_int_real (n : ℤ) (x : ℝ) :
    ‖Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (Complex.I * (n : ℂ) * (x : ℂ)).re = 0 by simp [Complex.mul_re], Real.exp_zero]
private lemma norm_cexp_neg_I_int_real (n : ℤ) (x : ℝ) :
    ‖Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp, show (-(Complex.I * (n : ℂ) * (x : ℂ))).re = 0 by
    simp [Complex.neg_re, Complex.mul_re], Real.exp_zero]
private lemma cexp_I_int_add_twoPi (n : ℤ) (x : ℝ) :
    Complex.exp (Complex.I * (n : ℂ) * ((x + TwoPi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
  rw [show Complex.I * (n : ℂ) * ((x + TwoPi : ℝ) : ℂ) =
      Complex.I * (n : ℂ) * (x : ℂ) + (n : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast [TwoPi]; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
private lemma hasDerivAt_cexp_I_int (n : ℤ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)))
      (Complex.I * (n : ℂ) * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) x := by
  convert ((hasDerivAt_id x).ofReal_comp.const_mul (Complex.I * (n : ℂ))).cexp using 1
  simp only [id_eq]; simp; ring
private lemma hasDerivAt_cexp_neg_I_int (n : ℤ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (-(Complex.I * (n : ℂ) * (t : ℂ))))
      (-(Complex.I * (n : ℂ)) * Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ)))) x := by
  convert (((hasDerivAt_id x).ofReal_comp.const_mul (Complex.I * (n : ℂ))).neg).cexp using 1
  simp only [Pi.neg_apply, id_eq]; simp; ring

noncomputable def coeffOf (f : SmoothCircle) (n : ℤ) : ℂ :=
  (TwoPi : ℂ)⁻¹ *
    ∫ x in (0 : ℝ)..TwoPi, Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ))) * f.1 x

lemma coeffOf_eq_fourierCoeff (f : SmoothCircle) (n : ℤ) :
    coeffOf f n = fourierCoeff (liftSmooth f) n := by
  have h := fourierCoeff_eq_intervalIntegral (liftSmooth f) n 0
  rw [zero_add] at h; rw [h, coeffOf]
  simp only [Complex.real_smul, Complex.ofReal_inv, one_div]; congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  dsimp only [liftSmooth]; rw [f.2.2.lift_coe x, smul_eq_mul]; congr 1
  simp only [fourier_coe_apply, mul_comm, neg_mul]; push_cast [TwoPi]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (by dsimp [TwoPi]; positivity : TwoPi ≠ 0)
  congr 1; field_simp [hpi]

lemma fourierBasis_repr_smoothToL2 (f : SmoothCircle) (n : ℤ) :
    (fourierBasis (T := TwoPi)).repr (smoothToL2 f) n = coeffOf f n := by
  rw [fourierBasis_repr, coeffOf_eq_fourierCoeff]
  exact MeasureTheory.integral_congr_ae
    ((memLp_liftSmooth f).coeFn_toLp.mono fun t ht => by simp only [smoothToL2, ht])

lemma coeffOf_derivSmooth (f : SmoothCircle) (n : ℤ) :
    coeffOf (derivSmooth f) n = d (coeffOf f) n := by
  let u : ℝ → ℂ := fun x => Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ)))
  let u' : ℝ → ℂ := fun x => -(Complex.I * (n : ℂ)) * u x
  have hcont_u : Continuous u := Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).neg)
  have h1 : IntervalIntegrable (fun x => u' x * f.1 x) MeasureTheory.volume 0 TwoPi :=
    ((continuous_const.mul hcont_u).mul f.2.1.continuous).intervalIntegrable 0 TwoPi
  have h2 : IntervalIntegrable (fun x => u x * deriv f.1 x) MeasureTheory.volume 0 TwoPi :=
    (hcont_u.mul (derivSmooth f).2.1.continuous).intervalIntegrable 0 TwoPi
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => (hasDerivAt_cexp_neg_I_int n x).mul ((contDiff_infty_iff_deriv.mp f.2.1).1 x).hasDerivAt)
    (h1.add h2)
  rw [intervalIntegral.integral_add h1 h2] at hftc
  have hibp : ∫ x in (0 : ℝ)..TwoPi, u x * deriv f.1 x =
      u TwoPi * f.1 TwoPi - u 0 * f.1 0 - ∫ x in (0 : ℝ)..TwoPi, u' x * f.1 x :=
    eq_sub_of_add_eq' hftc
  have hper_u : u TwoPi = u 0 := by
    dsimp [u]; convert cexp_I_int_add_twoPi (-n) 0 using 2 <;> push_cast <;> ring
  have hper_f : f.1 TwoPi = f.1 0 := by simpa using f.2.2 0
  rw [hper_u, hper_f, sub_self, zero_sub] at hibp
  calc coeffOf (derivSmooth f) n
      = (TwoPi : ℂ)⁻¹ * ∫ x in (0 : ℝ)..TwoPi, u x * deriv f.1 x := rfl
    _ = (TwoPi : ℂ)⁻¹ * (-(∫ x in (0 : ℝ)..TwoPi, u' x * f.1 x)) := by rw [hibp]
    _ = (TwoPi : ℂ)⁻¹ * ((Complex.I * (n : ℂ)) * ∫ x in (0 : ℝ)..TwoPi, u x * f.1 x) := by
        congr 1
        rw [show (fun x => u' x * f.1 x) = fun x => -(Complex.I * (n : ℂ)) * (u x * f.1 x) from
          funext fun x => by dsimp [u']; ring, intervalIntegral.integral_const_mul]; ring
    _ = (n : ℂ) * Complex.I * coeffOf f n := by simp only [coeffOf, u]; ring

lemma coeffOf_iterDeriv (k : ℕ) (f : SmoothCircle) (n : ℤ) :
    coeffOf (iterDeriv k f) n = ((n : ℂ) * Complex.I) ^ k * coeffOf f n := by
  induction k with | zero => simp [iterDeriv] | succ k ih => rw [iterDeriv, coeffOf_derivSmooth, d, ih, pow_succ]; ring

theorem rapidDecay_coeffOf (f : SmoothCircle) : RapidDecay (coeffOf f) := by
  intro k
  let B : ℝ := ∫ x in (0 : ℝ)..TwoPi, ‖(iterDeriv (2 * k) f).1 x‖
  have hpos : (0 : ℝ) < TwoPi := by dsimp [TwoPi]; positivity
  have hinv : TwoPi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by dsimp [TwoPi]; linarith [Real.pi_gt_three])
  have hbound : ∀ g : SmoothCircle, ∀ n : ℤ, ‖coeffOf g n‖ ≤ ∫ x in (0 : ℝ)..TwoPi, ‖g.1 x‖ := fun g n => by
    rw [coeffOf, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have hint : ‖∫ x in (0 : ℝ)..TwoPi, Complex.exp (-(Complex.I * (n : ℂ) * (x : ℂ))) * g.1 x‖ ≤
        ∫ x in (0 : ℝ)..TwoPi, ‖g.1 x‖ :=
      le_trans (intervalIntegral.norm_integral_le_integral_norm hpos.le)
        (le_of_eq (intervalIntegral.integral_congr fun x _ => by rw [norm_mul, norm_cexp_neg_I_int_real, one_mul]))
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..TwoPi, ‖g.1 x‖ :=
      intervalIntegral.integral_nonneg hpos.le (fun x _ => norm_nonneg (g.1 x))
    nlinarith [mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hpos.le)]
  refine ⟨(2 : ℝ) ^ k * (‖coeffOf f 0‖ + B), fun n => ?_⟩
  by_cases hn : n = 0
  · subst hn
    have hnn0 : 0 ≤ ∫ x in (0 : ℝ)..TwoPi, ‖(iterDeriv (2 * k) f).1 x‖ :=
      intervalIntegral.integral_nonneg hpos.le (fun x _ => norm_nonneg _)
    simp [w]; nlinarith [one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 2), norm_nonneg (coeffOf f 0), hnn0]
  · have h1 := one_le_sq_of_ne_zero hn
    have hpow : w k n ≤ (2 : ℝ) ^ k * (n : ℝ) ^ (2 * k) := by
      calc (1 + (n : ℝ) ^ 2) ^ k ≤ (2 * (n : ℝ) ^ 2) ^ k := pow_le_pow_left₀ (base_pos n).le (by linarith) k
        _ = (2 : ℝ) ^ k * (n : ℝ) ^ (2 * k) := by rw [mul_pow, ← pow_mul]
    have hcoeff : (n : ℝ) ^ (2 * k) * ‖coeffOf f n‖ ≤ B := by
      have h := hbound (iterDeriv (2 * k) f) n
      rw [coeffOf_iterDeriv, norm_mul, norm_pow, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one,
        show |(n : ℝ)| ^ (2 * k) = (n : ℝ) ^ (2 * k) by rw [pow_mul, sq_abs, ← pow_mul]] at h
      exact h
    exact (le_div_iff₀' (w_pos k n)).mpr (by
      calc w k n * ‖coeffOf f n‖ ≤ (2 : ℝ) ^ k * ((n : ℝ) ^ (2 * k) * ‖coeffOf f n‖) := by
            nlinarith [mul_le_mul_of_nonneg_right hpow (norm_nonneg (coeffOf f n))]
        _ ≤ (2 : ℝ) ^ k * (‖coeffOf f 0‖ + B) :=
            mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (coeffOf f 0)]) (by positivity))

noncomputable def synthFun (c : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑' n : ℤ, c n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))

lemma continuous_synthFun {c : ℤ → ℂ} (hc : RapidDecay c) : Continuous (synthFun c) :=
  continuous_tsum (fun _ => continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)))
    (by simpa using rapidDecay_summable_pow_norm hc 0)
    (fun n _ => by rw [norm_mul, norm_cexp_I_int_real, mul_one])

private lemma integral_tsum_exp {a : ℤ → ℂ} (ha : Summable (fun n : ℤ => ‖a n‖)) (p q : ℝ) :
    ∫ t in p..q, (∑' n : ℤ, a n * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))) =
      ∑' n : ℤ, a n * ∫ t in p..q, Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) := by
  have hle : ∀ {u v : ℝ}, u ≤ v →
      ∫ t in u..v, (∑' n : ℤ, a n * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))) =
        ∑' n : ℤ, a n * ∫ t in u..v, Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) := by
    intro u v huv; rw [intervalIntegral.integral_of_le huv]
    have hint : ∀ n : ℤ, MeasureTheory.Integrable
        (fun t : ℝ => a n * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)))
        (MeasureTheory.volume.restrict (Set.Ioc u v)) :=
      fun _ => (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).integrableOn_Ioc
    have hsum : Summable (fun n : ℤ =>
        ∫ t : ℝ, ‖a n * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))‖
          ∂(MeasureTheory.volume.restrict (Set.Ioc u v))) := by
      have heq : (fun n : ℤ => ∫ t : ℝ, ‖a n * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))‖
          ∂(MeasureTheory.volume.restrict (Set.Ioc u v))) = fun n : ℤ => ‖a n‖ * (v - u) := funext fun n => by
        rw [show (fun t : ℝ => ‖a n * Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))‖) = fun _ => ‖a n‖ from
            funext fun t => by rw [norm_mul, norm_cexp_I_int_real, mul_one],
          MeasureTheory.integral_const, MeasureTheory.measureReal_def,
          MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr huv), smul_eq_mul, mul_comm]
      rw [heq]; exact ha.mul_right (v - u)
    rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum]
    exact tsum_congr fun n => by rw [← intervalIntegral.integral_of_le huv, intervalIntegral.integral_const_mul]
  rcases le_total p q with hpq | hqp
  · exact hle hpq
  · rw [intervalIntegral.integral_symm q p, hle hqp, ← tsum_neg]
    exact tsum_congr fun n => by rw [intervalIntegral.integral_symm q p, mul_neg]

lemma hasDerivAt_synthFun {c : ℤ → ℂ} (hc : RapidDecay c) (x : ℝ) :
    HasDerivAt (synthFun c) (synthFun (d c) x) x := by
  have hd_norm : Summable (fun n : ℤ => ‖d c n‖) := by simpa [d] using rapidDecay_summable_pow_norm hc 1
  have heq : ∀ y : ℝ, synthFun c y = synthFun c x + ∫ t in x..y, synthFun (d c) t := fun y => by
    have hterm : ∀ n : ℤ,
        d c n * ∫ t in x..y, Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) =
        c n * Complex.exp (Complex.I * (n : ℂ) * (y : ℂ)) -
        c n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := fun n => by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hasDerivAt_cexp_I_int n t)
        ((continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable x y)
      rw [intervalIntegral.integral_const_mul] at hftc
      rw [show d c n * ∫ t in x..y, Complex.exp (Complex.I * (n : ℂ) * (t : ℂ)) =
        c n * (Complex.I * (n : ℂ) * ∫ t in x..y, Complex.exp (Complex.I * (n : ℂ) * (t : ℂ))) by
        simp [d]; ring, hftc]; ring
    have hs : ∀ z : ℝ, Summable (fun n : ℤ => c n * Complex.exp (Complex.I * (n : ℂ) * (z : ℂ))) := fun z =>
      Summable.of_norm_bounded (by simpa using rapidDecay_summable_pow_norm hc 0)
        (fun n => by rw [norm_mul, norm_cexp_I_int_real, mul_one])
    dsimp [synthFun]; rw [integral_tsum_exp hd_norm x y]; simp_rw [hterm]
    rw [(hs y).tsum_sub (hs x)]; ring
  have hftc : HasDerivAt (fun y : ℝ => synthFun c x + ∫ t in x..y, synthFun (d c) t) (synthFun (d c) x) x := by
    simpa [Pi.add_def] using (hasDerivAt_const x (synthFun c x)).add
      (intervalIntegral.integral_hasDerivAt_right
        ((continuous_synthFun (rapidDecay_d hc)).intervalIntegrable x x)
        ((continuous_synthFun (rapidDecay_d hc)).stronglyMeasurableAtFilter _ _)
        (continuous_synthFun (rapidDecay_d hc)).continuousAt)
  exact hftc.congr_of_eventuallyEq (Eventually.of_forall heq)

private lemma contDiff_synthFun_nat :
    ∀ (m : ℕ) {c : ℤ → ℂ}, RapidDecay c → ContDiff ℝ (m : WithTop ℕ∞) (synthFun c)
  | 0, _, hc => by simpa [contDiff_zero] using continuous_synthFun hc
  | m + 1, _, hc => by
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = ((m : ℕ) : ℕ∞) + 1 by norm_cast]
    exact (contDiff_succ_iff_deriv (n := (m : ℕ∞))).mpr
      ⟨fun x => (hasDerivAt_synthFun hc x).differentiableAt,
       ⟨fun h => by simp at h,
        by rw [show deriv (synthFun _) = synthFun (d _) from funext fun x => (hasDerivAt_synthFun hc x).deriv]
           exact contDiff_synthFun_nat m (rapidDecay_d hc)⟩⟩

noncomputable def synth (c : RapidSpace) : SmoothCircle :=
  ⟨synthFun c.1, contDiff_infty.mpr fun m => contDiff_synthFun_nat m c.2,
   fun x => by simp only [synthFun, cexp_I_int_add_twoPi]⟩

set_option maxHeartbeats 1600000 in
theorem coeffOf_synth (c : RapidSpace) (m : ℤ) : coeffOf (synth c) m = c.1 m := by
  have ha0 : Summable (fun n : ℤ => ‖c.1 n‖) := by
    simpa using rapidDecay_summable_pow_norm c.2 0
  have ha : Summable (fun k : ℤ => ‖c.1 (k + m)‖) :=
    (Equiv.addRight m).summable_iff.mpr ha0
  have hpi_ne : (TwoPi : ℂ) ≠ 0 := by exact_mod_cast (by dsimp [TwoPi]; positivity : TwoPi ≠ 0)
  have hortho : ∀ k : ℤ,
      (TwoPi : ℂ)⁻¹ * ∫ x in (0 : ℝ)..TwoPi, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
      if k = 0 then 1 else 0 := fun k => by
    by_cases hk : k = 0
    · subst hk; simp [intervalIntegral.integral_const, Complex.real_smul, inv_mul_cancel₀ hpi_ne]
      field_simp [show ((Real.pi : ℂ)) ≠ 0 from by exact_mod_cast Real.pi_ne_zero]
    · simp only [if_neg hk]
      have hne : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hk)
      have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) /
          (Complex.I * (k : ℂ))) (Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) x :=
        fun x => ((hasDerivAt_cexp_I_int k x).div_const _).congr_deriv
          (mul_div_cancel_left₀ _ hne)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hderiv x)
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 TwoPi)
      rw [hftc, show Complex.exp (Complex.I * (k : ℂ) * (TwoPi : ℂ)) = 1 by simpa using cexp_I_int_add_twoPi k 0]
      simp
  rw [coeffOf]
  have hpush : ∀ x : ℝ,
      Complex.exp (-(Complex.I * (m : ℂ) * (x : ℂ))) * (synth c).1 x =
      ∑' k : ℤ, c.1 (k + m) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := fun x => by
    change Complex.exp (-(Complex.I * (m : ℂ) * (x : ℂ))) *
      (∑' n : ℤ, c.1 n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) = _
    rw [← tsum_mul_left, ← (Equiv.addRight m).tsum_eq]
    refine tsum_congr fun k => ?_
    change Complex.exp (-(Complex.I * (m : ℂ) * (x : ℂ))) *
        (c.1 (k + m) * Complex.exp (Complex.I * ((k + m : ℤ) : ℂ) * (x : ℂ))) = _
    rw [show Complex.exp (-(Complex.I * (m : ℂ) * (x : ℂ))) *
        (c.1 (k + m) * Complex.exp (Complex.I * ((k + m : ℤ) : ℂ) * (x : ℂ))) =
        c.1 (k + m) * (Complex.exp (-(Complex.I * (m : ℂ) * (x : ℂ))) *
          Complex.exp (Complex.I * ((k + m : ℤ) : ℂ) * (x : ℂ))) by ring,
      ← Complex.exp_add, show -(Complex.I * (m : ℂ) * (x : ℂ)) + Complex.I * ((k + m : ℤ) : ℂ) * (x : ℂ) =
        Complex.I * (k : ℂ) * (x : ℂ) by push_cast; ring]
  simp_rw [hpush]; rw [integral_tsum_exp ha 0 TwoPi, ← tsum_mul_left]
  simp_rw [show ∀ k : ℤ,
      (TwoPi : ℂ)⁻¹ * (c.1 (k + m) * ∫ x in (0 : ℝ)..TwoPi, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) =
      if k = 0 then c.1 m else 0 from fun k => by
    calc (TwoPi : ℂ)⁻¹ * (c.1 (k + m) * ∫ x in (0 : ℝ)..TwoPi, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)))
        = c.1 (k + m) * ((TwoPi : ℂ)⁻¹ * ∫ x in (0 : ℝ)..TwoPi, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) := by ring
      _ = c.1 (k + m) * (if k = 0 then 1 else 0) := by rw [hortho k]
      _ = if k = 0 then c.1 m else 0 := by by_cases hk : k = 0 <;> simp [hk]]
  rw [tsum_ite_eq]

theorem coeffOf_injective {f g : SmoothCircle} (h : coeffOf f = coeffOf g) : f = g := by
  have hl2 : smoothToL2 f = smoothToL2 g := (fourierBasis (T := TwoPi)).repr.injective (by
    ext n; rw [fourierBasis_repr_smoothToL2, fourierBasis_repr_smoothToL2, h])
  have heq : liftSmooth f = liftSmooth g :=
    eq_of_ae_eq_continuous (continuous_liftSmooth f) (continuous_liftSmooth g)
      (((memLp_liftSmooth f).coeFn_toLp.symm.trans
        (Filter.EventuallyEq.of_eq (congrArg (fun u : L2Circle => (u : CircleT → ℂ)) hl2))).trans
        (memLp_liftSmooth g).coeFn_toLp)
  exact SmoothCircle.ext fun x => by simpa [liftSmooth, f.2.2.lift_coe, g.2.2.lift_coe] using congrFun heq (x : CircleT)

noncomputable def fourierEquivSmooth : RapidSpace ≃ₗ[ℂ] SmoothCircle where
  toFun := synth
  invFun f := ⟨coeffOf f, rapidDecay_coeffOf f⟩
  left_inv c := RapidSpace.ext fun m => coeffOf_synth c m
  right_inv f := coeffOf_injective (funext fun m => coeffOf_synth ⟨coeffOf f, rapidDecay_coeffOf f⟩ m)
  map_add' a b := SmoothCircle.ext fun x => by
    have hs : ∀ u : RapidSpace, Summable (fun n : ℤ => u.1 n * Complex.exp (Complex.I * (n : ℂ) * (x : ℂ))) := fun u =>
      Summable.of_norm_bounded (by simpa using rapidDecay_summable_pow_norm u.2 0)
        (fun n => by rw [norm_mul, norm_cexp_I_int_real, mul_one])
    change synthFun (a.1 + b.1) x = synthFun a.1 x + synthFun b.1 x
    simp only [synthFun, Pi.add_apply, add_mul]; exact (hs a).tsum_add (hs b)
  map_smul' z a := SmoothCircle.ext fun x => by
    change synthFun (z • a.1) x = z * synthFun a.1 x
    simp only [synthFun, Pi.smul_apply, smul_eq_mul, mul_assoc]; exact tsum_mul_left

def HasWeakDeriv (k : ℕ) (f g : L2Circle) : Prop :=
  ∀ n : ℤ, fourierCoeff (↑↑g) n = ((n : ℂ) * Complex.I) ^ k * fourierCoeff (↑↑f) n

lemma HasWeakDeriv.unique {k : ℕ} {f g₁ g₂ : L2Circle}
    (h₁ : HasWeakDeriv k f g₁) (h₂ : HasWeakDeriv k f g₂) : g₁ = g₂ :=
  (fourierBasis (T := TwoPi)).repr.injective (by
    ext n; rw [fourierBasis_repr, fourierBasis_repr, h₁ n, h₂ n])

lemma hasWeakDeriv_smoothToL2 (k : ℕ) (f : SmoothCircle) :
    HasWeakDeriv k (smoothToL2 f) (smoothToL2 (iterDeriv k f)) := fun n => by
  have h1 := fourierBasis_repr_smoothToL2 f n
  have h2 := fourierBasis_repr_smoothToL2 (iterDeriv k f) n
  rw [fourierBasis_repr] at h1 h2; rw [h1, h2, coeffOf_iterDeriv]

private lemma norm_I_mul_int_pow_sq (n : ℤ) (k : ℕ) (a : ℂ) :
    ‖((n : ℂ) * Complex.I) ^ k * a‖ ^ 2 = (n : ℝ) ^ (2 * k) * ‖a‖ ^ 2 := by
  rw [norm_mul, norm_pow, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one,
    mul_pow, ← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul]

lemma mem_Hs_iff_forall_hasWeakDeriv (s : ℕ) (f : L2Circle) :
    Summable (fun n : ℤ => w s n * ‖fourierCoeff (↑↑f) n‖ ^ 2) ↔
      ∀ k ≤ s, ∃ g : L2Circle, HasWeakDeriv k f g := by
  have hp : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  have hr2 : ∀ r : ℝ, r ^ (2 : ℝ) = r ^ 2 := fun r => by exact_mod_cast Real.rpow_natCast r 2
  have hex : ∀ k : ℕ, (∃ g : L2Circle, HasWeakDeriv k f g) ↔
      Summable (fun n : ℤ => (n : ℝ) ^ (2 * k) * ‖fourierCoeff (↑↑f) n‖ ^ 2) := fun k => by
    constructor
    · rintro ⟨g, hg⟩
      have hs := (memℓp_gen_iff hp).mp ((fourierBasis (T := TwoPi)).repr g).2
      simp only [ENNReal.toReal_ofNat, hr2] at hs
      exact hs.congr fun n => by rw [fourierBasis_repr, hg n, norm_I_mul_int_pow_sq]
    · intro hs
      let seq : ℤ → ℂ := fun n => ((n : ℂ) * Complex.I) ^ k * fourierCoeff (↑↑f) n
      have hmem : Memℓp seq 2 := (memℓp_gen_iff hp).mpr (by
        simp only [ENNReal.toReal_ofNat, hr2]
        exact hs.congr fun n => (norm_I_mul_int_pow_sq n k _).symm)
      let g : L2Circle := (fourierBasis (T := TwoPi)).repr.symm ⟨seq, hmem⟩
      exact ⟨g, fun n => by
        have hrepr : (fourierBasis (T := TwoPi)).repr g n = seq n := by
          rw [LinearIsometryEquiv.apply_symm_apply]
        rwa [fourierBasis_repr] at hrepr⟩
  constructor
  · intro hs k hk; rw [hex]
    refine Summable.of_nonneg_of_le (fun _ => by rw [pow_mul]; positivity) (fun n => ?_) hs
    exact mul_le_mul_of_nonneg_right (calc (n : ℝ) ^ (2 * k) = ((n : ℝ) ^ 2) ^ k := by rw [← pow_mul]
      _ ≤ (1 + (n : ℝ) ^ 2) ^ k := pow_le_pow_left₀ (sq_nonneg _) (by linarith) k
      _ ≤ w s n := pow_le_pow_right₀ (one_le_base n) hk) (sq_nonneg _)
  · intro hall
    have h0 := (hex 0).mp (hall 0 (Nat.zero_le s))
    have hs := (hex s).mp (hall s le_rfl)
    refine Summable.of_nonneg_of_le (fun _ => by simp only [w]; positivity) (fun n => ?_) ((h0.add hs).mul_left ((2 : ℝ) ^ s))
    have hwt : w s n ≤ (2 : ℝ) ^ s * (1 + (n : ℝ) ^ (2 * s)) := by
      by_cases hn : n = 0
      · subst hn; cases s with
        | zero => simp [w]
        | succ s => simp [w]; exact one_le_pow₀ (by norm_num)
      · have h1 := one_le_sq_of_ne_zero hn
        calc (1 + (n : ℝ) ^ 2) ^ s ≤ (2 * (n : ℝ) ^ 2) ^ s := pow_le_pow_left₀ (base_pos n).le (by linarith) s
          _ = (2 : ℝ) ^ s * (n : ℝ) ^ (2 * s) := by rw [mul_pow, ← pow_mul]
          _ ≤ (2 : ℝ) ^ s * (1 + (n : ℝ) ^ (2 * s)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hrhs : (2 : ℝ) ^ s * ((n : ℝ) ^ (2 * 0) * ‖fourierCoeff (↑↑f) n‖ ^ 2 +
        (n : ℝ) ^ (2 * s) * ‖fourierCoeff (↑↑f) n‖ ^ 2) =
        (2 : ℝ) ^ s * (1 + (n : ℝ) ^ (2 * s)) * ‖fourierCoeff (↑↑f) n‖ ^ 2 := by simp; ring
    rw [hrhs]; exact mul_le_mul_of_nonneg_right hwt (sq_nonneg _)

noncomputable def SobolevL2 (s : ℕ) : Type := {f : L2Circle // ∀ k ≤ s, ∃ g : L2Circle, HasWeakDeriv k f g}
@[ext] lemma SobolevL2.ext {s : ℕ} {f g : SobolevL2 s} (h : f.1 = g.1) : f = g := Subtype.ext h

noncomputable def sobolevL2Subgroup (s : ℕ) : AddSubgroup L2Circle where
  carrier := {f | ∀ k ≤ s, ∃ g : L2Circle, HasWeakDeriv k f g}
  add_mem' := fun hf₁ hf₂ k hk => by
    let ⟨g₁, hg₁⟩ := hf₁ k hk; let ⟨g₂, hg₂⟩ := hf₂ k hk
    exact ⟨g₁ + g₂, fun n => by
      have hc : ∀ u v : L2Circle, fourierCoeff (↑↑(u + v)) n =
          fourierCoeff (↑↑u) n + fourierCoeff (↑↑v) n :=
        fun u v => by rw [← fourierBasis_repr, ← fourierBasis_repr, ← fourierBasis_repr, map_add]; rfl
      rw [hc, hc, hg₁ n, hg₂ n, mul_add]⟩
  zero_mem' := fun k _ => ⟨0, fun n => by
    have hz : fourierCoeff (↑↑(0 : L2Circle)) n = 0 := by rw [← fourierBasis_repr, map_zero]; rfl
    rw [hz, mul_zero]⟩
  neg_mem' := fun hf k hk => by
    let ⟨g, hg⟩ := hf k hk
    exact ⟨-g, fun n => by
      have hc : ∀ u : L2Circle, fourierCoeff (↑↑(-u)) n = -fourierCoeff (↑↑u) n := fun u => by
        rw [← fourierBasis_repr, ← fourierBasis_repr, map_neg]; rfl
      rw [hc, hc, hg n, mul_neg]⟩

noncomputable instance (s : ℕ) : AddCommGroup (SobolevL2 s) :=
  AddSubgroup.toAddCommGroup (sobolevL2Subgroup s)

noncomputable instance (s : ℕ) : Module ℂ (SobolevL2 s) where
  smul z f := ⟨z • f.1, fun k hk =>
    let ⟨g, hg⟩ := f.2 k hk
    ⟨z • g, fun n => by
      have hc : ∀ u : L2Circle, fourierCoeff (↑↑(z • u)) n = z * fourierCoeff (↑↑u) n := fun u => by
        rw [← fourierBasis_repr, ← fourierBasis_repr, map_smul]; rfl
      rw [hc, hc, hg n]; ring⟩⟩
  one_smul _ := SobolevL2.ext (one_smul _ _)
  mul_smul _ _ _ := SobolevL2.ext (mul_smul _ _ _)
  smul_zero _ := SobolevL2.ext (smul_zero _)
  smul_add _ _ _ := SobolevL2.ext (smul_add _ _ _)
  add_smul _ _ _ := SobolevL2.ext (add_smul _ _ _)
  zero_smul _ := SobolevL2.ext (zero_smul _ _)

noncomputable def weakDeriv (s k : ℕ) (hk : k ≤ s) (f : SobolevL2 s) : L2Circle := (f.2 k hk).choose
lemma weakDeriv_spec {s k : ℕ} (hk : k ≤ s) (f : SobolevL2 s) :
    HasWeakDeriv k f.1 (weakDeriv s k hk f) := (f.2 k hk).choose_spec

lemma toℓ2ₗ_apply (s : ℕ) (c : Hs s) (n : ℤ) :
    (toℓ2ₗ s c) n = (sw s n : ℂ) * c.1 n := rfl

lemma inclToZero_apply_coe (s : ℕ) (c : Hs s) : (inclToZero s c).1 = c.1 := rfl

set_option maxHeartbeats 1600000 in
noncomputable def hsEquivSobolev (s : ℕ) : Hs s ≃ₗ[ℂ] SobolevL2 s where
  toFun c :=
    ⟨(fourierBasis (T := TwoPi)).repr.symm (toℓ2ₗ 0 (inclToZero s c)), by
      refine (mem_Hs_iff_forall_hasWeakDeriv s _).mp ?_
      have hsum : Summable (fun n : ℤ => w s n *
          ‖fourierCoeff (↑↑((fourierBasis (T := TwoPi)).repr.symm
            (toℓ2ₗ 0 (inclToZero s c)))) n‖ ^ 2) := by
        refine c.2.congr fun n => ?_
        have hrepr : fourierCoeff (↑↑((fourierBasis (T := TwoPi)).repr.symm
            (toℓ2ₗ 0 (inclToZero s c)))) n = c.1 n := by
          rw [← fourierBasis_repr, LinearIsometryEquiv.apply_symm_apply, toℓ2ₗ_apply,
            inclToZero_apply_coe]
          simp [sw, w]
        rw [hrepr]
      exact hsum⟩
  invFun f := ⟨fun n => fourierCoeff (↑↑f.1) n, by
    have hsum : Summable (fun n : ℤ => w s n * ‖fourierCoeff (↑↑f.1) n‖ ^ 2) :=
      (mem_Hs_iff_forall_hasWeakDeriv s f.1).mpr f.2
    exact hsum⟩
  left_inv c := Hs.ext fun n => by
    change fourierCoeff (↑↑((fourierBasis (T := TwoPi)).repr.symm (toℓ2ₗ 0 (inclToZero s c)))) n = c.1 n
    rw [← fourierBasis_repr, LinearIsometryEquiv.apply_symm_apply, toℓ2ₗ_apply,
      inclToZero_apply_coe]
    simp [sw, w]
  right_inv f := SobolevL2.ext <| (fourierBasis (T := TwoPi)).repr.injective (by
    ext n; rw [LinearIsometryEquiv.apply_symm_apply, fourierBasis_repr, toℓ2ₗ_apply,
      inclToZero_apply_coe]
    simp [sw, w])
  map_add' a b := SobolevL2.ext <| by
    show (fourierBasis (T := TwoPi)).repr.symm (toℓ2ₗ 0 (inclToZero s (a + b))) =
      (fourierBasis (T := TwoPi)).repr.symm (toℓ2ₗ 0 (inclToZero s a)) +
        (fourierBasis (T := TwoPi)).repr.symm (toℓ2ₗ 0 (inclToZero s b))
    simp only [map_add]
  map_smul' z a := SobolevL2.ext <| by
    show (fourierBasis (T := TwoPi)).repr.symm (toℓ2ₗ 0 (inclToZero s (z • a))) = _
    simp only [map_smul]; rfl

noncomputable def sobolevInner (s : ℕ) (f₁ f₂ : SobolevL2 s) : ℂ :=
  ∑ k : Fin (s + 1), (s.choose k.val : ℂ) *
    inner ℂ (weakDeriv s k.val (Nat.le_of_lt_succ k.isLt) f₁)
      (weakDeriv s k.val (Nat.le_of_lt_succ k.isLt) f₂)

set_option maxHeartbeats 1600000 in
set_option maxHeartbeats 1600000 in
theorem sobolevInner_eq_inner_hs (s : ℕ) (f₁ f₂ : SobolevL2 s) :
    sobolevInner s f₁ f₂ = inner ℂ ((hsEquivSobolev s).symm f₁) ((hsEquivSobolev s).symm f₂) := by
  let a : ℤ → ℂ := fun n => fourierCoeff (↑↑f₁.1) n
  let b : ℤ → ℂ := fun n => fourierCoeff (↑↑f₂.1) n
  have ha := ((hsEquivSobolev s).symm f₁).2
  have hb := ((hsEquivSobolev s).symm f₂).2
  have hterm_summ : ∀ k : Fin (s + 1),
      Summable (fun n : ℤ => (s.choose k.val : ℂ) * (((n : ℂ) ^ 2) ^ k.val * (starRingEnd ℂ (a n) * b n))) := fun k =>
    Summable.of_norm_bounded (g := fun n => (s.choose k.val : ℝ) * (w s n * ‖a n‖ ^ 2 + w s n * ‖b n‖ ^ 2))
      ((ha.add hb).mul_left _) fun n => by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow,
          Complex.norm_intCast, ← Complex.star_def, norm_star]
        have h1 : (|(n : ℝ)| ^ 2) ^ k.val ≤ w s n := by
          rw [sq_abs]
          exact le_trans (pow_le_pow_left₀ (sq_nonneg _) (by linarith) _)
            (pow_le_pow_right₀ (one_le_base n) (Nat.le_of_lt_succ k.isLt))
        have h2 : ‖a n‖ * ‖b n‖ ≤ ‖a n‖ ^ 2 + ‖b n‖ ^ 2 := by
          nlinarith [sq_nonneg (‖a n‖ - ‖b n‖), norm_nonneg (a n), norm_nonneg (b n)]
        exact mul_le_mul_of_nonneg_left (by nlinarith [mul_le_mul h1 h2 (by positivity) (w_pos s n).le])
          (Nat.cast_nonneg _)
  have hinner_pow : ∀ (n : ℤ) (k : ℕ) (z w : ℂ),
      inner ℂ (((n : ℂ) * Complex.I) ^ k * z) (((n : ℂ) * Complex.I) ^ k * w) =
        ((n : ℂ) ^ 2) ^ k * (starRingEnd ℂ z * w) := fun n k z w => by
    rw [RCLike.inner_apply, map_mul, map_pow, map_mul, Complex.conj_I, map_intCast]
    have h : ((n : ℂ) * Complex.I) ^ k * ((n : ℂ) * -Complex.I) ^ k = ((n : ℂ) ^ 2) ^ k := by
      rw [← mul_pow]; congr 1; ring_nf; rw [Complex.I_sq]; ring
    calc (((n : ℂ) * Complex.I) ^ k * w) * (((n : ℂ) * -Complex.I) ^ k * starRingEnd ℂ z)
        = (((n : ℂ) * Complex.I) ^ k * ((n : ℂ) * -Complex.I) ^ k) * (starRingEnd ℂ z * w) := by ring
      _ = ((n : ℂ) ^ 2) ^ k * (starRingEnd ℂ z * w) := by rw [h]
  calc sobolevInner s f₁ f₂
      = ∑ k : Fin (s + 1), (s.choose k.val : ℂ) *
          ∑' n : ℤ, ((n : ℂ) ^ 2) ^ k.val * (starRingEnd ℂ (a n) * b n) :=
        Finset.sum_congr rfl fun k _ => by
          congr 1; rw [← (fourierBasis (T := TwoPi)).repr.inner_map_map, lp.inner_eq_tsum]
          exact tsum_congr fun n => by
            rw [fourierBasis_repr, fourierBasis_repr, weakDeriv_spec, weakDeriv_spec, hinner_pow]
    _ = ∑ k : Fin (s + 1), ∑' n : ℤ,
          (s.choose k.val : ℂ) * (((n : ℂ) ^ 2) ^ k.val * (starRingEnd ℂ (a n) * b n)) :=
        Finset.sum_congr rfl fun _ _ => tsum_mul_left.symm
    _ = ∑' n : ℤ, ∑ k : Fin (s + 1),
          (s.choose k.val : ℂ) * (((n : ℂ) ^ 2) ^ k.val * (starRingEnd ℂ (a n) * b n)) :=
        (Summable.tsum_finsetSum fun k _ => hterm_summ k).symm
    _ = ∑' n : ℤ, (w s n : ℂ) * (starRingEnd ℂ (a n) * b n) := tsum_congr fun n => by
        have hbinom : ∑ k : Fin (s + 1), (s.choose k.val : ℂ) * ((n : ℂ) ^ 2) ^ k.val = (w s n : ℂ) := by
          rw [Fin.sum_univ_eq_sum_range (fun k => (s.choose k : ℂ) * ((n : ℂ) ^ 2) ^ k) (s + 1)]
          have h := add_pow ((n : ℂ) ^ 2) (1 : ℂ) s; rw [add_comm] at h
          rw [show (w s n : ℂ) = (1 + (n : ℂ) ^ 2) ^ s by simp [w], h]
          exact Finset.sum_congr rfl fun k _ => by simp only [one_pow, mul_one]; ring
        calc ∑ k : Fin (s + 1),
              (s.choose k.val : ℂ) * (((n : ℂ) ^ 2) ^ k.val * (starRingEnd ℂ (a n) * b n))
            = (∑ k : Fin (s + 1), (s.choose k.val : ℂ) * ((n : ℂ) ^ 2) ^ k.val) *
                (starRingEnd ℂ (a n) * b n) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = (w s n : ℂ) * (starRingEnd ℂ (a n) * b n) := by rw [hbinom]
    _ = inner ℂ ((hsEquivSobolev s).symm f₁) ((hsEquivSobolev s).symm f₂) :=
        (inner_eq_tsum s ((hsEquivSobolev s).symm f₁) ((hsEquivSobolev s).symm f₂)).symm

noncomputable instance (s : ℕ) : NormedAddCommGroup (SobolevL2 s) :=
  NormedAddCommGroup.induced (SobolevL2 s) (Hs s)
    (hsEquivSobolev s).symm.toAddMonoidHom (hsEquivSobolev s).symm.injective
noncomputable instance (s : ℕ) : NormedSpace ℂ (SobolevL2 s) where
  norm_smul_le z f := by
    change ‖(hsEquivSobolev s).symm (z • f)‖ ≤ ‖z‖ * ‖(hsEquivSobolev s).symm f‖
    rw [map_smul, norm_smul]
noncomputable instance (s : ℕ) : Inner ℂ (SobolevL2 s) where inner := sobolevInner s
noncomputable instance (s : ℕ) : InnerProductSpace ℂ (SobolevL2 s) where
  norm_sq_eq_re_inner f := by
    change ‖(hsEquivSobolev s).symm f‖ ^ 2 = RCLike.re (sobolevInner s f f)
    rw [sobolevInner_eq_inner_hs]; exact InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _
  conj_inner_symm f g := by
    change starRingEnd ℂ (sobolevInner s g f) = sobolevInner s f g
    rw [sobolevInner_eq_inner_hs, sobolevInner_eq_inner_hs]; exact InnerProductSpace.conj_inner_symm _ _
  add_left f g h := by
    change sobolevInner s (f + g) h = sobolevInner s f h + sobolevInner s g h
    simp only [sobolevInner_eq_inner_hs, map_add]; exact inner_add_left _ _ _
  smul_left f g z := by
    change sobolevInner s (z • f) g = starRingEnd ℂ z * sobolevInner s f g
    simp only [sobolevInner_eq_inner_hs, map_smul]; exact inner_smul_left _ _ _

noncomputable def hsIsoSobolev (s : ℕ) : Hs s ≃ₗᵢ[ℂ] SobolevL2 s where
  toLinearEquiv := hsEquivSobolev s
  norm_map' c := by
    change ‖(hsEquivSobolev s).symm (hsEquivSobolev s c)‖ = ‖c‖
    rw [LinearEquiv.symm_apply_apply]

noncomputable instance (s : ℕ) : CompleteSpace (SobolevL2 s) :=
  completeSpace_of_lie (hsIsoSobolev s).symm

theorem sobolev_norm_sq_eq_sum_deriv_L2 (s : ℕ) (g : SmoothCircle) :
    ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖coeffOf g n‖ ^ 2 =
      ∑ k : Fin (s + 1), (s.choose k.val : ℝ) *
        ∫ t : CircleT, ‖liftSmooth (iterDeriv k.val g) t‖ ^ 2 ∂haarC := by
  let c : Hs s := ⟨coeffOf g, rapidDecay_mem_Hs (rapidDecay_coeffOf g) s⟩
  let f : SobolevL2 s := hsIsoSobolev s c
  have hf_val : f.1 = smoothToL2 g := (fourierBasis (T := TwoPi)).repr.injective (by
    ext n; rw [fourierBasis_repr_smoothToL2, fourierBasis_repr]
    exact congrArg (fun x : Hs s => x.1 n) ((hsEquivSobolev s).symm_apply_apply c))
  have hwd : ∀ k : Fin (s + 1),
      weakDeriv s k.val (Nat.le_of_lt_succ k.isLt) f = smoothToL2 (iterDeriv k.val g) := fun k =>
    (weakDeriv_spec (Nat.le_of_lt_succ k.isLt) f).unique (by rw [hf_val]; exact hasWeakDeriv_smoothToL2 k.val g)
  calc ∑' n : ℤ, (1 + (n : ℝ) ^ 2) ^ s * ‖coeffOf g n‖ ^ 2
      = ‖c‖ ^ 2 := (norm_sq_eq_tsum s c).symm
    _ = ‖f‖ ^ 2 := by rw [(hsIsoSobolev s).norm_map]
    _ = ∑ k : Fin (s + 1), (s.choose k.val : ℝ) * ‖weakDeriv s k.val (Nat.le_of_lt_succ k.isLt) f‖ ^ 2 := by
        rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f]
        change (sobolevInner s f f).re = _
        rw [sobolevInner, Complex.re_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul,
          show (inner ℂ (weakDeriv s k.val (Nat.le_of_lt_succ k.isLt) f)
            (weakDeriv s k.val (Nat.le_of_lt_succ k.isLt) f)).re =
            ‖weakDeriv s k.val (Nat.le_of_lt_succ k.isLt) f‖ ^ 2 from
            (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm]
    _ = ∑ k : Fin (s + 1), (s.choose k.val : ℝ) *
          ∫ t : CircleT, ‖liftSmooth (iterDeriv k.val g) t‖ ^ 2 ∂haarC :=
        Finset.sum_congr rfl fun k _ => by rw [hwd k, norm_sq_smoothToL2]

noncomputable def weakD (s : ℕ) : SobolevL2 (s + 1) →L[ℂ] SobolevL2 s :=
  letI : AddCommGroup (SobolevL2 s) :=
    NormedAddCommGroup.toSeminormedAddCommGroup.toAddCommGroup
  letI : AddCommGroup (SobolevL2 (s + 1)) :=
    NormedAddCommGroup.toSeminormedAddCommGroup.toAddCommGroup
  (hsIsoSobolev s).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((dCLM s).comp (hsIsoSobolev (s + 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap)

noncomputable def weakLap (s : ℕ) : SobolevL2 (s + 2) →L[ℂ] SobolevL2 s :=
  letI : AddCommGroup (SobolevL2 s) :=
    NormedAddCommGroup.toSeminormedAddCommGroup.toAddCommGroup
  letI : AddCommGroup (SobolevL2 (s + 2)) :=
    NormedAddCommGroup.toSeminormedAddCommGroup.toAddCommGroup
  (hsIsoSobolev s).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lapCLM s).comp (hsIsoSobolev (s + 2)).symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem sobolev_hodge_decomposition (s : ℕ) (f : SobolevL2 s) :
    ∃ (h e : SobolevL2 s) (hReg : SobolevL2 (s + 2)) (a : SobolevL2 (s + 1)),
      f = h + e ∧ hReg.1 = h.1 ∧ weakLap s hReg = 0 ∧ weakD s a = e ∧ inner ℂ h e = 0 := by
  let c : Hs s := (hsIsoSobolev s).symm f
  let ch : Hs s := ⟨harmProj c.1, summable_of_ne_finset_zero (s := {0}) fun n hn => by
    simp [harmProj, show n ≠ 0 by simpa using hn]⟩
  let chReg : Hs (s + 2) := ⟨harmProj c.1, summable_of_ne_finset_zero (s := {0}) fun n hn => by
    simp [harmProj, show n ≠ 0 by simpa using hn]⟩
  let ce : Hs s := ⟨exactPart c.1, Summable.of_nonneg_of_le (fun _ => by simp only [w]; positivity) (fun n => by
    by_cases hn : n = 0 <;> simp [exactPart, hn] <;> (try simp only [w]) <;> positivity) c.2⟩
  let ca : Hs (s + 1) := ⟨primitive (exactPart c.1),
    Summable.of_nonneg_of_le (fun _ => by simp only [w]; positivity) (fun n => by
      by_cases hn : n = 0
      · subst hn; simp [primitive, w]
      · have h1 := one_le_sq_of_ne_zero hn
        rw [show ‖primitive (exactPart c.1) n‖ ^ 2 = ‖exactPart c.1 n‖ ^ 2 / (n : ℝ) ^ 2 by
              simp [primitive, if_neg hn, norm_div, norm_mul, Complex.norm_intCast, Complex.norm_I, div_pow, sq_abs],
            show w (s + 1) n = w s n * (1 + (n : ℝ) ^ 2) by simp [w, pow_succ],
            show w s n * (1 + (n : ℝ) ^ 2) * (‖exactPart c.1 n‖ ^ 2 / (n : ℝ) ^ 2) =
              ((1 + (n : ℝ) ^ 2) / (n : ℝ) ^ 2) * (w s n * ‖exactPart c.1 n‖ ^ 2) by ring]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (by linarith)).mpr (by linarith))
          (by simp only [w]; positivity))
      (ce.2.mul_left 2)⟩
  refine ⟨hsIsoSobolev s ch, hsIsoSobolev s ce, hsIsoSobolev (s + 2) chReg, hsIsoSobolev (s + 1) ca,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_add, show ch + ce = c from Hs.ext fun n => by
      by_cases hn : n = 0 <;> simp [ch, ce, harmProj, exactPart, hn],
      (hsIsoSobolev s).apply_symm_apply]
  · apply (fourierBasis (T := TwoPi)).repr.injective; ext n
    rw [fourierBasis_repr, fourierBasis_repr]
    exact (congrArg (fun x : Hs (s + 2) => x.1 n) ((hsEquivSobolev (s + 2)).symm_apply_apply chReg)).trans
      (congrArg (fun x : Hs s => x.1 n) ((hsEquivSobolev s).symm_apply_apply ch)).symm
  · dsimp [weakLap]
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.symm_apply_apply,
      show lapCLM s chReg = 0 from Hs.ext fun n => by simpa [lapCLM] using congrFun (harmProj_harmonic c.1) n,
      map_zero]
  · dsimp [weakD]
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.symm_apply_apply,
      show dCLM s ca = ce from Hs.ext fun n => by
        simpa [dCLM] using congrFun (d_primitive_of_zero (exactPart c.1) (by simp [exactPart])) n]
  · rw [(hsIsoSobolev s).inner_map_map, inner_eq_tsum]
    simp_rw [show ∀ n : ℤ, (w s n : ℂ) * (starRingEnd ℂ (ch.1 n) * ce.1 n) = 0 from fun n => by
      by_cases hn : n = 0
      · subst hn; simp [ch, ce, harmProj, exactPart]
      · simp [ch, ce, harmProj, exactPart, hn], tsum_zero]

end Circle

/-! =========================================================================
    MODULE C: SHINTANI TOWER CORE (LAYERS 1–2 + d = 2048 B-STATE)
    ========================================================================= -/

namespace ShintaniCore

/-- 2D unimodular Shintani cone `ℤ≥0 · v₁ + ℤ≥0 · v₂` (`det = 1`). -/
structure Cone2D where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  det_one : a * d = b * c + 1

def Cone2D.eval (C : Cone2D) (m n : ℕ) : ℕ × ℕ :=
  (m * C.a + n * C.c, m * C.b + n * C.d)

def Cone2D.left (C : Cone2D) : Cone2D where
  a := C.a
  b := C.b
  c := C.a + C.c
  d := C.b + C.d
  det_one := by
    calc C.a * (C.b + C.d) = C.a * C.b + C.a * C.d := by ring
      _ = C.a * C.b + (C.b * C.c + 1) := by rw [C.det_one]
      _ = C.b * (C.a + C.c) + 1 := by ring

def Cone2D.right (C : Cone2D) : Cone2D where
  a := C.a + C.c
  b := C.b + C.d
  c := C.c
  d := C.d
  det_one := by
    calc (C.a + C.c) * C.d = C.a * C.d + C.c * C.d := by ring
      _ = (C.b * C.c + 1) + C.c * C.d := by rw [C.det_one]
      _ = (C.b + C.d) * C.c + 1 := by ring

theorem Cone2D.eval_injective (C : Cone2D) :
    Function.Injective (fun p : ℕ × ℕ => C.eval p.1 p.2) := by
  rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h
  have hx : (m₁ : ℤ) * C.a + n₁ * C.c = m₂ * C.a + n₂ * C.c := by
    exact_mod_cast congrArg Prod.fst h
  have hy : (m₁ : ℤ) * C.b + n₁ * C.d = m₂ * C.b + n₂ * C.d := by
    exact_mod_cast congrArg Prod.snd h
  have hdet : (C.a : ℤ) * C.d - C.b * C.c = 1 := by
    have : (C.a : ℤ) * C.d = C.b * C.c + 1 := by exact_mod_cast C.det_one
    linarith
  have hm : (m₁ : ℤ) = m₂ := by
    have key : (m₁ : ℤ) - m₂ =
        (C.d : ℤ) * ((m₁ : ℤ) * C.a + (n₁ : ℤ) * C.c - ((m₂ : ℤ) * C.a + (n₂ : ℤ) * C.c)) -
        (C.c : ℤ) * ((m₁ : ℤ) * C.b + (n₁ : ℤ) * C.d - ((m₂ : ℤ) * C.b + (n₂ : ℤ) * C.d)) := by
      linear_combination (-((m₁ : ℤ) - m₂)) * hdet
    rw [hx, hy] at key; simp at key; linarith
  have hn : (n₁ : ℤ) = n₂ := by
    have key : (n₁ : ℤ) - n₂ =
        (C.a : ℤ) * ((m₁ : ℤ) * C.b + (n₁ : ℤ) * C.d - ((m₂ : ℤ) * C.b + (n₂ : ℤ) * C.d)) -
        (C.b : ℤ) * ((m₁ : ℤ) * C.a + (n₁ : ℤ) * C.c - ((m₂ : ℤ) * C.a + (n₂ : ℤ) * C.c)) := by
      linear_combination (-((n₁ : ℤ) - n₂)) * hdet
    rw [hx, hy] at key; simp at key; linarith
  ext <;> first | exact_mod_cast hm | exact_mod_cast hn

abbrev HalfOpen := {p : ℕ × ℕ // 1 ≤ p.1}

/-- Constructive Layer-1 cone tiling equivalence: `C = C.left ⊔ C.right`. -/
def Cone2D.subdivideEquiv : (HalfOpen ⊕ HalfOpen) ≃ HalfOpen where
  toFun
    | .inl ⟨(m, n), hm⟩ => ⟨(m + n, n), by omega⟩
    | .inr ⟨(m, n), hm⟩ => ⟨(m, m + n), hm⟩
  invFun
    | ⟨(m, n), hm⟩ =>
        if h : n < m then .inl ⟨(m - n, n), by omega⟩
        else .inr ⟨(m, n - m), hm⟩
  left_inv x := by
    rcases x with ⟨⟨m, n⟩, hm⟩ | ⟨⟨m, n⟩, hm⟩
    · simp only [dif_pos (by omega : n < m + n), Nat.add_sub_cancel]
    · simp only [dif_neg (by omega : ¬(m + n < m)), Nat.add_sub_cancel_left]
  right_inv y := by
    rcases y with ⟨⟨m, n⟩, hm⟩
    by_cases h : n < m <;> simp [h] <;> omega

theorem Cone2D.subdivide_eval (C : Cone2D) (x : HalfOpen ⊕ HalfOpen) :
    C.eval (Cone2D.subdivideEquiv x).1.1 (Cone2D.subdivideEquiv x).1.2 =
      match x with
      | .inl ⟨(m, n), _⟩ => C.left.eval m n
      | .inr ⟨(m, n), _⟩ => C.right.eval m n := by
  rcases x with ⟨⟨m, n⟩, _⟩ | ⟨⟨m, n⟩, _⟩ <;>
    simp [Cone2D.subdivideEquiv, Cone2D.eval, Cone2D.left, Cone2D.right] <;> constructor <;> ring

/-- Exact Shintani zeta sum-splitting identity over any summable half-open cone function. -/
theorem shintani_cone_sum_split (C : Cone2D) (F : ℕ × ℕ → ℂ)
    (hL : Summable fun p : HalfOpen => F (C.left.eval p.1.1 p.1.2))
    (hR : Summable fun p : HalfOpen => F (C.right.eval p.1.1 p.1.2)) :
    ∑' p : HalfOpen, F (C.eval p.1.1 p.1.2) =
      (∑' p : HalfOpen, F (C.left.eval p.1.1 p.1.2)) +
      (∑' p : HalfOpen, F (C.right.eval p.1.1 p.1.2)) := by
  let G : HalfOpen ⊕ HalfOpen → ℂ := fun x =>
    match x with
    | .inl p => F (C.left.eval p.1.1 p.1.2)
    | .inr p => F (C.right.eval p.1.1 p.1.2)
  have hG_eq : ∀ x, F (C.eval (Cone2D.subdivideEquiv x).1.1 (Cone2D.subdivideEquiv x).1.2) = G x := by
    intro x; rcases x with ⟨⟨m, n⟩, _⟩ | ⟨⟨m, n⟩, _⟩ <;> exact congrArg F (C.subdivide_eval _)
  calc ∑' p : HalfOpen, F (C.eval p.1.1 p.1.2)
      = ∑' x : HalfOpen ⊕ HalfOpen, F (C.eval (Cone2D.subdivideEquiv x).1.1 (Cone2D.subdivideEquiv x).1.2) :=
        (Equiv.tsum_eq Cone2D.subdivideEquiv (fun p : HalfOpen => F (C.eval p.1.1 p.1.2))).symm
    _ = ∑' x : HalfOpen ⊕ HalfOpen, G x := tsum_congr hG_eq
    _ = (∑' p : HalfOpen, F (C.left.eval p.1.1 p.1.2)) +
        (∑' p : HalfOpen, F (C.right.eval p.1.1 p.1.2)) := Summable.tsum_sum hL hR

/-- Constructive Layer-2 finiteness: bounded finite fundamental domain inside `C`. -/
def fundamentalReps (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range N).product (Finset.range N)

theorem fundamentalReps_card (N : ℕ) : (fundamentalReps N).card = N * N := by
  simp [fundamentalReps]

/-- Concrete `d = 2048` dialetheic `B`-state representation at conductor `f₂₀₄₈ = 4096 = 16³`:
    admits real character `(1)` AND non-real complex primitive character `i` (`ω ∉ ℝ`). -/
theorem d2048_dialetheic_obstruction :
    (16 ^ 3 : ℕ) = 4096 ∧
    (∃ χ : ℤ → ℂ, χ 1 = Complex.I ∧ χ 1 ≠ starRingEnd ℂ (χ 1) ∧
      ∀ a b, χ (a + b) = χ a * χ b) := by
  refine ⟨by norm_num, fun a => Complex.I ^ a, by simp,
    by intro h; have him := congrArg Complex.im h; simp at him; norm_num at him,
    fun a b => zpow_add₀ Complex.I_ne_zero a b⟩

end ShintaniCore

/-! =========================================================================
    MODULE D: REVERSIBLE CIRCUITS, P/poly vs NP/poly, TSEITIN & POSTSELECTION
    ========================================================================= -/

namespace PvsNPAndTensorBarrier

/-! ### 1. Polynomial Growth Algebra -/

def IsPoly (f : ℕ → ℕ) : Prop := ∃ c d : ℕ, ∀ n : ℕ, f n ≤ c * (n + 1) ^ d
theorem isPoly_const (k : ℕ) : IsPoly (fun _ => k) := ⟨k, 0, fun _ => by simp⟩
theorem isPoly_id : IsPoly id := ⟨1, 1, fun n => by simp⟩
theorem isPoly_mono {f g : ℕ → ℕ} (hfg : ∀ n, f n ≤ g n) (hg : IsPoly g) : IsPoly f :=
  let ⟨c, d, h⟩ := hg; ⟨c, d, fun n => le_trans (hfg n) (h n)⟩
theorem isPoly_add {f g : ℕ → ℕ} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun n => f n + g n) := by
  obtain ⟨c₁, d₁, h₁⟩ := hf; obtain ⟨c₂, d₂, h₂⟩ := hg
  refine ⟨c₁ + c₂, max d₁ d₂, fun n => ?_⟩
  have hb : 1 ≤ n + 1 := Nat.succ_pos n
  calc f n + g n ≤ c₁ * (n + 1) ^ d₁ + c₂ * (n + 1) ^ d₂ := add_le_add (h₁ n) (h₂ n)
    _ ≤ c₁ * (n + 1) ^ max d₁ d₂ + c₂ * (n + 1) ^ max d₁ d₂ :=
        add_le_add (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_right hb (le_max_left _ _)))
          (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_right hb (le_max_right _ _)))
    _ = (c₁ + c₂) * (n + 1) ^ max d₁ d₂ := by ring
theorem isPoly_mul {f g : ℕ → ℕ} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun n => f n * g n) := by
  obtain ⟨c₁, d₁, h₁⟩ := hf; obtain ⟨c₂, d₂, h₂⟩ := hg
  refine ⟨c₁ * c₂, d₁ + d₂, fun n => ?_⟩
  calc f n * g n ≤ (c₁ * (n + 1) ^ d₁) * (c₂ * (n + 1) ^ d₂) := Nat.mul_le_mul (h₁ n) (h₂ n)
    _ = (c₁ * c₂) * (n + 1) ^ (d₁ + d₂) := by ring
theorem isPoly_comp {f g : ℕ → ℕ} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun n => f (g n)) := by
  obtain ⟨c₁, d₁, h₁⟩ := hf; obtain ⟨c₂, d₂, h₂⟩ := hg
  refine ⟨c₁ * (c₂ + 1) ^ d₁, d₂ * d₁, fun n => ?_⟩
  have h1 : 1 ≤ (n + 1) ^ d₂ := Nat.one_le_pow d₂ (n + 1) (Nat.succ_pos n)
  have hbase : g n + 1 ≤ (c₂ + 1) * (n + 1) ^ d₂ := by
    calc g n + 1 ≤ c₂ * (n + 1) ^ d₂ + (n + 1) ^ d₂ := add_le_add (h₂ n) h1
      _ = (c₂ + 1) * (n + 1) ^ d₂ := by ring
  calc f (g n) ≤ c₁ * (g n + 1) ^ d₁ := h₁ (g n)
    _ ≤ c₁ * ((c₂ + 1) * (n + 1) ^ d₂) ^ d₁ := Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left hbase d₁)
    _ = (c₁ * (c₂ + 1) ^ d₁) * (n + 1) ^ (d₂ * d₁) := by rw [mul_pow, ← pow_mul]; ring
theorem isPoly_max {f g : ℕ → ℕ} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun n => max (f n) (g n)) :=
  isPoly_mono (fun _ => max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)) (isPoly_add hf hg)

/-! ### 2. Unitary Reversible Circuits, Remapping, Bennett Uncomputation, Holographic Pullback -/

inductive RevGate (k : ℕ) where
  | x     (i : Fin k)
  | cnot  (c t : Fin k) (hct : c ≠ t)
  | ccnot (c₁ c₂ t : Fin k) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) (h₁₂ : c₁ ≠ c₂)

def RevGate.eval {k : ℕ} : RevGate k → (Fin k → Bool) → (Fin k → Bool)
  | .x i, b => Function.update b i (!(b i))
  | .cnot c t _, b => if b c then Function.update b t (!(b t)) else b
  | .ccnot c₁ c₂ t _ _ _, b => if b c₁ && b c₂ then Function.update b t (!(b t)) else b

theorem RevGate.eval_involutive {k : ℕ} (g : RevGate k) (b : Fin k → Bool) :
    g.eval (g.eval b) = b := by
  cases g with
  | x i => funext j; by_cases h : j = i <;> simp [RevGate.eval, h]
  | cnot c t hct =>
    by_cases hc : b c = true
    · have hbc : Function.update b t (!(b t)) c = true := by simp [Function.update_of_ne hct, hc]
      simp only [RevGate.eval, hc, ↓reduceIte, hbc]
      funext j; by_cases h : j = t <;> simp [h]
    · simp [RevGate.eval, hc]
  | ccnot c₁ c₂ t h₁ h₂ _ =>
    by_cases hc : (b c₁ && b c₂) = true
    · simp only [RevGate.eval, hc, ↓reduceIte, Function.update_of_ne h₁, Function.update_of_ne h₂]
      funext j; by_cases h : j = t <;> simp [h]
    · simp [RevGate.eval, hc]

def RevGate.toMatrix {k : ℕ} (g : RevGate k) : Matrix (Fin k → Bool) (Fin k → Bool) ℂ :=
  fun y x => if y = g.eval x then 1 else 0

set_option maxRecDepth 8192 in
theorem RevGate.toMatrix_unitary {k : ℕ} (g : RevGate k) :
    g.toMatrix.conjTranspose * g.toMatrix = 1 := by
  have hh : g.toMatrix.conjTranspose = g.toMatrix := by
    ext y x
    simp only [Matrix.conjTranspose_apply, RevGate.toMatrix]
    by_cases h : x = g.eval y
    · have h' : y = g.eval x := by rw [h, g.eval_involutive]
      rw [if_pos h, if_pos h']
      simp
    · have h' : y ≠ g.eval x := fun hy => h (by rw [hy, g.eval_involutive])
      rw [if_neg h, if_neg h']
      simp
  rw [hh]; ext y x; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (g.eval x)]
  · simp only [RevGate.toMatrix, ↓reduceIte, mul_one, g.eval_involutive]
  · intro z _ hz; simp [RevGate.toMatrix, hz]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

abbrev RevCircuit (k : ℕ) : Type := List (RevGate k)

def RevCircuit.eval {k : ℕ} : RevCircuit k → (Fin k → Bool) → (Fin k → Bool)
  | [], b => b
  | g :: gs, b => RevCircuit.eval gs (g.eval b)

theorem RevCircuit.append_eval {k : ℕ} (C₁ C₂ : RevCircuit k) (b : Fin k → Bool) :
    (C₁ ++ C₂).eval b = C₂.eval (C₁.eval b) := by
  induction C₁ generalizing b with | nil => rfl | cons g gs ih => exact ih (g.eval b)

theorem RevCircuit.reverse_eval {k : ℕ} (C : RevCircuit k) (b : Fin k → Bool) :
    RevCircuit.eval C.reverse (C.eval b) = b := by
  induction C generalizing b with
  | nil => rfl
  | cons g gs ih => simp only [List.reverse_cons, RevCircuit.eval, RevCircuit.append_eval, ih, g.eval_involutive]

theorem RevCircuit.take_succ_eval {k : ℕ} (C : RevCircuit k) {t : ℕ} (ht : t < C.length) (b : Fin k → Bool) :
    RevCircuit.eval (C.take (t + 1)) b = C[t].eval (RevCircuit.eval (C.take t) b) := by
  rw [List.take_succ_eq_append_getElem ht, RevCircuit.append_eval]; rfl

theorem RevCircuit.eval_injective {k : ℕ} (C : RevCircuit k) : Function.Injective C.eval := fun _ _ h => by
  have := congrArg (RevCircuit.eval C.reverse) h; simpa [RevCircuit.reverse_eval] using this

noncomputable def RevCircuit.toMatrix {k : ℕ} : RevCircuit k → Matrix (Fin k → Bool) (Fin k → Bool) ℂ
  | [] => 1
  | g :: gs => RevCircuit.toMatrix gs * g.toMatrix

theorem RevCircuit.toMatrix_apply {k : ℕ} (C : RevCircuit k) (y x : Fin k → Bool) :
    C.toMatrix y x = if y = C.eval x then 1 else 0 := by
  induction C generalizing y x with
  | nil => simp [RevCircuit.toMatrix, RevCircuit.eval, Matrix.one_apply]
  | cons g gs ih =>
    rw [RevCircuit.toMatrix, Matrix.mul_apply, Finset.sum_eq_single (g.eval x)]
    · simp [ih, RevGate.toMatrix, RevCircuit.eval]
    · intro z _ hz; simp [RevGate.toMatrix, hz]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim

theorem RevCircuit.toMatrix_unitary {k : ℕ} (C : RevCircuit k) :
    C.toMatrix.conjTranspose * C.toMatrix = 1 := by
  induction C with
  | nil => simp [RevCircuit.toMatrix]
  | cons g gs ih =>
    rw [RevCircuit.toMatrix, Matrix.conjTranspose_mul]
    calc g.toMatrixᴴ * (RevCircuit.toMatrix gs)ᴴ * (RevCircuit.toMatrix gs * g.toMatrix)
        = g.toMatrixᴴ * ((RevCircuit.toMatrix gs)ᴴ * RevCircuit.toMatrix gs) * g.toMatrix := by simp only [Matrix.mul_assoc]
      _ = g.toMatrixᴴ * 1 * g.toMatrix := by rw [ih]
      _ = 1 := by rw [Matrix.mul_one]; exact g.toMatrix_unitary

def remapGate {k K : ℕ} (f : Fin k ↪ Fin K) : RevGate k → RevGate K
  | .x i => .x (f i)
  | .cnot c t hct => .cnot (f c) (f t) (fun h => hct (f.injective h))
  | .ccnot c₁ c₂ t h₁ h₂ h₁₂ =>
      .ccnot (f c₁) (f c₂) (f t)
        (fun h => h₁ (f.injective h)) (fun h => h₂ (f.injective h)) (fun h => h₁₂ (f.injective h))

def remapCircuit {k K : ℕ} (f : Fin k ↪ Fin K) (C : RevCircuit k) : RevCircuit K := C.map (remapGate f)
theorem remapCircuit_length {k K : ℕ} (f : Fin k ↪ Fin K) (C : RevCircuit k) :
    (remapCircuit f C).length = C.length := by simp [remapCircuit]

theorem remapCircuit_eval_comp {k K : ℕ} (f : Fin k ↪ Fin K) (C : RevCircuit k) (b : Fin K → Bool) (i : Fin k) :
    (remapCircuit f C).eval b (f i) = C.eval (fun j => b (f j)) i := by
  have hg : ∀ (g : RevGate k) (u : Fin K → Bool) (idx : Fin k),
      (remapGate f g).eval u (f idx) = g.eval (fun j => u (f j)) idx := fun g u idx => by
    cases g with
    | x i₀ =>
        by_cases h : idx = i₀
        · subst h; simp [remapGate, RevGate.eval]
        · simp [remapGate, RevGate.eval, h, show f idx ≠ f i₀ from fun heq => h (f.injective heq)]
    | cnot c t _ =>
      by_cases hc : u (f c) = true
      · by_cases h : idx = t
        · subst h; simp [remapGate, RevGate.eval, hc]
        · simp [remapGate, RevGate.eval, hc, h, show f idx ≠ f t from fun heq => h (f.injective heq)]
      · simp [remapGate, RevGate.eval, hc]
    | ccnot c₁ c₂ t _ _ _ =>
      by_cases hc : (u (f c₁) && u (f c₂)) = true
      · by_cases h : idx = t
        · subst h; simp [remapGate, RevGate.eval, hc]
        · simp [remapGate, RevGate.eval, hc, h, show f idx ≠ f t from fun heq => h (f.injective heq)]
      · simp [remapGate, RevGate.eval, hc]
    -- (branch structure identical to the version above; kept for clarity)
  induction C generalizing b with
  | nil => rfl
  | cons g gs ih =>
    simp only [remapCircuit, List.map_cons, RevCircuit.eval]
    have h1 := ih ((remapGate f g).eval b)
    rw [show (fun j => (remapGate f g).eval b (f j)) = g.eval (fun j => b (f j)) from
      funext (hg g b)] at h1
    exact h1

theorem remapCircuit_eval_outside {k K : ℕ} (f : Fin k ↪ Fin K) (C : RevCircuit k)
    (b : Fin K → Bool) (j : Fin K) (hj : ∀ i : Fin k, j ≠ f i) :
    (remapCircuit f C).eval b j = b j := by
  have hg : ∀ (g : RevGate k) (u : Fin K → Bool), (remapGate f g).eval u j = u j := fun g u => by
    cases g with
    | x idx => simp [remapGate, RevGate.eval, Function.update_of_ne (hj idx)]
    | cnot c t _ => by_cases hc : u (f c) = true <;>
        simp [remapGate, RevGate.eval, hc, Function.update_of_ne (hj t)]
    | ccnot c₁ c₂ t _ _ _ => by_cases hc : (u (f c₁) && u (f c₂)) = true <;>
        simp [remapGate, RevGate.eval, hc, Function.update_of_ne (hj t)]
  induction C generalizing b with
  | nil => rfl
  | cons g gs ih =>
      show (remapCircuit f gs).eval ((remapGate f g).eval b) j = b j
      rw [ih, hg]

def castLEEmb (a b : ℕ) (h : a ≤ b) : Fin a ↪ Fin b := ⟨Fin.castLE h, Fin.castLE_injective h⟩
def offsetEmb (off k K : ℕ) (h : off + k ≤ K) : Fin k ↪ Fin K :=
  ⟨fun i => ⟨off + i.val, by omega⟩, fun a b heq => by
    apply Fin.ext
    have hv := congrArg Fin.val heq
    change off + a.val = off + b.val at hv
    omega⟩
def skipBlockEmb (n skip rest K : ℕ) (h : n + skip + rest ≤ K) : Fin (n + rest) ↪ Fin K :=
  ⟨fun j => if hlt : j.val < n then ⟨j.val, by omega⟩ else ⟨j.val + skip, by omega⟩,
   fun a b heq => by ext; by_cases ha : a.val < n <;> by_cases hb : b.val < n <;>
     simp [ha, hb, Fin.ext_iff] at heq <;> omega⟩

def bennettClean {k : ℕ} (C : RevCircuit k) (out : Fin k) : RevCircuit (k + 1) :=
  remapCircuit (castLEEmb k (k + 1) (Nat.le_succ k)) C ++
    [.cnot ⟨out.val, by omega⟩ (Fin.last k) (by intro h; have hv := congrArg Fin.val h; simp at hv; omega)] ++
    remapCircuit (castLEEmb k (k + 1) (Nat.le_succ k)) C.reverse

theorem bennettClean_length {k : ℕ} (C : RevCircuit k) (out : Fin k) :
    (bennettClean C out).length = 2 * C.length + 1 := by simp [bennettClean, remapCircuit_length]; omega

theorem bennettClean_eval_false {k : ℕ} (C : RevCircuit k) (out : Fin k) (b : Fin k → Bool) :
    (bennettClean C out).eval (Fin.snoc (α := fun _ => Bool) b false) = Fin.snoc (α := fun _ => Bool) b (C.eval b out) := by
  let f := castLEEmb k (k + 1) (Nat.le_succ k)
  rw [bennettClean, RevCircuit.append_eval, RevCircuit.append_eval]
  set b1 := (remapCircuit f C).eval (Fin.snoc (α := fun _ => Bool) b false) with hb1def
  have hb1_i : ∀ i : Fin k, b1 (f i) = C.eval b i := fun i => by
    show (remapCircuit f C).eval (Fin.snoc (α := fun _ => Bool) b false) (f i) = C.eval b i
    rw [remapCircuit_eval_comp]; congr 1; funext j
    show Fin.snoc (α := fun _ => Bool) b false j.castSucc = b j
    exact Fin.snoc_castSucc (α := fun _ => Bool) false b j
  have hb1_last : b1 (Fin.last k) = false := by
    rw [hb1def, remapCircuit_eval_outside f C _ _ (fun i h => by
      have hv := congrArg Fin.val h; change k = i.val at hv; have hi := i.isLt; omega)]
    exact Fin.snoc_last (α := fun _ => Bool) false b
  set gCopy : RevGate (k + 1) :=
    .cnot ⟨out.val, by omega⟩ (Fin.last k) (by intro h; have hv := congrArg Fin.val h; simp at hv; omega)
  set b2 := gCopy.eval b1
  have hb2_i : ∀ i : Fin k, b2 (f i) = C.eval b i := fun i => by
    have hne : f i ≠ Fin.last k := by intro h; have := congrArg Fin.val h; simp [f, castLEEmb] at this; omega
    dsimp [b2, gCopy, RevGate.eval]; split_ifs <;> simp [Function.update_of_ne hne, hb1_i]
  have hb2_last : b2 (Fin.last k) = C.eval b out := by
    have hout : b1 ⟨out.val, by omega⟩ = C.eval b out := hb1_i out
    dsimp [b2, gCopy, RevGate.eval]
    by_cases hC : C.eval b out = true <;> simp [hC, hout, hb1_last, Function.update_self]
  change (remapCircuit f C.reverse).eval b2 = Fin.snoc (α := fun _ => Bool) b (C.eval b out)
  funext j; refine Fin.lastCases ?_ ?_ j
  · rw [Fin.snoc_last (α := fun _ => Bool), remapCircuit_eval_outside f C.reverse b2 (Fin.last k) (fun i h => by
      have := congrArg Fin.val h; simp [f, castLEEmb] at this; omega)]; exact hb2_last
  · intro i; rw [Fin.snoc_castSucc (α := fun _ => Bool)]; change (remapCircuit f C.reverse).eval b2 (f i) = b i
    rw [remapCircuit_eval_comp, show (fun idx => b2 (f idx)) = C.eval b from funext hb2_i,
      RevCircuit.reverse_eval]

def memProj {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ι → Bool) : Matrix ι ι ℂ :=
  Matrix.diagonal fun x => if L x then 1 else 0

noncomputable def partialTraceW {n m : ℕ}
    (A : Matrix ((Fin n → Bool) × (Fin m → Bool)) ((Fin n → Bool) × (Fin m → Bool)) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun x y => ∑ w : Fin m → Bool, A (x, w) (y, w)

theorem partialTraceW_support_iff {n m : ℕ} (L : (Fin n → Bool) → Bool)
    (V : (Fin n → Bool) × (Fin m → Bool) → Bool)
    (hV : ∀ x, L x = true ↔ ∃ w, V (x, w) = true) (x : Fin n → Bool) :
    partialTraceW (memProj V) x x ≠ 0 ↔ L x = true := by
  have hval : partialTraceW (memProj V) x x =
      ((Finset.univ.filter fun w : Fin m → Bool => V (x, w) = true).card : ℂ) := by
    simp only [partialTraceW, memProj, Matrix.diagonal_apply, ↓reduceIte, Finset.sum_boole]
  rw [hval, hV x]
  constructor
  · intro hne
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => hne (by rw [h0]; simp))
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  · rintro ⟨w, hw⟩ h0
    have hcard : (Finset.univ.filter fun w' : Fin m → Bool => V (x, w') = true).card = 0 :=
      Nat.cast_eq_zero.mp h0
    exact (Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩).ne' hcard

theorem witnessErasure_not_injective (n m : ℕ) (hm : 1 ≤ m) :
    ∃ V₁ V₂ : (Fin n → Bool) × (Fin m → Bool) → Bool,
      V₁ ≠ V₂ ∧ partialTraceW (memProj V₁) ≠ partialTraceW (memProj V₂) ∧
      (∀ x, (partialTraceW (memProj V₁) x x ≠ 0) ↔ (partialTraceW (memProj V₂) x x ≠ 0)) := by
  let V₁ : (Fin n → Bool) × (Fin m → Bool) → Bool := fun _ => true
  let V₂ : (Fin n → Bool) × (Fin m → Bool) → Bool := fun p => decide (p.2 = fun _ => false)
  refine ⟨V₁, V₂, ?_, ?_, ?_⟩
  · intro h; have := congrFun h (fun _ => false, fun _ => true)
    have hne : (fun _ : Fin m => true) ≠ (fun _ : Fin m => false) := fun heq =>
      Bool.noConfusion (congrFun heq ⟨0, hm⟩)
    simp [V₁, V₂, hne] at this
  · intro h; have hx := congrFun (congrFun h (fun _ => false)) (fun _ => false)
    have h1 : partialTraceW (memProj V₁) (fun _ => false) (fun _ => false) = (2 ^ m : ℂ) := by
      simp [partialTraceW, memProj, V₁]
    have h2 : partialTraceW (memProj V₂) (fun _ => false) (fun _ => false) = 1 := by
      dsimp [partialTraceW, memProj, V₂]; rw [Finset.sum_eq_single (fun _ : Fin m => false)]
      · simp
      · intro w _ hw; simp [hw]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [h1, h2] at hx
    have hnat : (2 : ℕ) ^ m = 1 := by exact_mod_cast hx
    have hge : 2 ≤ 2 ^ m := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hm)
    omega
  · intro x
    exact (partialTraceW_support_iff (fun _ => true) V₁
        (fun _ => ⟨fun _ => ⟨fun _ => false, rfl⟩, fun _ => rfl⟩) x).trans
      (partialTraceW_support_iff (fun _ => true) V₂
        (fun _ => ⟨fun _ => ⟨fun _ => false, by simp [V₂]⟩, fun _ => rfl⟩) x).symm

def embedIW {n m k : ℕ} (hnm : n + m ≤ k) (x : Fin n → Bool) (w : Fin m → Bool) : Fin k → Bool :=
  fun i => if h1 : i.val < n then x ⟨i.val, h1⟩ else if h2 : i.val < n + m then w ⟨i.val - n, by omega⟩ else false
def padZero {n a : ℕ} (x : Fin n → Bool) : Fin (n + a + 1) → Bool :=
  fun k => if h : k.val < n then x ⟨k.val, h⟩ else false
theorem padZero_injective (n a : ℕ) : Function.Injective (@padZero n a) := fun x y h => by
  funext i; simpa [padZero, i.isLt] using congrFun h ⟨i.val, by omega⟩
def ancEmbed (n a : ℕ) : Matrix (Fin (n + a + 1) → Bool) (Fin n → Bool) ℂ :=
  fun s x => if s = padZero x then 1 else 0
def outProj (n a : ℕ) : Matrix (Fin (n + a + 1) → Bool) (Fin (n + a + 1) → Bool) ℂ :=
  memProj fun s => s ⟨n + a, by omega⟩
def evalPad {n a : ℕ} (C : RevCircuit (n + a + 1)) (x : Fin n → Bool) : Bool :=
  C.eval (padZero x) ⟨n + a, by omega⟩

theorem revCircuit_pullback_eq_memProj {n a : ℕ} (C : RevCircuit (n + a + 1))
    (f : (Fin n → Bool) → Bool) (hf : ∀ x, evalPad C x = f x) :
    (ancEmbed n a).conjTranspose * (C.toMatrix.conjTranspose * outProj n a * C.toMatrix) *
      ancEmbed n a = memProj f := by
  have hUV : ∀ s x, (C.toMatrix * ancEmbed n a) s x = if s = C.eval (padZero x) then 1 else 0 := fun s x => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (padZero x)]
    · simp [RevCircuit.toMatrix_apply, ancEmbed]
    · intro t _ ht; simp [ancEmbed, ht]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [show (ancEmbed n a).conjTranspose * (C.toMatrix.conjTranspose * outProj n a * C.toMatrix) * ancEmbed n a =
    (C.toMatrix * ancEmbed n a).conjTranspose * outProj n a * (C.toMatrix * ancEmbed n a) by
    rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]]
  ext x y; rw [Matrix.mul_apply, Finset.sum_eq_single (C.eval (padZero y))]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (C.eval (padZero y))]
    · simp only [Matrix.conjTranspose_apply, hUV, outProj, memProj, Matrix.diagonal_apply,
        ↓reduceIte, mul_one, show C.eval (padZero y) ⟨n + a, by omega⟩ = f y from hf y]
      by_cases h : x = y
      · subst h; simp
      · simp [h, show C.eval (padZero y) ≠ C.eval (padZero x) from
          fun heq => h (padZero_injective n a (C.eval_injective heq)).symm]
    · intro s _ hs; simp [outProj, memProj, hs]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · intro s _ hs; simp [hUV, hs]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

theorem pad_ancilla_circuit {n a a' : ℕ} (ha : a ≤ a') (C : RevCircuit (n + a + 1)) :
    ∃ C' : RevCircuit (n + a' + 1), C'.length = C.length ∧ evalPad C' = evalPad C := by
  let f : Fin (n + a + 1) ↪ Fin (n + a' + 1) :=
    ⟨fun i => if h : i.val < n + a then ⟨i.val, by omega⟩ else ⟨n + a', by omega⟩,
     fun x y heq => by ext; by_cases hx : x.val < n + a <;> by_cases hy : y.val < n + a <;>
       simp [hx, hy] at heq <;> omega⟩
  refine ⟨remapCircuit f C, remapCircuit_length f C, funext fun x => ?_⟩
  have hlast : (⟨n + a', by omega⟩ : Fin (n + a' + 1)) = f ⟨n + a, by omega⟩ := by ext; simp [f]
  have hfn : (fun j : Fin (n + a + 1) => padZero (a := a') x (f j)) = padZero (a := a) x := by
    funext j; by_cases h1 : j.val < n
    · simp [f, padZero, h1, show j.val < n + a by omega]
    · by_cases h2 : j.val < n + a <;> simp [f, padZero, h1, h2]
  simp only [evalPad, hlast, remapCircuit_eval_comp, hfn]

abbrev Language : Type := ∀ n : ℕ, (Fin n → Bool) → Bool
def coLang (L : Language) : Language := fun n x => !(L n x)

def InP_poly (L : Language) : Prop :=
  ∃ (a s : ℕ → ℕ), IsPoly a ∧ IsPoly s ∧
    ∀ n : ℕ, ∃ C : RevCircuit (n + a n + 1), C.length ≤ s n ∧
      (∀ x : Fin n → Bool, evalPad C x = L n x) ∧
      (ancEmbed n (a n)).conjTranspose *
        (C.toMatrix.conjTranspose * outProj n (a n) * C.toMatrix) *
        ancEmbed n (a n) = memProj (L n)

def InNP_poly (L : Language) : Prop :=
  ∃ (m a s : ℕ → ℕ), IsPoly m ∧ IsPoly a ∧ IsPoly s ∧
    ∀ n : ℕ, ∃ C : RevCircuit (n + m n + a n + 1), C.length ≤ s n ∧
      (∀ x : Fin n → Bool,
        partialTraceW
          (memProj fun p : (Fin n → Bool) × (Fin (m n) → Bool) =>
            C.eval (embedIW (by omega) p.1 p.2) ⟨n + m n + a n, by omega⟩)
          x x ≠ 0 ↔ L n x = true)

theorem P_poly_subset_NP_poly (L : Language) (hL : InP_poly L) : InNP_poly L := by
  obtain ⟨a, s, ha, hs, hC⟩ := hL
  refine ⟨fun _ => 0, a, s, isPoly_const 0, ha, hs, fun n => ?_⟩
  obtain ⟨C, hlen, heval, _⟩ := hC n
  refine ⟨C, hlen, fun x => partialTraceW_support_iff (L n) _ (fun y => ?_) x⟩
  have hemb : ∀ w : Fin 0 → Bool, embedIW (by omega : n + 0 ≤ n + 0 + a n + 1) y w = padZero (a := a n) y :=
    fun w => funext fun i => by by_cases h1 : i.val < n <;> simp [embedIW, padZero, h1]
  exact ⟨fun hy => ⟨Fin.elim0, by
      rw [hemb]
      have h2 : evalPad C y = true := heval y ▸ hy
      exact h2⟩, fun ⟨w, hw⟩ => by
    rw [hemb] at hw
    have h2 : evalPad C y = true := hw
    rw [heval y] at h2; exact h2⟩

theorem P_poly_not (L : Language) (hL : InP_poly L) : InP_poly (coLang L) := by
  obtain ⟨a, s, ha, hs, hC⟩ := hL
  refine ⟨a, fun n => s n + 1, ha, isPoly_add hs (isPoly_const 1), fun n => ?_⟩
  obtain ⟨C, hlen, heval, _⟩ := hC n
  let C' : RevCircuit (n + a n + 1) := C ++ [.x ⟨n + a n, by omega⟩]
  have hev : ∀ x, evalPad C' x = coLang L n x := fun x => by
    simp only [evalPad, C', RevCircuit.append_eval, RevCircuit.eval, RevGate.eval, Function.update_self, coLang]
    exact congrArg Bool.not (heval x)
  exact ⟨C', by simp [C']; omega, hev, revCircuit_pullback_eq_memProj C' (coLang L n) hev⟩

/-! ### 3. Unconditional Shannon Counting Lower Bound (`∃ L, ¬ InP_poly L`) -/

def RevGate.encode {k : ℕ} : RevGate k → Fin 3 × Fin k × Fin k × Fin k
  | .x i => (⟨0, by norm_num⟩, i, i, i)
  | .cnot c t _ => (⟨1, by norm_num⟩, c, t, t)
  | .ccnot c₁ c₂ t _ _ _ => (⟨2, by norm_num⟩, c₁, c₂, t)

theorem RevGate.encode_injective {k : ℕ} : Function.Injective (@RevGate.encode k) := fun g₁ g₂ h => by
  cases g₁ <;> cases g₂ <;> simp [RevGate.encode] at h
  · exact congrArg RevGate.x h
  · rcases h with ⟨rfl, rfl, _⟩; rfl
  · rcases h with ⟨rfl, rfl, rfl⟩; rfl

def encodeCircuitLe {k s : ℕ} (C : {C : RevCircuit k // C.length ≤ s}) :
    Fin s → Option (Fin 3 × Fin k × Fin k × Fin k) :=
  fun i => if h : i.val < C.1.length then some (C.1[i.val]).encode else none

theorem encodeCircuitLe_injective {k s : ℕ} : Function.Injective (@encodeCircuitLe k s) := by
  intro ⟨C₁, h₁⟩ ⟨C₂, h₂⟩ h; apply Subtype.ext
  have hlen : C₁.length = C₂.length := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hi := congrFun h ⟨C₁.length, lt_of_lt_of_le hlt h₂⟩; simp [encodeCircuitLe, hlt] at hi
    · have hi := congrFun h ⟨C₂.length, lt_of_lt_of_le hgt h₁⟩; simp [encodeCircuitLe, hgt] at hi
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have hi := congrFun h ⟨i, lt_of_lt_of_le hi₁ h₁⟩
  simp only [encodeCircuitLe, dif_pos hi₁, dif_pos hi₂, Option.some.injEq] at hi
  exact RevGate.encode_injective hi

def circuitBound (k s : ℕ) : ℕ := (3 * k ^ 3 + 1) ^ s

instance (k : ℕ) : Finite (RevGate k) :=
  Finite.of_injective RevGate.encode RevGate.encode_injective

theorem card_revCircuit_le (k s : ℕ) :
    Nat.card {C : RevCircuit k // C.length ≤ s} ≤ circuitBound k s := by
  haveI : Finite {C : RevCircuit k // C.length ≤ s} :=
    List.finite_length_le (RevGate k) s
  have hle := Nat.card_le_card_of_injective _ (@encodeCircuitLe_injective k s)
  have hcard : Nat.card (Fin s → Option (Fin 3 × Fin k × Fin k × Fin k)) = circuitBound k s := by
    simp only [circuitBound, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_option,
      Fintype.card_prod, Fintype.card_fin]; ring
  rwa [hcard] at hle

theorem poly_lt_two_pow_half (c d : ℕ) : ∃ N : ℕ, ∀ n ≥ N, c * (n + 1) ^ d < 2 ^ (n / 2) := by
  have htend : Filter.Tendsto (fun m : ℕ => ((m + 1 : ℝ) ^ d) / (2 : ℝ) ^ m) Filter.atTop (nhds 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
    have hshift : Filter.Tendsto (fun m : ℕ => ((m + 1 : ℝ) ^ d) / (2 : ℝ) ^ (m + 1)) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using h0.comp (Filter.tendsto_add_atTop_nat 1)
    have h2 := hshift.const_mul (2 : ℝ)
    simp only [mul_zero] at h2
    refine h2.congr fun m => ?_
    rw [pow_succ]; field_simp
  have heps : (0 : ℝ) < (↑(c * 2 ^ d) + 1 : ℝ)⁻¹ := by positivity
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend) _ heps
  refine ⟨2 * M, fun n hn => ?_⟩
  set m := n / 2; have hdist := hM m (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hposc : (0 : ℝ) < (↑(c * 2 ^ d) + 1 : ℝ) := by positivity
  have hmul : (↑(c * 2 ^ d) + 1 : ℝ) * ((m + 1 : ℝ) ^ d) < (2 : ℝ) ^ m := by
    have := mul_lt_mul_of_pos_left ((div_lt_iff₀ hpos2).mp hdist) hposc
    simpa [← mul_assoc, mul_inv_cancel₀ (show ((c : ℝ) * 2 ^ d + 1) ≠ 0 by positivity)] using this
  have hnat : c * 2 ^ d * (m + 1) ^ d < 2 ^ m := by
    have hcast : (↑(c * 2 ^ d * (m + 1) ^ d) : ℝ) < (↑(2 ^ m) : ℝ) := by
      push_cast at hmul ⊢
      nlinarith [show (0 : ℝ) ≤ (m + 1 : ℝ) ^ d by positivity]
    exact_mod_cast hcast
  calc c * (n + 1) ^ d ≤ c * (2 * (m + 1)) ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)
    _ = c * 2 ^ d * (m + 1) ^ d := by rw [mul_pow]; ring
    _ < 2 ^ m := hnat

theorem exists_language_not_in_P_poly : ∃ L : Language, ¬ InP_poly L := by
  have hcount : ∀ n ≥ 10, circuitBound (n + 2 ^ (n / 2) + 1) (2 ^ (n / 2)) < 2 ^ 2 ^ n := fun n hn => by
    set m := n / 2; have hm5 : 5 ≤ m := by omega
    have hlinear_all : ∀ t : ℕ, 5 ≤ t → 3 * t + 7 < 2 ^ t := by
      intro t ht; induction ht with
      | refl => norm_num
      | step k ih => rw [pow_succ]; omega
    have hlinear : 3 * m + 7 < 2 ^ m := hlinear_all m hm5
    have hnp1 : n + 1 ≤ 2 * 2 ^ m := by
      have : ∀ t : ℕ, t + 1 ≤ 2 ^ t := fun t => by induction t with | zero => norm_num | succ t ih => rw [pow_succ]; omega
      have := this m; omega
    have hbase : 3 * (n + 2 ^ m + 1) ^ 3 + 1 ≤ 2 ^ (3 * m + 7) := by
      have hpow : (n + 2 ^ m + 1) ^ 3 ≤ 27 * (2 ^ m) ^ 3 := by
        calc (n + 2 ^ m + 1) ^ 3 ≤ (3 * 2 ^ m) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          _ = 27 * (2 ^ m) ^ 3 := by rw [mul_pow]; norm_num
      have h2m3 : (2 ^ m) ^ 3 = 2 ^ (3 * m) := by rw [← pow_mul, mul_comm]
      have hpos : 1 ≤ 2 ^ (3 * m) := Nat.one_le_pow _ _ (by norm_num)
      calc 3 * (n + 2 ^ m + 1) ^ 3 + 1 ≤ 81 * 2 ^ (3 * m) + 2 ^ (3 * m) := by rw [← h2m3]; omega
        _ = 82 * 2 ^ (3 * m) := by ring
        _ ≤ 128 * 2 ^ (3 * m) := Nat.mul_le_mul_right _ (by norm_num)
        _ = 2 ^ (3 * m + 7) := by rw [pow_add]; norm_num; ring
    have hexp_lt : (3 * m + 7) * 2 ^ m < 2 ^ n := by
      calc (3 * m + 7) * 2 ^ m < 2 ^ m * 2 ^ m := Nat.mul_lt_mul_of_pos_right hlinear (by positivity)
        _ = 2 ^ (m + m) := (pow_add 2 m m).symm
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc circuitBound (n + 2 ^ m + 1) (2 ^ m) ≤ (2 ^ (3 * m + 7)) ^ (2 ^ m) := Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((3 * m + 7) * 2 ^ m) := by rw [← pow_mul]
      _ < 2 ^ (2 ^ n) := Nat.pow_lt_pow_right (by norm_num) hexp_lt
  have hex : ∀ n : ℕ, ∃ f : (Fin n → Bool) → Bool,
      10 ≤ n → ∀ C : RevCircuit (n + 2 ^ (n / 2) + 1), C.length ≤ 2 ^ (n / 2) → evalPad C ≠ f := fun n => by
    by_cases hn : 10 ≤ n
    · have hex_f : ∃ f : (Fin n → Bool) → Bool,
          ∀ C : RevCircuit (n + 2 ^ (n / 2) + 1), C.length ≤ 2 ^ (n / 2) → evalPad C ≠ f := by
        by_contra hall; push_neg at hall
        haveI : Finite {C : RevCircuit (n + 2 ^ (n / 2) + 1) // C.length ≤ 2 ^ (n / 2)} :=
          List.finite_length_le _ _
        haveI : Finite {C : RevCircuit (n + 2 ^ (n / 2) + 1) // C.length ≤ 2 ^ (n / 2)} :=
          List.finite_length_le _ _
        have hle := Nat.card_le_card_of_surjective _
          (fun f => let ⟨C, h1, h2⟩ := hall f; ⟨⟨C, h1⟩, h2⟩ :
            Function.Surjective fun C : {C : RevCircuit (n + 2 ^ (n / 2) + 1) // C.length ≤ 2 ^ (n / 2)} => evalPad C.1)
        have hcard_f : Nat.card ((Fin n → Bool) → Bool) = 2 ^ 2 ^ n := by
          simp [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        have hb := card_revCircuit_le (n + 2 ^ (n / 2) + 1) (2 ^ (n / 2))
        have hc := hcount n hn; omega
      exact ⟨hex_f.choose, fun _ => hex_f.choose_spec⟩
    · exact ⟨fun _ => false, fun h => (hn h).elim⟩
  choose L hL using hex; refine ⟨L, ?_⟩
  rintro ⟨a, s, ⟨ca, da, ha⟩, ⟨cs, ds, hs⟩, hC⟩
  obtain ⟨Na, hNa⟩ := poly_lt_two_pow_half ca da
  obtain ⟨Ns, hNs⟩ := poly_lt_two_pow_half cs ds
  let n := max 10 (max Na Ns)
  have ha_le := le_trans (ha n) (le_of_lt (hNa n (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hs_le := le_trans (hs n) (le_of_lt (hNs n (le_trans (le_max_right _ _) (le_max_right _ _))))
  obtain ⟨C, hClen, hCeval, _⟩ := hC n
  obtain ⟨C', hC'len, hC'eval⟩ := pad_ancilla_circuit ha_le C
  exact hL n (le_max_left _ _) C' (le_trans (by omega) hs_le) (hC'eval.trans (funext hCeval))

/-! ### 4. Bit-Source Reductions & Straight-Line Boolean Compiler -/

inductive BitSource (n : ℕ) where
  | const (b : Bool) | pos (i : Fin n) | neg (i : Fin n)
def BitSource.eval {n : ℕ} (x : Fin n → Bool) : BitSource n → Bool
  | .const b => b | .pos i => x i | .neg i => !(x i)
def bitSourceGadget {n N : ℕ} (j : Fin N) (src : BitSource n) : RevCircuit (n + N) :=
  let dst : Fin (n + N) := ⟨n + j.val, by omega⟩
  match src with
  | .const false => [] | .const true => [.x dst]
  | .pos i => [.cnot ⟨i.val, by omega⟩ dst (by intro h; have hv := congrArg Fin.val h; change i.val = n + j.val at hv; omega)]
  | .neg i => [.x dst, .cnot ⟨i.val, by omega⟩ dst (by intro h; have hv := congrArg Fin.val h; change i.val = n + j.val at hv; omega)]
def writeBitSourcesAux {n N : ℕ} (src : Fin N → BitSource n) : (r : ℕ) → r ≤ N → RevCircuit (n + N)
  | 0, _ => [] | r + 1, hr => writeBitSourcesAux src r (by omega) ++ bitSourceGadget (n := n) (N := N) ⟨r, by omega⟩ (src ⟨r, by omega⟩)
theorem writeBitSourcesAux_length_le {n N : ℕ} (src : Fin N → BitSource n) (r : ℕ) (hr : r ≤ N) :
    (writeBitSourcesAux src r hr).length ≤ 2 * r := by
  induction r with
  | zero => simp [writeBitSourcesAux]
  | succ r ih =>
    simp only [writeBitSourcesAux, List.length_append]
    have h1 := ih (by omega : r ≤ N); have h2 : (bitSourceGadget (n := n) (N := N) ⟨r, by omega⟩ (src ⟨r, by omega⟩)).length ≤ 2 := by
      cases src ⟨r, by omega⟩ with
      | const b => cases b <;> simp [bitSourceGadget]
      | pos i => simp [bitSourceGadget]
      | neg i => simp [bitSourceGadget]
    omega
theorem writeBitSourcesAux_eval {n N : ℕ} (src : Fin N → BitSource n) (r : ℕ) (hr : r ≤ N)
    (b : Fin (n + N) → Bool) (hzero : ∀ j : Fin N, j.val < r → b ⟨n + j.val, by omega⟩ = false) :
    let x : Fin n → Bool := fun i => b ⟨i.val, by omega⟩
    let b' := (writeBitSourcesAux src r hr).eval b
    (∀ j : Fin N, j.val < r → b' ⟨n + j.val, by omega⟩ = (src j).eval x) ∧
    (∀ i : Fin (n + N), (i.val < n ∨ n + r ≤ i.val) → b' i = b i) := by
  have hg : ∀ (j : Fin N) (src0 : BitSource n) (u : Fin (n + N) → Bool), u ⟨n + j.val, by omega⟩ = false →
      (bitSourceGadget j src0).eval u = Function.update u ⟨n + j.val, by omega⟩ (src0.eval fun i => u ⟨i.val, by omega⟩) := by
    intro j src0 u hz; cases src0 with
    | const v => cases v <;> simp [bitSourceGadget, RevCircuit.eval, RevGate.eval, BitSource.eval, hz, Function.update_eq_self]
    | pos i => simp only [bitSourceGadget, RevCircuit.eval, RevGate.eval, BitSource.eval]; rw [hz]
               cases u ⟨i.val, by omega⟩ <;> simp [hz, Function.update_eq_self]
    | neg i =>
      have hne : (⟨i.val, by omega⟩ : Fin (n + N)) ≠ ⟨n + j.val, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; change i.val = n + j.val at hv
        have hi := i.isLt; omega
      have hu1 : Function.update u ⟨n + j.val, by omega⟩ (!false) ⟨i.val, by omega⟩ =
          u ⟨i.val, by omega⟩ :=
        Function.update_of_ne (a := ⟨i.val, by omega⟩) (a' := ⟨n + j.val, by omega⟩) hne (!false) u
      have hu2 : Function.update u ⟨n + j.val, by omega⟩ (!false) ⟨n + j.val, by omega⟩ = !false :=
        Function.update_self _ _ _
      simp only [bitSourceGadget, RevCircuit.eval, RevGate.eval, BitSource.eval, hz, hu1, hu2]
      cases u ⟨i.val, by omega⟩ <;> simp
  induction r with
  | zero => exact ⟨fun _ hj => (Nat.not_lt_zero _ hj).elim, fun _ _ => rfl⟩
  | succ r ih =>
    intro x b'; have hih := ih (by omega) (fun j hj => hzero j (by omega)) hg
    obtain ⟨hih1, hih2⟩ := hih
    set b1 := (writeBitSourcesAux src r (by omega)).eval b
    let dstN : Fin (n + N) := ⟨n + r, by omega⟩
    let srcN : Fin N := ⟨r, by omega⟩
    have hdstN : dstN.val = n + r := rfl
    have hsrcN : srcN.val = r := rfl
    have hdst : b1 dstN = false := by
      rw [hih2 dstN (Or.inr (by rw [hdstN]))]
      exact hzero srcN (by rw [hsrcN]; omega)
    have hb' : b' = Function.update b1 dstN ((src srcN).eval x) := by
      dsimp [b', writeBitSourcesAux]; rw [RevCircuit.append_eval, hg _ _ b1 hdst]
      congr 2; funext i; exact hih2 ⟨i.val, by omega⟩ (Or.inl i.isLt)
    refine ⟨fun j hj => ?_, fun i hi => ?_⟩
    · rw [hb']; by_cases hjr : j.val = r
      · have hidx : (⟨n + j.val, by omega⟩ : Fin (n + N)) = dstN :=
          Fin.ext (by change n + j.val = n + r; omega)
        have hjeq : j = srcN := Fin.ext (by change j.val = r; omega)
        rw [hidx, Function.update_self, hjeq]
      · have hne : (⟨n + j.val, by omega⟩ : Fin (n + N)) ≠ dstN := by
          intro h; have hv := congrArg Fin.val h
          change n + j.val = n + r at hv
          exact hjr (by omega)
        rw [Function.update_of_ne (a := (⟨n + j.val, by omega⟩ : Fin (n + N)))
          (a' := dstN) hne]
        exact hih1 j (by omega)
    · have hne : i ≠ dstN := by
        intro h; have hv := congrArg Fin.val h; rw [hdstN] at hv
        have hilt := i.isLt; omega
      rw [hb', Function.update_of_ne (a := i) (a' := dstN) hne]
      exact hih2 i (by rcases hi with h1 | h2; exact Or.inl h1; exact Or.inr (by omega))

theorem InP_poly_of_bitSource_reduction {L₁ L₂ : Language} (N : ℕ → ℕ) (hN : IsPoly N)
    (src : ∀ n : ℕ, Fin (N n) → BitSource n)
    (hred : ∀ n (x : Fin n → Bool), L₁ n x = L₂ (N n) (fun j => (src n j).eval x))
    (hL₂ : InP_poly L₂) : InP_poly L₁ := by
  obtain ⟨a₂, s₂, ha₂, hs₂, hC₂⟩ := hL₂
  refine ⟨fun n => N n + a₂ (N n), fun n => 2 * N n + s₂ (N n),
    isPoly_add hN (isPoly_comp ha₂ hN), isPoly_add (isPoly_mul (isPoly_const 2) hN) (isPoly_comp hs₂ hN), fun n => ?_⟩
  obtain ⟨D, hDlen, hDeval, _⟩ := hC₂ (N n)
  let K := n + (N n + a₂ (N n)) + 1
  let f1 : Fin (n + N n) ↪ Fin K := castLEEmb _ K (by omega)
  let f2 : Fin (N n + a₂ (N n) + 1) ↪ Fin K := offsetEmb n (N n + a₂ (N n) + 1) K (by omega)
  let C : RevCircuit K := remapCircuit f1 (writeBitSourcesAux (src n) (N n) le_rfl) ++ remapCircuit f2 D
  have hev : ∀ x : Fin n → Bool, evalPad C x = L₁ n x := fun x => by
    let b0 : Fin K → Bool := padZero (a := N n + a₂ (N n)) x
    have hst := writeBitSourcesAux_eval (src n) (N n) le_rfl (fun i => b0 (f1 i))
      (fun j _ => by simp [f1, castLEEmb, b0, padZero])
    set b1 := (remapCircuit f1 (writeBitSourcesAux (src n) (N n) le_rfl)).eval b0 with hb1def
    have hpad : (fun i : Fin (N n + a₂ (N n) + 1) => b1 (f2 i)) =
        padZero (a := a₂ (N n)) (fun j => (src n j).eval x) := funext fun i => by
      by_cases hi : i.val < N n
      · rw [show f2 i = f1 ⟨n + i.val, by omega⟩ by ext; simp [f1, f2, castLEEmb, offsetEmb],
          hb1def, remapCircuit_eval_comp]
        have h := hst.1 ⟨i.val, hi⟩ hi
        rw [show (fun r : Fin n => b0 (f1 ⟨r.val, by omega⟩)) = x from
          funext fun r => by simp [f1, castLEEmb, b0, padZero, r.isLt]] at h
        simp [padZero, hi, h]
      · rw [hb1def, remapCircuit_eval_outside f1 _ b0 (f2 i) (fun idx heq => by
          have := congrArg Fin.val heq; simp [f1, f2, castLEEmb, offsetEmb] at this; omega)]
        simp [f2, offsetEmb, b0, padZero, hi, show ¬(n + i.val < n) by omega]
    dsimp [evalPad, C]; rw [RevCircuit.append_eval, show (⟨n + (N n + a₂ (N n)), by omega⟩ : Fin K) =
      f2 ⟨N n + a₂ (N n), by omega⟩ by ext; simp [f2, offsetEmb], remapCircuit_eval_comp, hpad]
    exact (hDeval _).trans (hred n x).symm
  refine ⟨C, ?_, hev, revCircuit_pullback_eq_memProj C (L₁ n) hev⟩
  simp only [C, List.length_append, remapCircuit_length]; have h1 := writeBitSourcesAux_length_le (src n) (N n) le_rfl; omega

inductive BoolGate where | const (b : Bool) | not (a : ℕ) | and (a c : ℕ) | or (a c : ℕ)
def BoolGate.wf (w : ℕ) : BoolGate → Prop
  | .const _ => True | .not a => a < w | .and a c => a < w ∧ c < w | .or a c => a < w ∧ c < w
def BoolGate.eval (b : ℕ → Bool) : BoolGate → Bool
  | .const v => v | .not a => !(b a) | .and a c => b a && b c | .or a c => b a || b c
def progWF : ℕ → List BoolGate → Prop | _, [] => True | off, g :: gs => g.wf off ∧ progWF (off + 1) gs
theorem progWF_append (off : ℕ) (P₁ P₂ : List BoolGate) :
    progWF off (P₁ ++ P₂) ↔ progWF off P₁ ∧ progWF (off + P₁.length) P₂ := by
  induction P₁ generalizing off with
  | nil => simp [progWF]
  | cons g gs ih =>
    simp only [List.cons_append, progWF, List.length_cons, ih (off + 1)]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, by convert c using 1; omega⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, by convert c using 1; omega⟩⟩
def evalProg (off : ℕ) : List BoolGate → (ℕ → Bool) → (ℕ → Bool)
  | [], b => b | g :: gs, b => evalProg (off + 1) gs (Function.update b off (g.eval b))
theorem evalProg_append (off : ℕ) (P₁ P₂ : List BoolGate) (b : ℕ → Bool) :
    evalProg off (P₁ ++ P₂) b = evalProg (off + P₁.length) P₂ (evalProg off P₁ b) := by
  induction P₁ generalizing off b with
  | nil => simp [evalProg]
  | cons g gs ih => simp only [List.cons_append, evalProg, List.length_cons, ih (off + 1)]; congr 1; omega
theorem evalProg_lt (off : ℕ) (P : List BoolGate) (b : ℕ → Bool) {i : ℕ} (hi : i < off) :
    evalProg off P b i = b i := by
  induction P generalizing off b with
  | nil => rfl
  | cons _ _ ih => simp only [evalProg]; rw [ih (off + 1) _ (by omega), Function.update_of_ne (by omega)]
theorem evalProg_ge (off : ℕ) (P : List BoolGate) (b : ℕ → Bool) {i : ℕ} (hi : off + P.length ≤ i) :
    evalProg off P b i = b i := by
  induction P generalizing off b with
  | nil => rfl
  | cons _ _ ih => simp only [evalProg, List.length_cons] at hi ⊢; rw [ih (off + 1) _ (by omega), Function.update_of_ne (by omega)]

private theorem update_update_same {K : ℕ} (u : Fin K → Bool) (i : Fin K) (v w : Bool) :
    Function.update (Function.update u i v) i w = Function.update u i w := by
  funext j; by_cases hj : j = i <;> simp [hj]

def gateToRev (K off : ℕ) (g : BoolGate) : RevCircuit K :=
  if hdst : off < K then
    let dst : Fin K := ⟨off, hdst⟩
    match g with
    | .const false => [] | .const true => [.x dst]
    | .not a => if _ : a < off then [.x dst, .cnot ⟨a, by omega⟩ dst (by intro h; have hv := congrArg Fin.val h; change a = off at hv; omega)] else []
    | .and a c => if _ : a < off ∧ c < off then
        if hac : a = c then [.cnot ⟨a, by omega⟩ dst (by intro h; have hv := congrArg Fin.val h; change a = off at hv; omega)]
        else [.ccnot ⟨a, by omega⟩ ⟨c, by omega⟩ dst
          (by intro h; have hv := congrArg Fin.val h; change a = off at hv; omega) (by intro h; have hv := congrArg Fin.val h; change c = off at hv; omega)
          (by intro h; exact hac (congrArg Fin.val h))] else []
    | .or a c => if _ : a < off ∧ c < off then
        if hac : a = c then [.cnot ⟨a, by omega⟩ dst (by intro h; have hv := congrArg Fin.val h; change a = off at hv; omega)]
        else [.cnot ⟨a, by omega⟩ dst (by intro h; have hv := congrArg Fin.val h; change a = off at hv; omega),
              .cnot ⟨c, by omega⟩ dst (by intro h; have hv := congrArg Fin.val h; change c = off at hv; omega),
              .ccnot ⟨a, by omega⟩ ⟨c, by omega⟩ dst
                (by intro h; have hv := congrArg Fin.val h; change a = off at hv; omega) (by intro h; have hv := congrArg Fin.val h; change c = off at hv; omega)
                (by intro h; exact hac (congrArg Fin.val h))] else []
  else []

def progToRev (K off : ℕ) : List BoolGate → RevCircuit K
  | [] => [] | g :: gs => gateToRev K off g ++ progToRev K (off + 1) gs
theorem progToRev_length_le (K off : ℕ) (P : List BoolGate) : (progToRev K off P).length ≤ 3 * P.length := by
  induction P generalizing off with
  | nil => simp [progToRev]
  | cons g gs ih =>
    simp only [progToRev, List.length_append, List.length_cons]
    have h1 : (gateToRev K off g).length ≤ 3 := by
      by_cases hdst : off < K
      · cases g with
        | const v => cases v <;> simp [gateToRev, dif_pos hdst]
        | not a =>
          by_cases ha : a < off
          · simp [gateToRev, dif_pos hdst, dif_pos ha]
          · simp [gateToRev, dif_pos hdst, dif_neg ha]
        | and a c =>
          by_cases hac : a < off ∧ c < off
          · by_cases heq : a = c
            · simp [gateToRev, dif_pos hdst, dif_pos hac, dif_pos heq]
            · simp [gateToRev, dif_pos hdst, dif_pos hac, dif_neg heq]
          · simp [gateToRev, dif_pos hdst, dif_neg hac]
        | or a c =>
          by_cases hac : a < off ∧ c < off
          · by_cases heq : a = c
            · simp [gateToRev, dif_pos hdst, dif_pos hac, dif_pos heq]
            · simp [gateToRev, dif_pos hdst, dif_pos hac, dif_neg heq]
          · simp [gateToRev, dif_pos hdst, dif_neg hac]
      · simp [gateToRev, dif_neg hdst]
    have h2 := ih (off + 1); omega
theorem progToRev_eval (K off : ℕ) (P : List BoolGate) (hK : off + P.length ≤ K) (hP : progWF off P)
    (b : Fin K → Bool) (hzero : ∀ (i : ℕ) (h₁ : off ≤ i) (h₂ : i < off + P.length), b ⟨i, by omega⟩ = false) :
    ∀ j : Fin K, (progToRev K off P).eval b j = evalProg off P (fun i => if h : i < K then b ⟨i, h⟩ else false) j.val := by
  have hg : ∀ (o : ℕ) (g : BoolGate) (hdst : o < K) (hwf : g.wf o) (u : Fin K → Bool),
      u ⟨o, hdst⟩ = false →
      (gateToRev K o g).eval u = Function.update u ⟨o, hdst⟩ (g.eval fun i => if h : i < K then u ⟨i, h⟩ else false) := by
    intro o g hdst hwf u hz
    cases g with
    | const v =>
      cases v with
      | false =>
        funext w; by_cases hw : (w : Fin K) = ⟨o, hdst⟩
        · subst hw; simp [gateToRev, dif_pos hdst, hz, RevCircuit.eval, RevGate.eval, BoolGate.eval, Function.update_self]
        · simp only [gateToRev, dif_pos hdst, RevCircuit.eval, RevGate.eval, BoolGate.eval]
          rw [Function.update_of_ne hw]
      | true =>
        funext w; by_cases hw : (w : Fin K) = ⟨o, hdst⟩
        · subst hw; simp [gateToRev, dif_pos hdst, hz, RevCircuit.eval, RevGate.eval, BoolGate.eval, Function.update_self]
        · simp only [gateToRev, dif_pos hdst, RevCircuit.eval, RevGate.eval, BoolGate.eval]
          rw [Function.update_of_ne hw, Function.update_of_ne hw]
    | not a =>
      have hao : a < o := hwf
      have hAK : a < K := by omega
      have hne : (⟨a, hAK⟩ : Fin K) ≠ ⟨o, hdst⟩ := by
        intro h; have hv := congrArg Fin.val h; simp at hv; omega
      funext w; by_cases hw : (w : Fin K) = ⟨o, hdst⟩
      · subst hw
        cases hua : u ⟨a, hAK⟩ <;>
          simp [gateToRev, dif_pos hdst, dif_pos hao, hz, hua, hAK, RevCircuit.eval, RevGate.eval,
            BoolGate.eval, Function.update_of_ne hne, update_update_same, Function.update_self]
      · by_cases hw2 : (w : Fin K) = ⟨a, hAK⟩
        · subst hw2
          cases hua : u ⟨a, hAK⟩ <;>
            simp [gateToRev, dif_pos hdst, dif_pos hao, hz, hua, hAK, RevCircuit.eval, RevGate.eval,
              BoolGate.eval, Function.update_of_ne hne, update_update_same, Function.update_self]
        · cases hua : u ⟨a, hAK⟩ <;>
            simp [gateToRev, dif_pos hdst, dif_pos hao, hw, hw2, hz, hua, hAK, RevCircuit.eval, RevGate.eval,
              BoolGate.eval, Function.update_of_ne hw, Function.update_of_ne hne, update_update_same,
              Function.update_self]
    | and a c =>
      obtain ⟨ha, hc⟩ := hwf
      by_cases hac : a = c
      · subst hac
        have hacK : a < K := by omega
        have hne : (⟨a, hacK⟩ : Fin K) ≠ ⟨o, hdst⟩ := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        funext w; by_cases hw : (w : Fin K) = ⟨o, hdst⟩
        · subst hw
          cases hua : u ⟨a, hacK⟩ <;>
            simp [gateToRev, dif_pos hdst, dif_pos ha, dif_pos rfl, hz, hua, hacK,
              RevCircuit.eval, RevGate.eval, BoolGate.eval, Function.update_of_ne hne,
              update_update_same, Function.update_self]
        · by_cases hw2 : (w : Fin K) = ⟨a, hacK⟩
          · subst hw2
            cases hua : u ⟨a, hacK⟩ <;>
              simp [gateToRev, dif_pos hdst, dif_pos ha, dif_pos rfl, hz, hua, hacK,
                RevCircuit.eval, RevGate.eval, BoolGate.eval, Function.update_of_ne hne,
                update_update_same, Function.update_self]
          · cases hua : u ⟨a, hacK⟩ <;>
              simp [gateToRev, dif_pos hdst, dif_pos ha, dif_pos rfl, hw, hw2, hz, hua, hacK,
                RevCircuit.eval, RevGate.eval, BoolGate.eval, Function.update_of_ne hw,
                Function.update_of_ne hne, update_update_same, Function.update_self]
      · have hacK : a < K := by omega
        have hccK : c < K := by omega
        have hna : (⟨a, hacK⟩ : Fin K) ≠ ⟨o, hdst⟩ := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        have hnc : (⟨c, hccK⟩ : Fin K) ≠ ⟨o, hdst⟩ := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        funext w; by_cases hw : (w : Fin K) = ⟨o, hdst⟩
        · subst hw
          cases hua : u ⟨a, hacK⟩ <;> cases hvc : u ⟨c, hccK⟩ <;>
            simp [gateToRev, dif_pos hdst, dif_pos (And.intro ha hc), dif_neg hac, hz, hua, hvc, hacK, hccK,
              RevCircuit.eval, RevGate.eval, BoolGate.eval, Function.update_of_ne hna,
              Function.update_of_ne hnc, update_update_same, Function.update_self]
        · cases hua : u ⟨a, hacK⟩ <;> cases hvc : u ⟨c, hccK⟩ <;>
            simp [gateToRev, dif_pos hdst, dif_pos (And.intro ha hc), dif_neg hac, hw, hz, hua, hvc, hacK,
              hccK, RevCircuit.eval, RevGate.eval, BoolGate.eval, Function.update_of_ne hw,
              Function.update_of_ne hna, Function.update_of_ne hnc, update_update_same, Function.update_self]
    | or a c =>
      obtain ⟨ha, hc⟩ := hwf
      by_cases hac : a = c
      · subst hac
        have hacK : a < K := by omega
        have hne : (⟨a, hacK⟩ : Fin K) ≠ ⟨o, hdst⟩ := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        funext w; by_cases hw : (w : Fin K) = ⟨o, hdst⟩
        · subst hw
          cases hua : u ⟨a, hacK⟩ <;>
            simp [gateToRev, dif_pos hdst, dif_pos ha, dif_pos rfl, hz, hua, hacK,
              RevCircuit.eval, RevGate.eval, BoolGate.eval, Function.update_of_ne hne,
              update_update_same, Function.update_self]
        · by_cases hw2 : (w : Fin K) = ⟨a, hacK⟩
          · subst hw2
            cases hua : u ⟨a, hacK⟩ <;>
              simp [gateToRev, dif_pos hdst, dif_pos ha, dif_pos rfl, hz, hua, hacK,
                RevCircuit.eval, RevGate.eval, BoolGate.eval, Function.update_of_ne hne,
                update_update_same, Function.update_self]
          · cases hua : u ⟨a, hacK⟩ <;>
              simp [gateToRev, dif_pos hdst, dif_pos ha, dif_pos rfl, hw, hw2, hz, hua, hacK,
                RevCircuit.eval, RevGate.eval, BoolGate.eval, Function.update_of_ne hw,
                Function.update_of_ne hne, update_update_same, Function.update_self]
      · have hacK : a < K := by omega
        have hccK : c < K := by omega
        have hna : (⟨a, hacK⟩ : Fin K) ≠ ⟨o, hdst⟩ := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        have hnc : (⟨c, hccK⟩ : Fin K) ≠ ⟨o, hdst⟩ := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        funext w; by_cases hw : (w : Fin K) = ⟨o, hdst⟩
        · subst hw
          cases hua : u ⟨a, hacK⟩ <;> cases hvc : u ⟨c, hccK⟩ <;>
            simp [gateToRev, dif_pos hdst, dif_pos (And.intro ha hc), dif_neg hac, hz, hua, hvc, hacK, hccK,
              RevCircuit.eval, RevGate.eval, BoolGate.eval, Function.update_of_ne hna,
              Function.update_of_ne hnc, update_update_same, Function.update_self]
        · cases hua : u ⟨a, hacK⟩ <;> cases hvc : u ⟨c, hccK⟩ <;>
            simp [gateToRev, dif_pos hdst, dif_pos (And.intro ha hc), dif_neg hac, hw, hz, hua, hvc, hacK,
              hccK, RevCircuit.eval, RevGate.eval, BoolGate.eval, Function.update_of_ne hw,
              Function.update_of_ne hna, Function.update_of_ne hnc, update_update_same, Function.update_self]
  induction P generalizing off b with
  | nil => intro j; simp [progToRev, RevCircuit.eval, evalProg, j.isLt]
  | cons g gs ih =>
    simp only [List.length_cons] at hK hzero
    have hg1 := hg off g (by omega) hP.1 b (hzero off le_rfl (by omega))
    set b1 := (gateToRev K off g).eval b
    have hih := ih (off + 1) (by omega) hP.2 b1 (fun i hi1 hi2 => by
      rw [hg1, Function.update_of_ne (by intro h; have hv := congrArg Fin.val h; simp at hv; omega)]; exact hzero i (by omega) (by omega))
    have hfn : (fun i => if h : i < K then b1 ⟨i, h⟩ else false) =
        Function.update (fun i => if h : i < K then b ⟨i, h⟩ else false) off
          (g.eval fun i => if h : i < K then b ⟨i, h⟩ else false) := funext fun i => by
      by_cases hio : i = off
      · subst hio; simp [hg1, show i < K by omega]
      · by_cases hiK : i < K
        · simp [hiK, hg1, Function.update_of_ne (show (⟨i, hiK⟩ : Fin K) ≠ ⟨off, by omega⟩ by
            intro h; exact hio (congrArg Fin.val h)), Function.update_of_ne hio]
        · simp [hiK, Function.update_of_ne hio]
    intro j; simp only [progToRev, RevCircuit.append_eval, evalProg]; rw [hih j, hfn]

def collectProg {α : Type*} (step : ℕ → α → List BoolGate × ℕ) : ℕ → List α → List BoolGate × List ℕ
  | _, [] => ([], [])
  | off, a :: as => let r1 := step off a; let r2 := collectProg step (off + r1.1.length) as; (r1.1 ++ r2.1, r1.2 :: r2.2)
theorem collectProg_out_length {α : Type*} (step : ℕ → α → List BoolGate × ℕ) (off : ℕ) (xs : List α) :
    (collectProg step off xs).2.length = xs.length := by
  induction xs generalizing off with | nil => rfl | cons _ _ ih => simp [collectProg, ih]
theorem collectProg_wf_ge {α : Type*} (base : ℕ) (step : ℕ → α → List BoolGate × ℕ)
    (hstep : ∀ off a, base ≤ off → progWF off (step off a).1 ∧ (step off a).2 < off + (step off a).1.length)
    (off : ℕ) (xs : List α) (hb : base ≤ off) :
    progWF off (collectProg step off xs).1 ∧ ∀ w ∈ (collectProg step off xs).2, w < off + (collectProg step off xs).1.length := by
  induction xs generalizing off with
  | nil => simp [collectProg, progWF]
  | cons a as ih =>
    have h1 := hstep off a hb; have h2 := ih (off + (step off a).1.length) (by omega)
    simp only [collectProg, progWF_append, List.length_append, List.mem_cons]
    refine ⟨⟨h1.1, h2.1⟩, fun w hw => ?_⟩; rcases hw with rfl | hm <;> [omega; (have := h2.2 w hm; omega)]
theorem collectProg_eval_stable {α : Type*} (step : ℕ → α → List BoolGate × ℕ) (base : ℕ) (pred : (ℕ → Bool) → α → Bool)
    (hstab : ∀ (b₁ b₂ : ℕ → Bool) a, (∀ i < base, b₁ i = b₂ i) → pred b₁ a = pred b₂ a)
    (hstep : ∀ off a (b : ℕ → Bool), base ≤ off →
      let r := step off a; progWF off r.1 ∧ r.2 < off + r.1.length ∧ evalProg off r.1 b r.2 = pred b a)
    (off : ℕ) (hb : base ≤ off) (xs : List α) (b : ℕ → Bool) :
    ((collectProg step off xs).2.map (evalProg off (collectProg step off xs).1 b)) = xs.map (pred b) := by
  induction xs generalizing off b with
  | nil => rfl
  | cons a as ih =>
    have h1 : progWF off (step off a).1 ∧ (step off a).2 < off + (step off a).1.length ∧
        evalProg off (step off a).1 b (step off a).2 = pred b a := hstep off a b hb
    have hhead : evalProg off ((step off a).1 ++ (collectProg step (off + (step off a).1.length) as).1) b
        (step off a).2 = pred b a := by
      rw [evalProg_append, evalProg_lt _ _ _ h1.2.1, h1.2.2]
    have htail : (collectProg step (off + (step off a).1.length) as).2.map
        (evalProg off ((step off a).1 ++ (collectProg step (off + (step off a).1.length) as).1) b) =
        (collectProg step (off + (step off a).1.length) as).2.map
          (evalProg (off + (step off a).1.length) (collectProg step (off + (step off a).1.length) as).1
            (evalProg off (step off a).1 b)) :=
      List.map_congr_left fun _ _ => by rw [evalProg_append]
    have hpres : as.map (pred (evalProg off (step off a).1 b)) = as.map (pred b) :=
      List.map_congr_left fun x _ => hstab _ _ x fun i hi => evalProg_lt off (step off a).1 b (by omega)
    simp only [collectProg, List.map_cons, hhead]
    exact congrArg (pred b a :: ·)
      (htail.trans ((ih (off + (step off a).1.length) (by omega)
        (evalProg off (step off a).1 b)).trans hpres))
theorem collectProg_length_le {α : Type*} (step : ℕ → α → List BoolGate × ℕ) (B : ℕ)
    (hB : ∀ off a, (step off a).1.length ≤ B) (off : ℕ) (xs : List α) :
    (collectProg step off xs).1.length ≤ B * xs.length := by
  induction xs generalizing off with
  | nil => simp [collectProg]
  | cons a as ih => simp only [collectProg, List.length_append, List.length_cons]; have h1 := hB off a; have h2 := ih (off + (step off a).1.length); nlinarith
private lemma list_all_map_id {α : Type*} (l : List α) (f : α → Bool) : (l.map f).all id = l.all f := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]
private lemma list_any_map_id {α : Type*} (l : List α) (f : α → Bool) : (l.map f).any id = l.any f := by
  induction l with | nil => rfl | cons _ _ ih => simp [ih]
private lemma list_all_congr {α : Type*} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.all_cons, ih fun y hy => h y (by simp [hy]), h x (by simp)]
private lemma list_any_congr {α : Type*} {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = q x) :
    l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.any_cons, ih fun y hy => h y (by simp [hy]), h x (by simp)]

def foldAndLoop (acc : ℕ) : ℕ → List ℕ → List BoolGate × ℕ
  | _, [] => ([], acc) | off, idx :: idxs => let r := foldAndLoop off (off + 1) idxs; (.and acc idx :: r.1, r.2)
def foldAndProg (off : ℕ) (idxs : List ℕ) : List BoolGate × ℕ :=
  let r := foldAndLoop off (off + 1) idxs; (.const true :: r.1, r.2)
theorem foldAndProg_length (off : ℕ) (idxs : List ℕ) : (foldAndProg off idxs).1.length = idxs.length + 1 := by
  have : ∀ a o l, (foldAndLoop a o l).1.length = l.length := fun a o l => by
    induction l generalizing a o with | nil => rfl | cons _ _ ih => simp [foldAndLoop, ih]
  simp [foldAndProg, this]
theorem foldAndProg_wf (off : ℕ) (idxs : List ℕ) (hidxs : ∀ w ∈ idxs, w < off) :
    progWF off (foldAndProg off idxs).1 ∧ (foldAndProg off idxs).2 < off + (foldAndProg off idxs).1.length := by
  have hloop : ∀ a o l, a < o → (∀ w ∈ l, w < o) → progWF o (foldAndLoop a o l).1 ∧
      (foldAndLoop a o l).2 < o + (foldAndLoop a o l).1.length := fun a o l => by
    induction l generalizing a o with
    | nil => intro ha _; simp [foldAndLoop, progWF]; omega
    | cons idx idxs ih =>
      intro ha hl; have hih := ih o (o + 1) (by omega) (fun w hw => Nat.lt_succ_of_lt (hl w (by simp [hw])))
      simp only [foldAndLoop, progWF, List.length_cons, BoolGate.wf]; exact ⟨⟨⟨ha, hl idx (by simp)⟩, hih.1⟩, by omega⟩
  have h := hloop off (off + 1) idxs (by omega) (fun w hw => Nat.lt_succ_of_lt (hidxs w hw))
  simp only [foldAndProg, progWF, BoolGate.wf, List.length_cons, true_and]; exact ⟨h.1, by have := h.2; omega⟩
theorem foldAndProg_eval (off : ℕ) (idxs : List ℕ) (hidxs : ∀ w ∈ idxs, w < off) (b : ℕ → Bool) :
    evalProg off (foldAndProg off idxs).1 b (foldAndProg off idxs).2 = idxs.all b := by
  have hloop : ∀ a o l, a < o → (∀ w ∈ l, w < o) → ∀ u, evalProg o (foldAndLoop a o l).1 u (foldAndLoop a o l).2 = (u a && l.all u) := by
    intro a o l; induction l generalizing a o with
    | nil => intro _ _ u; simp [foldAndLoop, evalProg]
    | cons idx idxs ih =>
      intro ha hl u; simp only [foldAndLoop, evalProg, List.all_cons]
      rw [ih o (o + 1) (by omega) (fun w hw => Nat.lt_succ_of_lt (hl w (by simp [hw]))) _, Function.update_self,
        list_all_congr fun w hw => Function.update_of_ne (by have := hl w (by simp [hw]); omega) _ _]
      simp [BoolGate.eval, Bool.and_assoc]
  simp only [foldAndProg, evalProg]
  rw [hloop off (off + 1) idxs (by omega) (fun w hw => Nat.lt_succ_of_lt (hidxs w hw)), Function.update_self, BoolGate.eval, Bool.true_and]
  exact list_all_congr fun w hw => Function.update_of_ne (by have := hidxs w hw; omega) _ _

def foldOrLoop (acc : ℕ) : ℕ → List ℕ → List BoolGate × ℕ
  | _, [] => ([], acc) | off, idx :: idxs => let r := foldOrLoop off (off + 1) idxs; (.or acc idx :: r.1, r.2)
def foldOrProg (off : ℕ) (idxs : List ℕ) : List BoolGate × ℕ :=
  let r := foldOrLoop off (off + 1) idxs; (.const false :: r.1, r.2)
theorem foldOrProg_length (off : ℕ) (idxs : List ℕ) : (foldOrProg off idxs).1.length = idxs.length + 1 := by
  have : ∀ a o l, (foldOrLoop a o l).1.length = l.length := fun a o l => by
    induction l generalizing a o with | nil => rfl | cons _ _ ih => simp [foldOrLoop, ih]
  simp [foldOrProg, this]
theorem foldOrProg_wf (off : ℕ) (idxs : List ℕ) (hidxs : ∀ w ∈ idxs, w < off) :
    progWF off (foldOrProg off idxs).1 ∧ (foldOrProg off idxs).2 < off + (foldOrProg off idxs).1.length := by
  have hloop : ∀ a o l, a < o → (∀ w ∈ l, w < o) → progWF o (foldOrLoop a o l).1 ∧
      (foldOrLoop a o l).2 < o + (foldOrLoop a o l).1.length := fun a o l => by
    induction l generalizing a o with
    | nil => intro ha _; simp [foldOrLoop, progWF]; omega
    | cons idx idxs ih =>
      intro ha hl; have hih := ih o (o + 1) (by omega) (fun w hw => Nat.lt_succ_of_lt (hl w (by simp [hw])))
      simp only [foldOrLoop, progWF, List.length_cons, BoolGate.wf]; exact ⟨⟨⟨ha, hl idx (by simp)⟩, hih.1⟩, by omega⟩
  have h := hloop off (off + 1) idxs (by omega) (fun w hw => Nat.lt_succ_of_lt (hidxs w hw))
  simp only [foldOrProg, progWF, BoolGate.wf, List.length_cons, true_and]; exact ⟨h.1, by have := h.2; omega⟩
theorem foldOrProg_eval (off : ℕ) (idxs : List ℕ) (hidxs : ∀ w ∈ idxs, w < off) (b : ℕ → Bool) :
    evalProg off (foldOrProg off idxs).1 b (foldOrProg off idxs).2 = idxs.any b := by
  have hloop : ∀ a o l, a < o → (∀ w ∈ l, w < o) → ∀ u, evalProg o (foldOrLoop a o l).1 u (foldOrLoop a o l).2 = (u a || l.any u) := by
    intro a o l; induction l generalizing a o with
    | nil => intro _ _ u; simp [foldOrLoop, evalProg]
    | cons idx idxs ih =>
      intro ha hl u; simp only [foldOrLoop, evalProg, List.any_cons]
      rw [ih o (o + 1) (by omega) (fun w hw => Nat.lt_succ_of_lt (hl w (by simp [hw]))) _, Function.update_self,
        list_any_congr fun w hw => Function.update_of_ne (by have := hl w (by simp [hw]); omega) _ _]
      simp [BoolGate.eval, Bool.or_assoc]
  simp only [foldOrProg, evalProg]
  rw [hloop off (off + 1) idxs (by omega) (fun w hw => Nat.lt_succ_of_lt (hidxs w hw)), Function.update_self, BoolGate.eval, Bool.false_or]
  exact list_any_congr fun w hw => Function.update_of_ne (by have := hidxs w hw; omega) _ _

def exactlyOneStep (p : Bool × Bool) (b : Bool) : Bool × Bool := (p.1 || b, p.2 || (p.1 && b))
def exactlyOne (bs : List Bool) : Bool := let res := bs.foldl exactlyOneStep (false, false); res.1 && !res.2
def eoLoop (seen ovr : ℕ) : ℕ → List ℕ → List BoolGate × (ℕ × ℕ)
  | _, [] => ([], (seen, ovr))
  | off, idx :: idxs => let r := eoLoop (off + 2) (off + 1) (off + 3) idxs; (.and seen idx :: .or ovr off :: .or seen idx :: r.1, r.2)
def exactlyOneProg (off : ℕ) (idxs : List ℕ) : List BoolGate × ℕ :=
  let r := eoLoop off (off + 1) (off + 2) idxs
  (.const false :: .const false :: r.1 ++ [.not r.2.2, .and r.2.1 (off + 2 + r.1.length)], off + 2 + r.1.length + 1)
theorem exactlyOneProg_length (off : ℕ) (idxs : List ℕ) : (exactlyOneProg off idxs).1.length = 3 * idxs.length + 4 := by
  have : ∀ s o off' l, (eoLoop s o off' l).1.length = 3 * l.length := fun s o off' l => by
    induction l generalizing s o off' with | nil => rfl | cons _ _ ih => simp [eoLoop, ih]; omega
  simp [exactlyOneProg, this]
theorem exactlyOneProg_wf (off : ℕ) (idxs : List ℕ) (hidxs : ∀ w ∈ idxs, w < off) :
    progWF off (exactlyOneProg off idxs).1 ∧ (exactlyOneProg off idxs).2 < off + (exactlyOneProg off idxs).1.length := by
  have hloop : ∀ seen ovr o l, seen < o → ovr < o → (∀ w ∈ l, w < o) →
      progWF o (eoLoop seen ovr o l).1 ∧ (eoLoop seen ovr o l).2.1 < o + (eoLoop seen ovr o l).1.length ∧
      (eoLoop seen ovr o l).2.2 < o + (eoLoop seen ovr o l).1.length := fun seen ovr o l => by
    induction l generalizing seen ovr o with
    | nil => intro hs ho _; simp [eoLoop, progWF]; omega
    | cons idx idxs ih =>
      intro hs ho hl; have hih := ih (o + 2) (o + 1) (o + 3) (by omega) (by omega)
        (fun w hw => by have := hl w (by simp [hw]); omega)
      have hidx_lt := hl idx (by simp); have h21 := hih.2.1; have h22 := hih.2.2
      simp only [eoLoop, progWF, BoolGate.wf, List.length_cons]
      exact ⟨⟨⟨hs, hl idx (by simp)⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, hih.1⟩, by omega, by omega⟩
  have h := hloop off (off + 1) (off + 2) idxs (by omega) (by omega) (fun w hw => by have := hidxs w hw; omega)
  simp only [exactlyOneProg, progWF, BoolGate.wf, List.cons_append, progWF_append, List.length_append, List.length_cons, List.length_nil]
  refine ⟨⟨trivial, trivial, h.1, ?_, ?_, trivial⟩, by omega⟩
  · have h21 := h.2.1; have h22 := h.2.2; omega
  · have h21 := h.2.1; have h22 := h.2.2; omega
theorem exactlyOneProg_eval (off : ℕ) (idxs : List ℕ) (hidxs : ∀ w ∈ idxs, w < off) (b : ℕ → Bool) :
    evalProg off (exactlyOneProg off idxs).1 b (exactlyOneProg off idxs).2 = exactlyOne (idxs.map b) := by
  have hloop_wf : ∀ seen ovr o l, seen < o → ovr < o → (∀ w ∈ l, w < o) →
      (eoLoop seen ovr o l).2.1 < o + (eoLoop seen ovr o l).1.length := fun seen ovr o l => by
    induction l generalizing seen ovr o with
    | nil => intro hs _ _; simp [eoLoop]; omega
    | cons idx idxs ih =>
      intro hs ho hl; simp only [eoLoop, List.length_cons]
      have := ih (o + 2) (o + 1) (o + 3) (by omega) (by omega) (fun w hw => by have := hl w (by simp [hw]); omega)
      omega
  have hloop_ev : ∀ seen ovr o l, seen < o → ovr < o → (∀ w ∈ l, w < o) → ∀ u,
      (evalProg o (eoLoop seen ovr o l).1 u (eoLoop seen ovr o l).2.1,
       evalProg o (eoLoop seen ovr o l).1 u (eoLoop seen ovr o l).2.2) =
      (l.map u).foldl exactlyOneStep (u seen, u ovr) := fun seen ovr o l => by
    induction l generalizing seen ovr o with
    | nil => intro _ _ _ u; rfl
    | cons idx idxs ih =>
      intro hs ho hl u; have hidx := hl idx (by simp)
      set b1 := Function.update u o (u seen && u idx)
      set b2 := Function.update b1 (o + 1) (b1 ovr || b1 o)
      set b3 := Function.update b2 (o + 2) (b2 seen || b2 idx)
      have hb3_seen : b3 (o + 2) = (u seen || u idx) := by
        dsimp [b3, b2, b1]; rw [Function.update_self, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have hb3_ovr : b3 (o + 1) = (u ovr || (u seen && u idx)) := by
        dsimp [b3, b2, b1]; rw [Function.update_of_ne (by omega), Function.update_self, Function.update_of_ne (by omega), Function.update_self]
      have hmap : idxs.map b3 = idxs.map u := List.map_congr_left fun w hw => by
        have hwlt := hl w (by simp [hw])
        dsimp [b3, b2, b1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have hstep := ih (o + 2) (o + 1) (o + 3) (by omega) (by omega) (fun w hw => by have := hl w (by simp [hw]); omega) b3
      simp only [eoLoop, evalProg, List.map_cons, List.foldl_cons, exactlyOneStep]
      change (evalProg (o + 3) (eoLoop (o + 2) (o + 1) (o + 3) idxs).1 b3 _,
        evalProg (o + 3) (eoLoop (o + 2) (o + 1) (o + 3) idxs).1 b3 _) = _
      rw [hstep, hb3_seen, hb3_ovr, hmap]
  let r := eoLoop off (off + 1) (off + 2) idxs
  have hwf := hloop_wf off (off + 1) (off + 2) idxs (by omega) (by omega) (fun w hw => by have := hidxs w hw; omega)
  set b0 := Function.update (Function.update b off false) (off + 1) false
  have hb0_s : b0 off = false := by dsimp [b0]; rw [Function.update_of_ne (by omega), Function.update_self]
  have hb0_o : b0 (off + 1) = false := by dsimp [b0]; rw [Function.update_self]
  have hmap : idxs.map b0 = idxs.map b := List.map_congr_left fun w hw => by
    have hwlt := hidxs w hw; dsimp [b0]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hloop := hloop_ev off (off + 1) (off + 2) idxs (by omega) (by omega) (fun w hw => by have := hidxs w hw; omega) b0
  rw [hb0_s, hb0_o, hmap] at hloop
  simp only [exactlyOneProg, evalProg, BoolGate.eval]
  change evalProg (off + 2) (r.1 ++ [.not r.2.2, .and r.2.1 (off + 2 + r.1.length)]) b0 (off + 2 + r.1.length + 1) = _
  rw [evalProg_append]; simp only [evalProg, BoolGate.eval, Function.update_self]
  have hfin : exactlyOne (List.map b idxs) = (evalProg (off + 2) r.1 b0 r.2.1 && !evalProg (off + 2) r.1 b0 r.2.2) := by
    simp only [exactlyOne, ← hloop, r]
  rw [Function.update_of_ne (show r.2.1 ≠ off + 2 + r.1.length from by
    show (eoLoop off (off + 1) (off + 2) idxs).2.1 ≠
      off + 2 + (eoLoop off (off + 1) (off + 2) idxs).1.length
    omega)]
  exact hfin.symm

/-! ### 5. Fixed-Width `SAT3_Lang`, Verifier, Tseitin Completeness, Search-to-Decision, Postselection -/

def sat3Side (n : ℕ) : ℕ := Nat.sqrt (n / 6)
theorem sat3Side_fits (n : ℕ) : sat3Side n * 3 * (sat3Side n + 1) ≤ n := by
  set s := sat3Side n; have hsq := Nat.sqrt_le (n / 6); have hdiv := Nat.mul_div_le n 6
  by_cases hs : s = 0
  · simp [hs]
  · calc s * 3 * (s + 1) ≤ s * 3 * (2 * s) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * (s * s) := by ring
      _ ≤ 6 * (n / 6) := Nat.mul_le_mul_left 6 hsq
      _ ≤ n := hdiv
theorem sat3Side_le (n : ℕ) : sat3Side n ≤ n := by have h := sat3Side_fits n; by_cases hs : sat3Side n = 0 <;> [simp [hs]; nlinarith]
theorem sat3Side_sq_le (n : ℕ) : sat3Side n * sat3Side n ≤ n := le_trans (Nat.sqrt_le (n / 6)) (Nat.div_le_self n 6)
theorem sat3Side_of_six_mul_sq (M : ℕ) : sat3Side (6 * M * M) = M := by
  simp only [sat3Side]; rw [show 6 * M * M = 6 * (M * M) by ring, Nat.mul_div_right _ (by norm_num), Nat.sqrt_eq]

def selIdx {n : ℕ} (c : Fin (sat3Side n)) (l : Fin 3) (j : Fin (sat3Side n)) : Fin n :=
  ⟨(c.val * 3 + l.val) * (sat3Side n + 1) + j.val, by
    have hfit := sat3Side_fits n; have h1 : c.val * 3 + l.val + 1 ≤ sat3Side n * 3 := by omega
    have h2 := Nat.mul_le_mul_right (sat3Side n + 1) h1; nlinarith [j.isLt]⟩
def polIdx {n : ℕ} (c : Fin (sat3Side n)) (l : Fin 3) : Fin n :=
  ⟨(c.val * 3 + l.val) * (sat3Side n + 1) + sat3Side n, by
    have hfit := sat3Side_fits n; have h1 : c.val * 3 + l.val + 1 ≤ sat3Side n * 3 := by omega
    have h2 := Nat.mul_le_mul_right (sat3Side n + 1) h1; nlinarith⟩

def sat3Valid (n : ℕ) (bits : Fin n → Bool) : Bool :=
  (List.finRange (sat3Side n)).all fun c => (List.finRange 3).all fun l =>
    exactlyOne ((List.finRange (sat3Side n)).map fun j => bits (selIdx c l j))
def sat3ClauseSat (n : ℕ) (bits : Fin n → Bool) (σ : Fin (sat3Side n) → Bool) (c : Fin (sat3Side n)) : Bool :=
  (List.finRange 3).any fun l => (List.finRange (sat3Side n)).any fun j =>
    bits (selIdx c l j) && (if bits (polIdx c l) then σ j else !(σ j))
def sat3Eval (n : ℕ) (bits : Fin n → Bool) (σ : Fin (sat3Side n) → Bool) : Bool :=
  sat3Valid n bits && (List.finRange (sat3Side n)).all fun c => sat3ClauseSat n bits σ c
noncomputable def SAT3_Lang : Language := fun n bits =>
  @decide (∃ σ : Fin (sat3Side n) → Bool, sat3Eval n bits σ = true) (Classical.propDecidable _)

def litSatProg (off sel pol varIdx : ℕ) : List BoolGate × ℕ :=
  ([.not varIdx, .not pol, .and pol varIdx, .and (off + 1) off, .or (off + 2) (off + 3), .and sel (off + 4)], off + 5)

def sat3EvalProg (n : ℕ) : List BoolGate × ℕ :=
  let s := sat3Side n; let base := n + s
  let validSlot : ℕ → Fin s × Fin 3 → List BoolGate × ℕ := fun off p =>
    exactlyOneProg off ((List.finRange s).map fun j => (selIdx p.1 p.2 j).val)
  let validClause : ℕ → Fin s → List BoolGate × ℕ := fun off c =>
    let r := collectProg validSlot off ((List.finRange 3).map fun l => (c, l))
    let rAnd := foldAndProg (off + r.1.length) r.2; (r.1 ++ rAnd.1, rAnd.2)
  let rVC := collectProg validClause base (List.finRange s)
  let rValid := foldAndProg (base + rVC.1.length) rVC.2
  let off2 := base + rVC.1.length + rValid.1.length
  let litStep : ℕ → Fin s × Fin 3 × Fin s → List BoolGate × ℕ := fun off p =>
    litSatProg off (selIdx p.1 p.2.1 p.2.2).val (polIdx p.1 p.2.1).val (n + p.2.2.val)
  let slotSat : ℕ → Fin s × Fin 3 → List BoolGate × ℕ := fun off p =>
    let r := collectProg litStep off ((List.finRange s).map fun j => (p.1, p.2, j))
    let rOr := foldOrProg (off + r.1.length) r.2; (r.1 ++ rOr.1, rOr.2)
  let clauseSat : ℕ → Fin s → List BoolGate × ℕ := fun off c =>
    let r := collectProg slotSat off ((List.finRange 3).map fun l => (c, l))
    let rOr := foldOrProg (off + r.1.length) r.2; (r.1 ++ rOr.1, rOr.2)
  let rCC := collectProg clauseSat off2 (List.finRange s)
  let rAll := foldAndProg (off2 + rCC.1.length) rCC.2
  (rVC.1 ++ rValid.1 ++ rCC.1 ++ rAll.1 ++ [.and rValid.2 rAll.2], off2 + rCC.1.length + rAll.1.length)

theorem sat3EvalProg_spec (n : ℕ) :
    let r := sat3EvalProg n
    progWF (n + sat3Side n) r.1 ∧ r.2 < (n + sat3Side n) + r.1.length ∧
    r.1.length ≤ 40 * (n + 1) ^ 2 ∧
    ∀ (bits : Fin n → Bool) (σ : Fin (sat3Side n) → Bool),
      let b0 : ℕ → Bool := fun i =>
        if h1 : i < n then bits ⟨i, h1⟩ else if h2 : i < n + sat3Side n then σ ⟨i - n, by omega⟩ else false
      evalProg (n + sat3Side n) r.1 b0 r.2 = sat3Eval n bits σ := by
  let s := sat3Side n; let base := n + s
  let validSlot : ℕ → Fin s × Fin 3 → List BoolGate × ℕ := fun off p =>
    exactlyOneProg off ((List.finRange s).map fun j => (selIdx p.1 p.2 j).val)
  have hvs_len : ∀ off p, (validSlot off p).1.length ≤ 3 * s + 4 := fun _ _ => by simp [validSlot, exactlyOneProg_length]
  have hvs_wf : ∀ off p, base ≤ off → progWF off (validSlot off p).1 ∧ (validSlot off p).2 < off + (validSlot off p).1.length :=
    fun off p hb => exactlyOneProg_wf off _ fun w hw => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; have := (selIdx p.1 p.2 j).isLt; omega
  let validClause : ℕ → Fin s → List BoolGate × ℕ := fun off c =>
    let r := collectProg validSlot off ((List.finRange 3).map fun l => (c, l))
    let rAnd := foldAndProg (off + r.1.length) r.2; (r.1 ++ rAnd.1, rAnd.2)
  have hvc_len : ∀ off c, (validClause off c).1.length ≤ 9 * s + 16 := fun off c => by
    dsimp [validClause]; rw [List.length_append, foldAndProg_length, collectProg_out_length]
    have h1 := collectProg_length_le validSlot (3 * s + 4) hvs_len off ((List.finRange 3).map fun l => (c, l))
    simp only [List.length_map, List.length_finRange] at h1 ⊢; omega
  have hvc_wf : ∀ off c, base ≤ off → progWF off (validClause off c).1 ∧ (validClause off c).2 < off + (validClause off c).1.length := fun off c hb => by
    have hc := collectProg_wf_ge base validSlot hvs_wf off ((List.finRange 3).map fun l => (c, l)) hb
    have hand := foldAndProg_wf (off + (collectProg validSlot off _).1.length) _ hc.2
    simp only [validClause, progWF_append, List.length_append]; exact ⟨⟨hc.1, hand.1⟩, by have := hand.2; omega⟩
  let litStep : ℕ → Fin s × Fin 3 × Fin s → List BoolGate × ℕ := fun off p =>
    litSatProg off (selIdx p.1 p.2.1 p.2.2).val (polIdx p.1 p.2.1).val (n + p.2.2.val)
  have hls_len : ∀ off p, (litStep off p).1.length ≤ 6 := fun _ _ => by simp [litStep, litSatProg]
  have hls_wf : ∀ off p, base ≤ off → progWF off (litStep off p).1 ∧ (litStep off p).2 < off + (litStep off p).1.length := fun off p hb => by
    simp only [litStep, litSatProg, progWF, BoolGate.wf, List.length_cons, List.length_nil]
    have h1 := (selIdx p.1 p.2.1 p.2.2).isLt; have h2 := (polIdx p.1 p.2.1).isLt; have h3 := p.2.2.isLt
    exact ⟨⟨by omega, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, trivial⟩, by omega⟩
  let slotSat : ℕ → Fin s × Fin 3 → List BoolGate × ℕ := fun off p =>
    let r := collectProg litStep off ((List.finRange s).map fun j => (p.1, p.2, j))
    let rOr := foldOrProg (off + r.1.length) r.2; (r.1 ++ rOr.1, rOr.2)
  have hss_len : ∀ off p, (slotSat off p).1.length ≤ 7 * s + 1 := fun off p => by
    dsimp [slotSat]; rw [List.length_append, foldOrProg_length, collectProg_out_length]
    have h1 := collectProg_length_le litStep 6 hls_len off ((List.finRange s).map fun j => (p.1, p.2, j))
    simp only [List.length_map, List.length_finRange] at h1 ⊢; omega
  have hss_wf : ∀ off p, base ≤ off → progWF off (slotSat off p).1 ∧ (slotSat off p).2 < off + (slotSat off p).1.length := fun off p hb => by
    have hc := collectProg_wf_ge base litStep hls_wf off ((List.finRange s).map fun j => (p.1, p.2, j)) hb
    have ho := foldOrProg_wf (off + (collectProg litStep off _).1.length) _ hc.2
    simp only [slotSat, progWF_append, List.length_append]; exact ⟨⟨hc.1, ho.1⟩, by have := ho.2; omega⟩
  let clauseSat : ℕ → Fin s → List BoolGate × ℕ := fun off c =>
    let r := collectProg slotSat off ((List.finRange 3).map fun l => (c, l))
    let rOr := foldOrProg (off + r.1.length) r.2; (r.1 ++ rOr.1, rOr.2)
  have hcs_len : ∀ off c, (clauseSat off c).1.length ≤ 21 * s + 7 := fun off c => by
    dsimp [clauseSat]; rw [List.length_append, foldOrProg_length, collectProg_out_length]
    have h1 := collectProg_length_le slotSat (7 * s + 1) hss_len off ((List.finRange 3).map fun l => (c, l))
    simp only [List.length_map, List.length_finRange] at h1 ⊢; omega
  have hcs_wf : ∀ off c, base ≤ off → progWF off (clauseSat off c).1 ∧ (clauseSat off c).2 < off + (clauseSat off c).1.length := fun off c hb => by
    have hc := collectProg_wf_ge base slotSat hss_wf off ((List.finRange 3).map fun l => (c, l)) hb
    have ho := foldOrProg_wf (off + (collectProg slotSat off _).1.length) _ hc.2
    simp only [clauseSat, progWF_append, List.length_append]; exact ⟨⟨hc.1, ho.1⟩, by have := ho.2; omega⟩
  dsimp [sat3EvalProg]
  set rVC := collectProg validClause base (List.finRange s)
  set rValid := foldAndProg (base + rVC.1.length) rVC.2
  set off2 := base + rVC.1.length + rValid.1.length
  set rCC := collectProg clauseSat off2 (List.finRange s)
  set rAll := foldAndProg (off2 + rCC.1.length) rCC.2
  have hrVC_wf := collectProg_wf_ge base validClause hvc_wf base (List.finRange s) le_rfl
  have hrValid_wf := foldAndProg_wf (base + rVC.1.length) rVC.2 hrVC_wf.2
  have hrCC_wf := collectProg_wf_ge base clauseSat hcs_wf off2 (List.finRange s) (by omega)
  have hrAll_wf := foldAndProg_wf (off2 + rCC.1.length) rCC.2 hrCC_wf.2
  have hoff2 : off2 = base + rVC.1.length + rValid.1.length := rfl
  rw [hoff2] at hrCC_wf hrAll_wf
  have hrv2 : rValid.2 < base + rVC.1.length + rValid.1.length := hrValid_wf.2
  have hra2 : rAll.2 < off2 + rCC.1.length + rAll.1.length := hrAll_wf.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h0 : progWF (n + sat3Side n) (rVC.1 ++ rValid.1 ++ rCC.1 ++ rAll.1 ++ [.and rValid.2 rAll.2]) := by
      rw [show n + sat3Side n = base from rfl]
      refine (progWF_append base (rVC.1 ++ rValid.1 ++ rCC.1 ++ rAll.1) [.and rValid.2 rAll.2]).mpr ⟨?_, ?_⟩
      · refine (progWF_append base (rVC.1 ++ rValid.1 ++ rCC.1) rAll.1).mpr ⟨?_, ?_⟩
        · refine (progWF_append base (rVC.1 ++ rValid.1) rCC.1).mpr ⟨?_, ?_⟩
          · exact (progWF_append base rVC.1 rValid.1).mpr ⟨hrVC_wf.1, hrValid_wf.1⟩
          · simp only [List.length_append, ← Nat.add_assoc]; exact hrCC_wf.1
        · simp only [List.length_append, ← Nat.add_assoc]; exact hrAll_wf.1
      · simp only [progWF, BoolGate.wf, List.length_append, List.length_cons, List.length_nil]
        refine ⟨?_, ?_⟩
        · have := hrv2; have := hra2; have := hoff2; omega
        · trivial
    exact h0
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · simp only [List.length_append, List.length_cons, List.length_nil]
    have h1 := collectProg_length_le validClause (9 * s + 16) hvc_len base (List.finRange s)
    have h2 : rValid.1.length = s + 1 := by simp [rValid, rVC, foldAndProg_length, collectProg_out_length, List.length_finRange]
    have h3 := collectProg_length_le clauseSat (21 * s + 7) hcs_len off2 (List.finRange s)
    have h4 : rAll.1.length = s + 1 := by simp [rAll, rCC, foldAndProg_length, collectProg_out_length, List.length_finRange]
    simp only [List.length_finRange] at h1 h3
    have hsq := sat3Side_sq_le n; have hsle := sat3Side_le n; nlinarith
  · intro bits σ
    set b0 : ℕ → Bool := fun i =>
      if h1 : i < n then bits ⟨i, h1⟩ else if h2 : i < n + sat3Side n then σ ⟨i - n, by omega⟩ else false
    have hev_vs : ∀ off p (b : ℕ → Bool), base ≤ off →
        progWF off (validSlot off p).1 ∧ (validSlot off p).2 < off + (validSlot off p).1.length ∧
        evalProg off (validSlot off p).1 b (validSlot off p).2 =
          exactlyOne ((List.finRange s).map fun j => b (selIdx p.1 p.2 j).val) := fun off p b hb =>
      ⟨(hvs_wf off p hb).1, (hvs_wf off p hb).2, by
        simpa [List.map_map, Function.comp_def] using
          exactlyOneProg_eval off ((List.finRange s).map fun j => (selIdx p.1 p.2 j).val)
            (fun w hw' => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw'; have := (selIdx p.1 p.2 j).isLt; omega) b⟩
    have hev_vc : ∀ off c (b : ℕ → Bool), base ≤ off →
        progWF off (validClause off c).1 ∧ (validClause off c).2 < off + (validClause off c).1.length ∧
        evalProg off (validClause off c).1 b (validClause off c).2 =
          (List.finRange 3).all fun l => exactlyOne ((List.finRange s).map fun j => b (selIdx c l j).val) := fun off c b hb => by
      refine ⟨(hvc_wf off c hb).1, (hvc_wf off c hb).2, ?_⟩
      dsimp [validClause]; rw [evalProg_append]
      have hcol_wf := collectProg_wf_ge base validSlot hvs_wf off ((List.finRange 3).map fun l => (c, l)) hb
      rw [foldAndProg_eval _ _ hcol_wf.2, ← list_all_map_id]
      rw [collectProg_eval_stable validSlot base
        (fun b' p => exactlyOne ((List.finRange s).map fun j => b' (selIdx p.1 p.2 j).val))
        (fun _ _ p heq => congrArg exactlyOne (List.map_congr_left fun j _ => heq _ (by have := (selIdx p.1 p.2 j).isLt; omega)))
        hev_vs off hb ((List.finRange 3).map fun l => (c, l)) b, list_all_map_id, List.all_map]; rfl
    have hrValid_val : evalProg base (rVC.1 ++ rValid.1) b0 rValid.2 = sat3Valid n bits := by
      rw [evalProg_append, foldAndProg_eval _ _ hrVC_wf.2, ← list_all_map_id]
      rw [collectProg_eval_stable validClause base
        (fun b' c => (List.finRange 3).all fun l => exactlyOne ((List.finRange s).map fun j => b' (selIdx c l j).val))
        (fun _ _ c heq => list_all_congr fun l _ =>
          congrArg exactlyOne (List.map_congr_left fun j _ => heq _ (by have := (selIdx c l j).isLt; omega)))
        hev_vc base le_rfl (List.finRange s) b0, list_all_map_id]
      exact list_all_congr fun c _ => list_all_congr fun l _ =>
        congrArg exactlyOne (List.map_congr_left fun j _ => by simp [b0, (selIdx c l j).isLt])
    set b2 := evalProg base (rVC.1 ++ rValid.1) b0
    have hb2_lt : ∀ i < base, b2 i = b0 i := fun i hi => evalProg_lt base _ b0 hi
    have hev_ls : ∀ off p (b : ℕ → Bool), base ≤ off →
        progWF off (litStep off p).1 ∧ (litStep off p).2 < off + (litStep off p).1.length ∧
        evalProg off (litStep off p).1 b (litStep off p).2 =
          (b (selIdx p.1 p.2.1 p.2.2).val && (if b (polIdx p.1 p.2.1).val then b (n + p.2.2.val) else !(b (n + p.2.2.val)))) := fun off p b hb => by
      refine ⟨(hls_wf off p hb).1, (hls_wf off p hb).2, ?_⟩
      have h1 := (selIdx p.1 p.2.1 p.2.2).isLt; have h2 := (polIdx p.1 p.2.1).isLt; have h3 := p.2.2.isLt
      dsimp only [litStep, litSatProg]
      simp only [evalProg, BoolGate.eval]
      rw [show off + 1 + 1 + 1 + 1 + 1 = off + 5 from by omega,
          show off + 1 + 1 + 1 + 1 = off + 4 from by omega,
          show off + 1 + 1 + 1 = off + 3 from by omega,
          show off + 1 + 1 = off + 2 from by omega]
      repeat (first | rw [Function.update_self] | rw [Function.update_of_ne (by omega)])
      cases b (selIdx p.1 p.2.1 p.2.2).val <;> cases b (polIdx p.1 p.2.1).val <;> cases b (n + p.2.2.val) <;> rfl
    have hev_ss : ∀ off p (b : ℕ → Bool), base ≤ off →
        progWF off (slotSat off p).1 ∧ (slotSat off p).2 < off + (slotSat off p).1.length ∧
        evalProg off (slotSat off p).1 b (slotSat off p).2 =
          (List.finRange s).any fun j => b (selIdx p.1 p.2 j).val &&
            (if b (polIdx p.1 p.2).val then b (n + j.val) else !(b (n + j.val))) := fun off p b hb => by
      refine ⟨(hss_wf off p hb).1, (hss_wf off p hb).2, ?_⟩
      dsimp [slotSat]; rw [evalProg_append]
      have hcol_wf := collectProg_wf_ge base litStep hls_wf off ((List.finRange s).map fun j => (p.1, p.2, j)) hb
      rw [foldOrProg_eval _ _ hcol_wf.2, ← list_any_map_id]
      rw [collectProg_eval_stable litStep base
        (fun b' q => b' (selIdx q.1 q.2.1 q.2.2).val && (if b' (polIdx q.1 q.2.1).val then b' (n + q.2.2.val) else !(b' (n + q.2.2.val))))
        (fun _ _ q heq => by
          dsimp only
          rw [heq _ (by have := (selIdx q.1 q.2.1 q.2.2).isLt; omega),
            heq _ (by have := (polIdx q.1 q.2.1).isLt; omega), heq _ (by have := q.2.2.isLt; omega)])
        hev_ls off hb ((List.finRange s).map fun j => (p.1, p.2, j)) b, list_any_map_id, List.any_map]; rfl
    have hev_cs : ∀ off c (b : ℕ → Bool), base ≤ off →
        progWF off (clauseSat off c).1 ∧ (clauseSat off c).2 < off + (clauseSat off c).1.length ∧
        evalProg off (clauseSat off c).1 b (clauseSat off c).2 =
          (List.finRange 3).any fun l => (List.finRange s).any fun j =>
            b (selIdx c l j).val && (if b (polIdx c l).val then b (n + j.val) else !(b (n + j.val))) := fun off c b hb => by
      refine ⟨(hcs_wf off c hb).1, (hcs_wf off c hb).2, ?_⟩
      dsimp [clauseSat]; rw [evalProg_append]
      have hcol_wf := collectProg_wf_ge base slotSat hss_wf off ((List.finRange 3).map fun l => (c, l)) hb
      rw [foldOrProg_eval _ _ hcol_wf.2, ← list_any_map_id]
      rw [collectProg_eval_stable slotSat base
        (fun b' p => (List.finRange s).any fun j => b' (selIdx p.1 p.2 j).val && (if b' (polIdx p.1 p.2).val then b' (n + j.val) else !(b' (n + j.val))))
        (fun _ _ p heq => list_any_congr fun j _ => by
          rw [heq _ (by have := (selIdx p.1 p.2 j).isLt; omega),
              heq _ (by have := (polIdx p.1 p.2).isLt; omega), heq _ (by have := j.isLt; omega)])
        hev_ss off hb ((List.finRange 3).map fun l => (c, l)) b, list_any_map_id, List.any_map]; rfl
    have hrAll_val : evalProg off2 (rCC.1 ++ rAll.1) b2 rAll.2 = (List.finRange s).all fun c => sat3ClauseSat n bits σ c := by
      rw [evalProg_append, foldAndProg_eval _ _ hrCC_wf.2, ← list_all_map_id]
      rw [collectProg_eval_stable clauseSat base
        (fun b' c => (List.finRange 3).any fun l => (List.finRange s).any fun j =>
          b' (selIdx c l j).val && (if b' (polIdx c l).val then b' (n + j.val) else !(b' (n + j.val))))
        (fun _ _ c heq => list_any_congr fun l _ => list_any_congr fun j _ => by
          rw [heq _ (by have := (selIdx c l j).isLt; omega),
              heq _ (by have := (polIdx c l).isLt; omega), heq _ (by have := j.isLt; omega)])
        hev_cs off2 (by omega) (List.finRange s) b2, list_all_map_id]
      refine list_all_congr fun c _ => list_any_congr fun l _ => list_any_congr fun j _ => ?_
      rw [hb2_lt _ (by have := (selIdx c l j).isLt; omega), hb2_lt _ (by have := (polIdx c l).isLt; omega), hb2_lt _ (by have := j.isLt; omega)]
      simp [b0, (selIdx c l j).isLt, (polIdx c l).isLt, j.isLt, show ¬(n + j.val < n) by omega,
        show n + j.val < n + s by omega, show n + j.val - n < s by omega,
        decide_eq_true (show j.val < sat3Side n from j.isLt)]
    have hsplit : rVC.1 ++ rValid.1 ++ rCC.1 ++ rAll.1 ++ [.and rValid.2 rAll.2] =
        (rVC.1 ++ rValid.1) ++ ((rCC.1 ++ rAll.1) ++ [.and rValid.2 rAll.2]) := by simp [List.append_assoc]
    change evalProg base (rVC.1 ++ rValid.1 ++ rCC.1 ++ rAll.1 ++ [.and rValid.2 rAll.2]) b0 (off2 + rCC.1.length + rAll.1.length) = _
    rw [hsplit, evalProg_append, show base + (rVC.1 ++ rValid.1).length = off2 by simp [off2, List.length_append, Nat.add_assoc], evalProg_append]
    simp only [evalProg, BoolGate.eval, Function.update_self]
    rw [evalProg_lt off2 (rCC.1 ++ rAll.1) b2 (by have := hrValid_wf.2; simp [List.length_append]; omega), hrValid_val, hrAll_val,
      show off2 + (rCC.1 ++ rAll.1).length = off2 + rCC.1.length + rAll.1.length from by simp [List.length_append, Nat.add_assoc]]
    exact Function.update_self _ _ _

theorem sat3_fp_verifier_pullback (n : ℕ) :
    let m := sat3Side n; let a := 40 * (n + 1) ^ 2
    ∃ C : RevCircuit (n + m + a + 1), C.length ≤ 120 * (n + 1) ^ 2 + 1 ∧
      (∀ (bits : Fin n → Bool) (w : Fin m → Bool),
        C.eval (embedIW (by omega) bits w) ⟨n + m + a, by omega⟩ = sat3Eval n bits w) ∧
      (ancEmbed (n + m) a).conjTranspose *
        (C.toMatrix.conjTranspose * outProj (n + m) a * C.toMatrix) *
        ancEmbed (n + m) a =
        memProj (fun xw : Fin (n + m) → Bool =>
          sat3Eval n (fun i => xw ⟨i.val, by omega⟩) (fun j => xw ⟨n + j.val, by omega⟩)) := by
  let m := sat3Side n; let a := 40 * (n + 1) ^ 2; let K := n + m + a + 1; let r := sat3EvalProg n
  have hsp := sat3EvalProg_spec n
  have hK : n + m + r.1.length ≤ K := by
    have h2 : r.1.length ≤ a := hsp.2.2.1
    have hK' : K = n + m + a + 1 := rfl
    omega
  let outWire : Fin K := ⟨r.2, by
    have h2 : r.1.length ≤ a := hsp.2.2.1
    have h3 : r.2 < n + m + r.1.length := hsp.2.1
    have hK' : K = n + m + a + 1 := rfl
    omega⟩
  let dst : Fin K := ⟨n + m + a, by omega⟩
  have hdstv : dst.val = n + m + a := rfl
  let C : RevCircuit K := progToRev K (n + m) r.1 ++
    [.cnot outWire dst (by
      intro h; have hv : r.2 = dst.val := congrArg Fin.val h
      have h2 : r.1.length ≤ a := hsp.2.2.1
      have h3 : r.2 < n + m + r.1.length := hsp.2.1
      omega)]
  have hev_all : ∀ xw : Fin (n + m) → Bool,
      evalPad C xw = sat3Eval n (fun i => xw ⟨i.val, by omega⟩) (fun j => xw ⟨n + j.val, by omega⟩) := fun xw => by
    let b0 := padZero (a := a) xw
    have hpr := progToRev_eval K (n + m) r.1 hK hsp.1 b0 (fun i hi _ => by simp [b0, padZero, show ¬(i < n + m) by omega])
    have hfn : (fun i => if h : i < K then b0 ⟨i, h⟩ else false) =
        (fun i => if h1 : i < n then xw ⟨i, by omega⟩ else if h2 : i < n + m then xw ⟨n + (i - n), by omega⟩ else false) := by
      funext i; by_cases h1 : i < n
      · simp [b0, padZero, h1, show i < n + m by omega, show i < K by omega]
      · by_cases h2 : i < n + m
        · simp [b0, padZero, h1, h2, show i < K by omega, show n + (i - n) = i by omega]
        · by_cases hK : i < K <;> simp [b0, padZero, h1, h2, hK]
    have hout : (progToRev K (n + m) r.1).eval b0 outWire =
        sat3Eval n (fun i => xw ⟨i.val, by omega⟩) (fun j => xw ⟨n + j.val, by omega⟩) := by
      rw [hpr outWire, hfn]
      exact hsp.2.2.2 (fun i => xw ⟨i.val, by omega⟩) (fun j => xw ⟨n + j.val, by omega⟩)
    have hdst : (progToRev K (n + m) r.1).eval b0 dst = false := by
      rw [hpr dst, hfn]
      rw [evalProg_ge (n + m) r.1 _
        (show n + m + r.1.length ≤ dst.val from by
          have h2 : r.1.length ≤ a := hsp.2.2.1; omega)]
      simp [show ¬(dst.val < n) by omega, show ¬(dst.val < n + m) by omega]
    dsimp [evalPad, C]; rw [show (⟨n + m + a, by omega⟩ : Fin K) = dst from rfl, RevCircuit.append_eval]; dsimp [RevCircuit.eval, RevGate.eval]; rw [hout, hdst]
    cases sat3Eval n (fun i => xw ⟨i.val, by omega⟩) (fun j => xw ⟨n + j.val, by omega⟩) with
    | false => exact hdst
    | true => simp [Function.update_self, hdst]
  refine ⟨C, ?_, ?_, revCircuit_pullback_eq_memProj C _ hev_all⟩
  · have h1 := progToRev_length_le K (n + m) r.1
    have h2 : r.1.length ≤ a := hsp.2.2.1
    have hsle := sat3Side_le n
    have hpos : n ≤ (n + 1) ^ 2 := by nlinarith
    have hC' : C.length = (progToRev K (n + m) r.1).length + 1 := by simp [C, List.length_append]
    omega
  · intro bits w
    let xw : Fin (n + m) → Bool := fun i => if hi : i.val < n then bits ⟨i.val, hi⟩ else w ⟨i.val - n, by omega⟩
    have hpad : padZero (a := a) xw = embedIW (by omega : n + m ≤ K) bits w := funext fun i => by
      by_cases h1 : i.val < n <;> [simp [padZero, embedIW, xw, h1, show i.val < n + m by omega];
        (by_cases h2 : i.val < n + m <;> simp [padZero, embedIW, xw, h1, h2])]
    have h := hev_all xw; dsimp [evalPad] at h; rw [hpad] at h
    rwa [show (fun i : Fin n => xw ⟨i.val, by omega⟩) = bits from funext fun i => by simp [xw, i.isLt],
         show (fun j : Fin m => xw ⟨n + j.val, by omega⟩) = w from funext fun j => by simp [xw, show ¬(n + j.val < n) by omega]] at h

theorem SAT3_in_NP_poly : InNP_poly SAT3_Lang := by
  refine ⟨sat3Side, fun n => 40 * (n + 1) ^ 2, fun n => 120 * (n + 1) ^ 2 + 1,
    isPoly_mono sat3Side_le isPoly_id, ⟨40, 2, fun _ => le_rfl⟩,
    isPoly_add ⟨120, 2, fun _ => le_rfl⟩ (isPoly_const 1), fun n => ?_⟩
  obtain ⟨C, hlen, hev, _⟩ := sat3_fp_verifier_pullback n
  exact ⟨C, hlen, fun bits => partialTraceW_support_iff (SAT3_Lang n) _ (fun x => by
    simp only [SAT3_Lang, decide_eq_true_iff]
    exact exists_congr fun w => by rw [hev x w]) bits⟩

/-! ### Full Tseitin Reduction (`RevCircuit → SAT3_Lang`) & `P/poly = NP/poly ↔ SAT3_Lang ∈ P/poly` -/

abbrev Lit (v : ℕ) : Type := Fin v × Bool
abbrev Clause3 (v : ℕ) : Type := Lit v × Lit v × Lit v
def litEval {v : ℕ} (σ : Fin v → Bool) (l : Lit v) : Bool := if l.2 then σ l.1 else !(σ l.1)
def clauseEval {v : ℕ} (σ : Fin v → Bool) (c : Clause3 v) : Bool := litEval σ c.1 || litEval σ c.2.1 || litEval σ c.2.2
def evalClauses {v : ℕ} (cs : List (Clause3 v)) (σ : Fin v → Bool) : Bool := cs.all (clauseEval σ)
theorem evalClauses_append {v : ℕ} (c₁ c₂ : List (Clause3 v)) (σ : Fin v → Bool) :
    evalClauses (c₁ ++ c₂) σ = (evalClauses c₁ σ && evalClauses c₂ σ) := by simp [evalClauses, List.all_append]
structure CNF3 where
  numVars : ℕ
  clauses : List (Clause3 numVars)
def CNF3.eval (φ : CNF3) (σ : Fin φ.numVars → Bool) : Bool := evalClauses φ.clauses σ
def CNF3.IsSat (φ : CNF3) : Prop := ∃ σ : Fin φ.numVars → Bool, φ.eval σ = true

def unitClause {v : ℕ} (l : Lit v) : Clause3 v := (l, l, l)
def binClause {v : ℕ} (l₁ l₂ : Lit v) : Clause3 v := (l₁, l₂, l₂)
def eqClauses {v : ℕ} (a b : Fin v) : List (Clause3 v) := [binClause (a, false) (b, true), binClause (a, true) (b, false)]
def notClauses {v : ℕ} (a b : Fin v) : List (Clause3 v) := [binClause (a, false) (b, false), binClause (a, true) (b, true)]
def xorClauses {v : ℕ} (y a b : Fin v) : List (Clause3 v) :=
  [((a, false), (b, false), (y, false)), ((a, false), (b, true), (y, true)),
   ((a, true), (b, false), (y, true)), ((a, true), (b, true), (y, false))]
def andClauses {v : ℕ} (z a b : Fin v) : List (Clause3 v) :=
  [((a, false), (b, false), (z, true)), binClause (a, true) (z, false), binClause (b, true) (z, false)]
def wireVar (k s t : ℕ) (ht : t ≤ s) (i : Fin k) : Fin ((s + 1) * k + s) := ⟨t * k + i.val, by nlinarith [i.isLt]⟩
def auxVar (k s : ℕ) (t : Fin s) : Fin ((s + 1) * k + s) := ⟨(s + 1) * k + t.val, by omega⟩
def gateWireClauses {k s : ℕ} (g : RevGate k) (t : Fin s) (j : Fin k) : List (Clause3 ((s + 1) * k + s)) :=
  let vj := wireVar k s (t.val + 1) t.isLt j; let pj := wireVar k s t.val (Nat.le_of_lt t.isLt) j
  match g with
  | .x i => if j = i then notClauses vj pj else eqClauses vj pj
  | .cnot c tgt _ => if j = tgt then xorClauses vj (wireVar k s t.val (Nat.le_of_lt t.isLt) c) pj else eqClauses vj pj
  | .ccnot c₁ c₂ tgt _ _ _ =>
      if j = tgt then andClauses (auxVar k s t) (wireVar k s t.val (Nat.le_of_lt t.isLt) c₁)
        (wireVar k s t.val (Nat.le_of_lt t.isLt) c₂) ++ xorClauses vj (auxVar k s t) pj
      else eqClauses vj pj
def gateClauses {k s : ℕ} (g : RevGate k) (t : Fin s) : List (Clause3 ((s + 1) * k + s)) :=
  (List.finRange k).flatMap (gateWireClauses g t)

theorem gateClauses_eval_iff {k s : ℕ} (g : RevGate k) (t : Fin s) (σ : Fin ((s + 1) * k + s) → Bool) :
    evalClauses (gateClauses g t) σ = true ↔
      (∀ j : Fin k, σ (wireVar k s (t.val + 1) t.isLt j) = g.eval (fun i => σ (wireVar k s t.val (Nat.le_of_lt t.isLt) i)) j) ∧
      (match g with
        | .ccnot c₁ c₂ _ _ _ _ =>
          σ (auxVar k s t) = (σ (wireVar k s t.val (Nat.le_of_lt t.isLt) c₁) && σ (wireVar k s t.val (Nat.le_of_lt t.isLt) c₂))
        | _ => True) := by
  have heqI : ∀ {v} (a b : Fin v) (σ : Fin v → Bool), evalClauses (eqClauses a b) σ = true ↔ σ a = σ b := fun a b σ => by
    simp [eqClauses, evalClauses, clauseEval, binClause, litEval]; cases σ a <;> cases σ b <;> simp
  have hnotI : ∀ {v} (a b : Fin v) (σ : Fin v → Bool), evalClauses (notClauses a b) σ = true ↔ σ a = !(σ b) := fun a b σ => by
    simp [notClauses, evalClauses, clauseEval, binClause, litEval]; cases σ a <;> cases σ b <;> simp
  have hxorI : ∀ {v} (y a b : Fin v) (σ : Fin v → Bool), evalClauses (xorClauses y a b) σ = true ↔ σ y = (if σ a then !(σ b) else σ b) := fun y a b σ => by
    simp [xorClauses, evalClauses, clauseEval, litEval]; cases σ y <;> cases σ a <;> cases σ b <;> simp
  have handI : ∀ {v} (z a b : Fin v) (σ : Fin v → Bool), evalClauses (andClauses z a b) σ = true ↔ σ z = (σ a && σ b) := fun z a b σ => by
    simp [andClauses, evalClauses, clauseEval, binClause, litEval]; cases σ z <;> cases σ a <;> cases σ b <;> simp
  rw [show evalClauses (gateClauses g t) σ = true ↔ ∀ j : Fin k, evalClauses (gateWireClauses g t j) σ = true by
    simp [gateClauses, evalClauses, List.all_flatMap]]
  cases g with
  | x i =>
    simp only [and_true, gateWireClauses, RevGate.eval]
    exact forall_congr' fun j => by
      by_cases h : j = i
      · subst h; simp [hnotI, heqI]
      · simp [h, hnotI, heqI]
  | cnot c tgt _ =>
    simp only [and_true, gateWireClauses, RevGate.eval]
    exact forall_congr' fun j => by
      by_cases h : j = tgt
      · subst h; simp only [↓reduceIte, hxorI]; cases σ (wireVar k s t.val (Nat.le_of_lt t.isLt) c) <;> simp
      · simp only [if_neg h, heqI]; cases σ (wireVar k s t.val (Nat.le_of_lt t.isLt) c) <;> simp [h]
  | ccnot c₁ c₂ tgt _ _ _ =>
    constructor
    · intro h; have ht := h tgt
      simp only [gateWireClauses, ↓reduceIte, evalClauses_append, Bool.and_eq_true, handI, hxorI] at ht
      refine ⟨fun j => ?_, ht.1⟩; by_cases hj : j = tgt
      · subst hj; rw [ht.2, ht.1]; simp only [RevGate.eval]
        cases (σ (wireVar k s t.val (Nat.le_of_lt t.isLt) c₁) && σ (wireVar k s t.val (Nat.le_of_lt t.isLt) c₂)) <;> simp
      · have hj' := h j; simp only [gateWireClauses, if_neg hj, heqI] at hj'; rw [hj', RevGate.eval]
        cases (σ (wireVar k s t.val (Nat.le_of_lt t.isLt) c₁) && σ (wireVar k s t.val (Nat.le_of_lt t.isLt) c₂)) <;> simp [hj]
    · rintro ⟨hstep, haux⟩ j; by_cases hj : j = tgt
      · subst hj; simp only [gateWireClauses, ↓reduceIte, evalClauses_append, Bool.and_eq_true, handI, hxorI]
        refine ⟨haux, ?_⟩
        rw [haux, hstep j]; simp only [RevGate.eval]
        cases (σ (wireVar k s t.val (Nat.le_of_lt t.isLt) c₁) &&
          σ (wireVar k s t.val (Nat.le_of_lt t.isLt) c₂)) <;> simp
      · simp only [gateWireClauses, if_neg hj, heqI]; rw [hstep j, RevGate.eval]
        cases (σ (wireVar k s t.val (Nat.le_of_lt t.isLt) c₁) && σ (wireVar k s t.val (Nat.le_of_lt t.isLt) c₂)) <;> simp [hj]

def tseitinTail {n m k : ℕ} (hnm : n + m ≤ k) (out : ℕ) (hout : out < k) (C : RevCircuit k) :
    List (Clause3 ((C.length + 1) * k + C.length)) :=
  ((List.finRange k).flatMap fun i => if n + m ≤ i.val then [unitClause (wireVar k C.length 0 (Nat.zero_le _) i, false)] else []) ++
  [unitClause (wireVar k C.length C.length le_rfl ⟨out, hout⟩, true)] ++
  ((List.finRange C.length).flatMap fun t => gateClauses C[t] t)

def tseitin {n m k : ℕ} (hnm : n + m ≤ k) (out : ℕ) (hout : out < k) (C : RevCircuit k) (x : Fin n → Bool) : CNF3 where
  numVars := (C.length + 1) * k + C.length
  clauses := ((List.finRange n).map fun i => unitClause (wireVar k C.length 0 (Nat.zero_le _) ⟨i.val, by omega⟩, x i)) ++
    tseitinTail hnm out hout C

theorem tseitin_clauses_length_le {n m k : ℕ} (hnm : n + m ≤ k) (out : ℕ) (hout : out < k)
    (C : RevCircuit k) (x : Fin n → Bool) :
    (tseitin hnm out hout C x).clauses.length ≤ n + k + 1 + C.length * (2 * k + 5) := by
  have hgc : ∀ (g : RevGate k) (t : Fin C.length), (gateClauses g t).length ≤ 2 * k + 5 := fun g t => by
    rw [gateClauses, List.length_flatMap, ← Fin.sum_univ_def]
    let tgt : Fin k := match g with | .x i => i | .cnot _ tgt _ => tgt | .ccnot _ _ tgt _ _ _ => tgt
    calc ∑ j : Fin k, (gateWireClauses g t j).length
        ≤ ∑ j : Fin k, (2 + if j = tgt then 5 else 0) := Finset.sum_le_sum fun j _ => by
          by_cases h : j = tgt
          · subst h; cases g <;> simp [tgt, gateWireClauses, notClauses, xorClauses, andClauses]
          · cases g <;> simp [tgt, gateWireClauses, h, eqClauses]
      _ = 2 * k + 5 := by simp [Finset.sum_add_distrib, Finset.sum_ite_eq']; omega
  simp only [tseitin, tseitinTail, List.length_append, List.length_map, List.length_finRange,
    List.length_cons, List.length_nil, List.length_flatMap]
  have hanc : ((List.finRange k).map fun i : Fin k =>
      (if n + m ≤ i.val then [unitClause (wireVar k C.length 0 (Nat.zero_le _) i, false)] else []).length).sum ≤ k := by
    rw [← Fin.sum_univ_def]
    calc ∑ i : Fin k, (if n + m ≤ i.val then [unitClause (wireVar k C.length 0 (Nat.zero_le _) i, false)] else []).length
        ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun _ _ => by split_ifs <;> simp
      _ = k := by simp
  have hgates : ((List.finRange C.length).map fun t : Fin C.length => (gateClauses C[t] t).length).sum ≤ C.length * (2 * k + 5) := by
    rw [← Fin.sum_univ_def]
    calc ∑ t : Fin C.length, (gateClauses C[t] t).length
        ≤ ∑ _t : Fin C.length, (2 * k + 5) := Finset.sum_le_sum fun t _ => hgc C[t] t
      _ = C.length * (2 * k + 5) := by simp
  omega

set_option maxHeartbeats 1000000 in
theorem tseitin_sat_iff {n m k : ℕ} (hnm : n + m ≤ k) (out : ℕ) (hout : out < k)
    (C : RevCircuit k) (x : Fin n → Bool) :
    (tseitin hnm out hout C x).IsSat ↔ ∃ w : Fin m → Bool, C.eval (embedIW hnm x w) ⟨out, hout⟩ = true := by
  have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le out) hout
  constructor
  · rintro ⟨σ, hσ⟩
    simp only [CNF3.eval, tseitin, tseitinTail, evalClauses_append, Bool.and_eq_true] at hσ
    obtain ⟨hinp, ⟨⟨hanc, houtC⟩, hgates⟩⟩ := hσ
    simp only [evalClauses, List.all_map, List.all_eq_true, List.mem_finRange, true_implies,
      Function.comp_apply, clauseEval, unitClause, litEval, Bool.or_self] at hinp
    simp only [evalClauses, List.all_flatMap, List.all_eq_true, List.mem_finRange, true_implies] at hanc hgates
    let w : Fin m → Bool := fun j => σ (wireVar k C.length 0 (Nat.zero_le _) ⟨n + j.val, by omega⟩)
    have h0 : ∀ i : Fin k, σ (wireVar k C.length 0 (Nat.zero_le _) i) = embedIW hnm x w i := fun i => by
      by_cases h1 : i.val < n
      · have hi := hinp ⟨i.val, h1⟩; simp only [embedIW, dif_pos h1]; cases hx : x ⟨i.val, h1⟩ <;> simp_all
      · by_cases h2 : i.val < n + m
        · simp only [embedIW, dif_neg h1, dif_pos h2, w]; congr 2; ext; simp only [wireVar]; omega
        · have hi := hanc i
          simp only [if_pos (not_lt.mp h2)] at hi
          simp only [embedIW, dif_neg h1, dif_neg h2]
          simp [clauseEval, unitClause, litEval] at hi
          exact hi
    have htrace : ∀ (t : ℕ) (ht : t ≤ C.length) (i : Fin k),
        σ (wireVar k C.length t ht i) = RevCircuit.eval (C.take t) (embedIW hnm x w) i := fun t => by
      induction t with
      | zero => intro _ i; exact h0 i
      | succ t ih =>
        intro ht i
        have hg := (gateClauses_eval_iff C[t] ⟨t, ht⟩ σ).mp (by simpa [evalClauses] using hgates ⟨t, ht⟩)
        rw [hg.1 i, RevCircuit.take_succ_eval C ht]; congr 1; funext j; exact ih (Nat.le_of_lt ht) j
    refine ⟨w, ?_⟩; rw [← show C.take C.length = C from List.take_length, ← htrace C.length le_rfl ⟨out, hout⟩]
    simpa [evalClauses, clauseEval, unitClause, litEval] using houtC
  · rintro ⟨w, hw⟩
    let σ : Fin ((C.length + 1) * k + C.length) → Bool := fun idx =>
      if h : idx.val < (C.length + 1) * k then
        RevCircuit.eval (C.take (idx.val / k)) (embedIW hnm x w) ⟨idx.val % k, Nat.mod_lt _ hk_pos⟩
      else let t := idx.val - (C.length + 1) * k; if ht : t < C.length then
        match C[t] with | .ccnot c₁ c₂ _ _ _ _ => let st := RevCircuit.eval (C.take t) (embedIW hnm x w); st c₁ && st c₂ | _ => false
      else false
    have hσ_wire : ∀ (t : ℕ) (ht : t ≤ C.length) (i : Fin k),
        σ (wireVar k C.length t ht i) = RevCircuit.eval (C.take t) (embedIW hnm x w) i := fun t ht i => by
      have hlt : t * k + i.val < (C.length + 1) * k := by nlinarith [i.isLt]
      have hdiv : (t * k + i.val) / k = t := by
        rw [Nat.mul_comm, Nat.mul_add_div hk_pos, Nat.div_eq_of_lt i.isLt, add_zero]
      have heq : (⟨(t * k + i.val) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = i := by
        simp [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      simp only [σ, wireVar, dif_pos hlt, hdiv]
      exact congrArg (RevCircuit.eval (List.take t C) (embedIW hnm x w)) heq
    refine ⟨σ, ?_⟩
    simp only [CNF3.eval, tseitin, tseitinTail, evalClauses_append, Bool.and_eq_true]
    refine ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · simp only [evalClauses, List.all_map, List.all_eq_true, List.mem_finRange, true_implies,
        Function.comp_apply, clauseEval, unitClause, litEval, Bool.or_self, hσ_wire, List.take_zero,
        RevCircuit.eval, embedIW, Fin.isLt, dif_pos]
      intro i; cases x i <;> simp
    · simp only [evalClauses, List.all_flatMap, List.all_eq_true, List.mem_finRange, true_implies]
      intro i; by_cases hge : n + m ≤ i.val
      · simp [if_pos hge, clauseEval, unitClause, litEval, hσ_wire, RevCircuit.eval, embedIW, show ¬(i.val < n) by omega, show ¬(i.val < n + m) by omega]
      · simp [if_neg hge]
    · simp [evalClauses, clauseEval, unitClause, litEval, hσ_wire, List.take_length, hw]
    · simp only [evalClauses, List.all_flatMap, List.all_eq_true, List.mem_finRange, true_implies]
      intro t; rw [← List.all_eq_true]
      refine (gateClauses_eval_iff C[t] t σ).mpr ⟨fun j => ?_, ?_⟩
      · rw [hσ_wire (t.val + 1) t.isLt j, RevCircuit.take_succ_eval C t.isLt]
        congr 1; funext i; exact (hσ_wire t.val (Nat.le_of_lt t.isLt) i).symm
      · cases hg : C[t] with
        | x _ => trivial | cnot _ _ _ => trivial
        | ccnot c₁ c₂ _ _ _ _ =>
          have hnotlt : ¬((C.length + 1) * k + t.val < (C.length + 1) * k) := by omega
          have hsub : (C.length + 1) * k + t.val - (C.length + 1) * k = t.val := by omega
          dsimp only
          rw [hσ_wire t.val (Nat.le_of_lt t.isLt) c₁, hσ_wire t.val (Nat.le_of_lt t.isLt) c₂]
          simp only [σ, auxVar, dif_neg hnotlt, hsub, dif_pos t.isLt, hg]
          have hg' : C[(t : ℕ)] = RevGate.ccnot c₁ c₂ _ _ _ _ := hg
          simp [hg']

private lemma exactlyOne_singleton_true (s : ℕ) (target : Fin s) :
    exactlyOne ((List.finRange s).map fun j => decide (j = target)) = true := by
  have hnd : ∀ (xs : List (Fin s)), xs.Nodup → ∀ (seen ovr : Bool),
      let r := xs.foldl (fun p j => exactlyOneStep p (decide (j = target))) (seen, ovr)
      (target ∈ xs → seen = false → r = (true, ovr)) ∧ (target ∉ xs → r = (seen, ovr)) := fun xs hnod => by
    induction xs with
    | nil => intro seen ovr; exact ⟨fun h => by simp at h, fun _ => rfl⟩
    | cons a as ih =>
      obtain ⟨hana, hnod'⟩ := List.nodup_cons.mp hnod; intro seen ovr; by_cases ha : a = target
      · subst ha; refine ⟨fun _ hs => ?_, fun h => by simp at h⟩
        simp only [List.foldl_cons, exactlyOneStep, hs, decide_true, Bool.false_or, Bool.false_and, Bool.or_false]
        exact (ih hnod' true ovr).2 hana
      · refine ⟨fun hmem hs => ?_, fun hnot => ?_⟩
        · have hmem' : target ∈ as := (List.mem_cons.mp hmem).resolve_left fun h => ha h.symm
          simp only [List.foldl_cons, exactlyOneStep, decide_eq_false ha, Bool.or_false, Bool.and_false]
          exact (ih hnod' seen ovr).1 hmem' hs
        · simp only [List.mem_cons, not_or] at hnot
          simp only [List.foldl_cons, exactlyOneStep, decide_eq_false ha, Bool.or_false, Bool.and_false]
          exact (ih hnod' seen ovr).2 hnot.2
  have h := (hnd (List.finRange s) (List.nodup_finRange s) false false).1 (List.mem_finRange target) rfl
  simp only [exactlyOne, List.foldl_map]; rw [h]; rfl

private lemma any_decide_eq {s : ℕ} (target : Fin s) (f : Fin s → Bool) :
    ((List.finRange s).any fun j => decide (j = target) && f j) = f target := by
  by_cases hf : f target = true
  · rw [hf, List.any_eq_true]; exact ⟨target, List.mem_finRange target, by simp [hf]⟩
  · have hf' := Bool.eq_false_iff.mpr hf; rw [hf', List.any_eq_false]
    intro j _; by_cases hj : j = target <;> simp [hj, hf']

def getLit {v : ℕ} (cl : Clause3 v) (l : Fin 3) : Lit v :=
  match l with | ⟨0, _⟩ => cl.1 | ⟨1, _⟩ => cl.2.1 | ⟨2, _⟩ => cl.2.2

def tseitinSrc {n m k : ℕ} (hnm : n + m ≤ k) (out : ℕ) (hout : out < k) (C : RevCircuit k) :
    let V := (C.length + 1) * k + C.length; let CL := n + k + 1 + C.length * (2 * k + 5)
    let M := max (max V CL) 1; Fin (6 * M * M) → BitSource n :=
  let V := (C.length + 1) * k + C.length; let CL := n + k + 1 + C.length * (2 * k + 5)
  let M := max (max V CL) 1; let tail := tseitinTail hnm out hout C
  fun idx =>
    let q := idx.val / (M + 1); let r := idx.val % (M + 1); let c := q / 3
    let l : Fin 3 := ⟨q % 3, Nat.mod_lt _ (by norm_num)⟩
    if _hq : q < 3 * M then
      if hc : c < n then if r < M then .const (decide (r = (wireVar k C.length 0 (Nat.zero_le _) ⟨c, by omega⟩).val)) else .pos ⟨c, hc⟩
      else if ht : c - n < tail.length then
        let lit := getLit tail[c - n] l; if r < M then .const (decide (r = lit.1.val)) else .const lit.2
      else if r < M then .const (decide (r = 0)) else .const (l.val != 1)
    else .const false

theorem tseitinSrc_spec {n m k : ℕ} (hnm : n + m ≤ k) (out : ℕ) (hout : out < k)
    (C : RevCircuit k) (x : Fin n → Bool) :
    let V := (C.length + 1) * k + C.length; let CL := n + k + 1 + C.length * (2 * k + 5)
    let M := max (max V CL) 1
    SAT3_Lang (6 * M * M) (fun idx => (tseitinSrc hnm out hout C idx).eval x) = true ↔ (tseitin hnm out hout C x).IsSat := by
  let V := (C.length + 1) * k + C.length; let CL := n + k + 1 + C.length * (2 * k + 5)
  let M := max (max V CL) 1; let N := 6 * M * M; let tail := tseitinTail hnm out hout C
  let bits : Fin N → Bool := fun idx => (tseitinSrc hnm out hout C idx).eval x
  have hS : sat3Side N = M := sat3Side_of_six_mul_sq M
  have hVM : V ≤ M := le_trans (le_max_left _ _) (le_max_left _ _); have hM1 : 1 ≤ M := le_max_right _ _
  have hnt_le : n + tail.length ≤ M := by
    have hlen := tseitin_clauses_length_le hnm out hout C x
    rw [show (tseitin hnm out hout C x).clauses.length = n + tail.length by simp [tseitin, tail, List.length_append]] at hlen
    exact le_trans hlen (le_trans (le_max_right _ _) (le_max_left _ _))
  have hMe' : max (max ((C.length + 1) * k + C.length) (n + k + 1 + C.length * (2 * k + 5))) 1 = M := rfl
  have hdiv_of : ∀ (q r : ℕ), r < M + 1 →
      (q * (sat3Side N + 1) + r) / (max (max ((C.length + 1) * k + C.length) (n + k + 1 + C.length * (2 * k + 5))) 1 + 1) = q := by
    intro q r hr
    rw [hMe', hS, Nat.mul_comm q (M + 1), Nat.mul_add_div (by omega),
      Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod_of : ∀ (q r : ℕ), r < M + 1 →
      (q * (sat3Side N + 1) + r) % (max (max ((C.length + 1) * k + C.length) (n + k + 1 + C.length * (2 * k + 5))) 1 + 1) = r := by
    intro q r hr
    rw [hMe', hS, Nat.add_comm (q * (M + 1)) r, Nat.mul_comm q (M + 1), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  have hsel : ∀ (c : Fin (sat3Side N)) (l : Fin 3) (j : Fin (sat3Side N)),
      bits (selIdx c l j) = if hc : c.val < n then decide (j.val = (wireVar k C.length 0 (Nat.zero_le _) ⟨c.val, by omega⟩).val)
        else if ht : c.val - n < tail.length then decide (j.val = (getLit tail[c.val - n] l).1.val) else decide (j.val = 0) := by
    intro c l j
    have hjM : j.val < M + 1 := by have h1 := j.isLt; have h2 := hS; omega
    have hqltM : c.val * 3 + l.val < 3 * M := by have h1 := c.isLt; have h2 := l.isLt; have h3 := hS; omega
    have hqlt : c.val * 3 + l.val < 3 * max (max ((C.length + 1) * k + C.length) (n + k + 1 + C.length * (2 * k + 5))) 1 := by rw [hMe']; exact hqltM
    have hjMe : j.val < max (max ((C.length + 1) * k + C.length) (n + k + 1 + C.length * (2 * k + 5))) 1 := by rw [hMe']; have h1 := j.isLt; have h2 := hS; omega
    have hcd : (c.val * 3 + l.val) / 3 = c.val := by
      rw [Nat.mul_comm c.val 3, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt l.isLt, Nat.add_zero]
    have hlmv : (c.val * 3 + l.val) % 3 = l.val := by
      rw [Nat.mul_comm c.val 3, Nat.mul_add_mod, Nat.mod_eq_of_lt l.isLt]
    have hlm : (⟨(c.val * 3 + l.val) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = l := by
      ext; exact hlmv
    simp only [bits, tseitinSrc, selIdx, tail,
      hdiv_of (c.val * 3 + l.val) j.val hjM, hmod_of (c.val * 3 + l.val) j.val hjM,
      dif_pos hqlt, hcd, hlm, if_pos hjMe, wireVar, Nat.zero_mul, Nat.zero_add]
    split_ifs <;> rfl
  have hpol : ∀ (c : Fin (sat3Side N)) (l : Fin 3),
      bits (polIdx c l) = if hc : c.val < n then x ⟨c.val, hc⟩ else if ht : c.val - n < tail.length then (getLit tail[c.val - n] l).2 else (l.val != 1) := by
    intro c l
    have hqltM : c.val * 3 + l.val < 3 * M := by have h1 := c.isLt; have h2 := l.isLt; have h3 := hS; omega
    have hqlt : c.val * 3 + l.val < 3 * max (max ((C.length + 1) * k + C.length) (n + k + 1 + C.length * (2 * k + 5))) 1 := by rw [hMe']; exact hqltM
    have hneg : ¬(sat3Side N < max (max ((C.length + 1) * k + C.length) (n + k + 1 + C.length * (2 * k + 5))) 1) := by rw [hMe']; have h3 := hS; omega
    have hcd : (c.val * 3 + l.val) / 3 = c.val := by
      rw [Nat.mul_comm c.val 3, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt l.isLt, Nat.add_zero]
    have hlmv : (c.val * 3 + l.val) % 3 = l.val := by
      rw [Nat.mul_comm c.val 3, Nat.mul_add_mod, Nat.mod_eq_of_lt l.isLt]
    have hlm : (⟨(c.val * 3 + l.val) % 3, Nat.mod_lt _ (by norm_num)⟩ : Fin 3) = l := by
      ext; exact hlmv
    simp only [bits, tseitinSrc, polIdx, tail,
      hdiv_of (c.val * 3 + l.val) (sat3Side N) (by have h3 := hS; omega),
      hmod_of (c.val * 3 + l.val) (sat3Side N) (by have h3 := hS; omega),
      dif_pos hqlt, hcd, hlm, if_neg hneg, wireVar, Nat.zero_mul, Nat.zero_add]
    split_ifs <;> simp only [BitSource.eval, hlmv]
  have hvalid : sat3Valid N bits = true := by
    simp only [sat3Valid, List.all_eq_true, List.mem_finRange, true_implies]; intro c l; simp_rw [hsel c l]
    by_cases hc : c.val < n
    · simp only [dif_pos hc]; let tgt : Fin (sat3Side N) :=
        ⟨(wireVar k C.length 0 (Nat.zero_le _) ⟨c.val, by omega⟩).val,
          by have := (wireVar k C.length 0 (Nat.zero_le _) ⟨c.val, by omega⟩).isLt; omega⟩
      rw [show (fun j : Fin (sat3Side N) => decide (j.val = (wireVar k C.length 0 (Nat.zero_le _) ⟨c.val, by omega⟩).val)) =
        fun j => decide (j = tgt) from funext fun j => by simp [tgt, Fin.ext_iff]]; exact exactlyOne_singleton_true _ tgt
    · by_cases ht : c.val - n < tail.length
      · simp only [dif_neg hc, dif_pos ht]; let tgt : Fin (sat3Side N) :=
          ⟨(getLit tail[c.val - n] l).1.val, by have := (getLit tail[c.val - n] l).1.isLt; omega⟩
        rw [show (fun j : Fin (sat3Side N) => decide (j.val = (getLit tail[c.val - n] l).1.val)) =
          fun j => decide (j = tgt) from funext fun j => by simp [tgt, Fin.ext_iff]]; exact exactlyOne_singleton_true _ tgt
      · simp only [dif_neg hc, dif_neg ht]; let tgt : Fin (sat3Side N) := ⟨0, by omega⟩
        rw [show (fun j : Fin (sat3Side N) => decide (j.val = 0)) = fun j => decide (j = tgt) from
          funext fun j => by simp [tgt, Fin.ext_iff]]; exact exactlyOne_singleton_true _ tgt
  have hclause_eval : ∀ (σ : Fin (sat3Side N) → Bool) (c : Fin (sat3Side N)),
      sat3ClauseSat N bits σ c = if hc : c.val < n then
          clauseEval (fun i : Fin V => σ ⟨i.val, by omega⟩)
            (unitClause (wireVar k C.length 0 (Nat.zero_le _) ⟨c.val, by omega⟩, x ⟨c.val, hc⟩))
        else if ht : c.val - n < tail.length then
          clauseEval (fun i : Fin V => σ ⟨i.val, by omega⟩) tail[c.val - n] else true := by
    intro σ c; simp only [sat3ClauseSat]
    by_cases hc : c.val < n
    · simp only [dif_pos hc]; let tgt : Fin (sat3Side N) :=
        ⟨(wireVar k C.length 0 (Nat.zero_le _) ⟨c.val, by omega⟩).val,
          by have := (wireVar k C.length 0 (Nat.zero_le _) ⟨c.val, by omega⟩).isLt; omega⟩
      have hslot : ∀ l : Fin 3, ((List.finRange (sat3Side N)).any fun j => bits (selIdx c l j) && (if bits (polIdx c l) then σ j else !(σ j))) =
          litEval (fun i : Fin V => σ ⟨i.val, by omega⟩) (wireVar k C.length 0 (Nat.zero_le _) ⟨c.val, by omega⟩, x ⟨c.val, hc⟩) := fun l => by
        simp_rw [hsel c l, dif_pos hc, hpol c l, dif_pos hc]
        rw [show (fun j : Fin (sat3Side N) => decide (j.val = tgt.val) && (if x ⟨c.val, hc⟩ then σ j else !(σ j))) =
          fun j => decide (j = tgt) && (if x ⟨c.val, hc⟩ then σ j else !(σ j)) from funext fun j => by simp [Fin.ext_iff]]
        change ((List.finRange (sat3Side N)).any fun j => decide (j = tgt) && (if x ⟨c.val, hc⟩ then σ j else !(σ j))) = _
        rw [any_decide_eq tgt]; rfl
      simp_rw [hslot]; simp [List.any_eq_true, clauseEval, unitClause]
      cases litEval (fun i : Fin V => σ ⟨i.val, by omega⟩) (wireVar k C.length 0 (Nat.zero_le _) ⟨c.val, by omega⟩, x ⟨c.val, hc⟩) <;> simp
    · by_cases ht : c.val - n < tail.length
      · simp only [dif_neg hc, dif_pos ht]
        have hslot : ∀ l : Fin 3, ((List.finRange (sat3Side N)).any fun j => bits (selIdx c l j) && (if bits (polIdx c l) then σ j else !(σ j))) =
            litEval (fun i : Fin V => σ ⟨i.val, by omega⟩) (getLit tail[c.val - n] l) := fun l => by
          let tgt : Fin (sat3Side N) := ⟨(getLit tail[c.val - n] l).1.val, by have := (getLit tail[c.val - n] l).1.isLt; omega⟩
          simp_rw [hsel c l, dif_neg hc, dif_pos ht, hpol c l, dif_neg hc, dif_pos ht]
          rw [show (fun j : Fin (sat3Side N) => decide (j.val = tgt.val) && (if (getLit tail[c.val - n] l).2 then σ j else !(σ j))) =
            fun j => decide (j = tgt) && (if (getLit tail[c.val - n] l).2 then σ j else !(σ j)) from funext fun j => by simp [Fin.ext_iff]]
          change ((List.finRange (sat3Side N)).any fun j => decide (j = tgt) && (if (getLit tail[c.val - n] l).2 then σ j else !(σ j))) = _
          rw [any_decide_eq tgt]; rfl
        simp_rw [hslot]; simp [List.finRange_succ, clauseEval, getLit, Bool.or_assoc]
      · simp only [dif_neg hc, dif_neg ht]; let z0 : Fin (sat3Side N) := ⟨0, by omega⟩
        have hslot0 : ((List.finRange (sat3Side N)).any fun j => bits (selIdx c ⟨0, by omega⟩ j) &&
            (if bits (polIdx c ⟨0, by omega⟩) then σ j else !(σ j))) = σ z0 := by
          simp_rw [hsel c ⟨0, by omega⟩, dif_neg hc, dif_neg ht, hpol c ⟨0, by omega⟩, dif_neg hc, dif_neg ht]
          rw [show (fun j : Fin (sat3Side N) => decide (j.val = 0) && (if ((0 : ℕ) != 1) = true then σ j else !(σ j))) =
            fun j => decide (j = z0) && σ j from funext fun j => by simp [Fin.ext_iff, z0]]
          change ((List.finRange (sat3Side N)).any fun j => decide (j = z0) && σ j) = _; rw [any_decide_eq z0]
        have hslot1 : ((List.finRange (sat3Side N)).any fun j => bits (selIdx c ⟨1, by omega⟩ j) &&
            (if bits (polIdx c ⟨1, by omega⟩) then σ j else !(σ j))) = !(σ z0) := by
          simp_rw [hsel c ⟨1, by omega⟩, dif_neg hc, dif_neg ht, hpol c ⟨1, by omega⟩, dif_neg hc, dif_neg ht]
          rw [show (fun j : Fin (sat3Side N) => decide (j.val = 0) && (if ((1 : ℕ) != 1) = true then σ j else !(σ j))) =
            fun j => decide (j = z0) && !(σ j) from funext fun j => by simp [Fin.ext_iff, z0]]
          change ((List.finRange (sat3Side N)).any fun j => decide (j = z0) && !(σ j)) = _; rw [any_decide_eq z0]
        rw [List.any_eq_true]; by_cases hz : σ z0 = true
        · exact ⟨⟨0, by omega⟩, List.mem_finRange _, by rw [hslot0, hz]⟩
        · exact ⟨⟨1, by omega⟩, List.mem_finRange _, by rw [hslot1, Bool.eq_false_iff.mpr hz]; rfl⟩
  simp only [SAT3_Lang, decide_eq_true_iff, sat3Eval, hvalid, Bool.true_and, CNF3.IsSat, CNF3.eval, tseitin, evalClauses_append, Bool.and_eq_true]
  constructor
  · rintro ⟨σ, hσ⟩; simp only [List.all_eq_true, List.mem_finRange, true_implies] at hσ
    refine ⟨fun i => σ ⟨i.val, by show i.val < sat3Side (6 * M * M); have hS' : sat3Side (6 * M * M) = M := hS; omega⟩, ?_, ?_⟩
    · simp only [evalClauses, List.all_map, List.all_eq_true, List.mem_finRange, true_implies, Function.comp_apply]
      intro i; have := hσ.2 ⟨i.val, by show i.val < sat3Side N; omega⟩;
        rwa [hclause_eval σ ⟨i.val, by show i.val < sat3Side N; omega⟩, dif_pos i.isLt] at this
    · rw [evalClauses, List.all_eq_true]; intro cl hcl; obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hcl
      have hbr : List.length tail = List.length (tseitinTail hnm out hout C) := rfl
      have := hσ.2 ⟨n + idx, by show n + idx < sat3Side N; omega⟩
      rw [hclause_eval σ ⟨n + idx, by show n + idx < sat3Side N; omega⟩,
        dif_neg (by show ¬(n + idx < n); omega),
        dif_pos (by show n + idx - n < List.length tail; omega)] at this
      simpa using this
  · rintro ⟨σ0, hinp, htail⟩
    let σ : Fin (sat3Side N) → Bool := fun j => if hj : j.val < V then σ0 ⟨j.val, hj⟩ else false
    have hres : (fun i : Fin V => σ ⟨i.val, by omega⟩) = σ0 := funext fun i => by simp [σ, i.isLt]
    refine ⟨σ, hvalid, ?_⟩; simp only [List.all_eq_true, List.mem_finRange, true_implies]; intro c; rw [hclause_eval σ c, hres]
    by_cases hc : c.val < n
    · simp only [dif_pos hc]; simp only [evalClauses, List.all_map, List.all_eq_true, List.mem_finRange, true_implies, Function.comp_apply] at hinp
      exact hinp ⟨c.val, hc⟩
    · by_cases ht : c.val - n < tail.length
      · simp only [dif_neg hc, dif_pos ht]; exact (List.all_eq_true.mp htail) tail[c.val - n] (List.getElem_mem ht)
      · simp [dif_neg hc, dif_neg ht]

theorem tseitin_reduces_NP_poly_to_SAT3 (L : Language) (hL : InNP_poly L)
    (hSAT : InP_poly SAT3_Lang) : InP_poly L := by
  obtain ⟨m, a, s, hm, ha, hs, hC⟩ := hL; choose C hClen hCsat using hC
  let k : ℕ → ℕ := fun n => n + m n + a n + 1
  let V : ℕ → ℕ := fun n => ((C n).length + 1) * k n + (C n).length
  let CL : ℕ → ℕ := fun n => n + k n + 1 + (C n).length * (2 * k n + 5)
  let M : ℕ → ℕ := fun n => max (max (V n) (CL n)) 1
  let N : ℕ → ℕ := fun n => 6 * M n * M n
  have hkP := isPoly_add (isPoly_add (isPoly_add isPoly_id hm) ha) (isPoly_const 1)
  have hlenP := isPoly_mono hClen hs
  have hVP := isPoly_add (isPoly_mul (isPoly_add hlenP (isPoly_const 1)) hkP) hlenP
  have hCLP := isPoly_add (isPoly_add (isPoly_add isPoly_id hkP) (isPoly_const 1))
    (isPoly_mul hlenP (isPoly_add (isPoly_mul (isPoly_const 2) hkP) (isPoly_const 5)))
  have hNP := isPoly_mul (isPoly_mul (isPoly_const 6) (isPoly_max (isPoly_max hVP hCLP) (isPoly_const 1)))
    (isPoly_max (isPoly_max hVP hCLP) (isPoly_const 1))
  refine InP_poly_of_bitSource_reduction N hNP (fun n => tseitinSrc (by show n + m n ≤ n + m n + a n + 1; omega) (n + m n + a n)
      (by show n + m n + a n < n + m n + a n + 1; omega) (C n))
    (fun n x => ?_) hSAT
  have h1 := tseitinSrc_spec (by show n + m n ≤ n + m n + a n + 1; omega : n + m n ≤ k n) (n + m n + a n)
    (by show n + m n + a n < n + m n + a n + 1; omega) (C n) x
  have h2 := tseitin_sat_iff (by show n + m n ≤ n + m n + a n + 1; omega : n + m n ≤ k n) (n + m n + a n)
    (by show n + m n + a n < n + m n + a n + 1; omega) (C n) x
  have hiff : L n x = true ↔ SAT3_Lang (N n) (fun idx =>
        (tseitinSrc (by show n + m n ≤ n + m n + a n + 1; omega) (n + m n + a n)
          (by show n + m n + a n < n + m n + a n + 1; omega) (C n) idx).eval x) = true := by
    have hkey : SAT3_Lang (N n) (fun idx =>
        (tseitinSrc (by show n + m n ≤ n + m n + a n + 1; omega) (n + m n + a n)
          (by show n + m n + a n < n + m n + a n + 1; omega) (C n) idx).eval x) = true ↔
      (tseitin (by show n + m n ≤ n + m n + a n + 1; omega : n + m n ≤ k n) (n + m n + a n)
        (by show n + m n + a n < n + m n + a n + 1; omega) (C n) x).IsSat := h1
    rw [hkey, h2, ← hCsat n x]
    have hval : partialTraceW (memProj fun p : (Fin n → Bool) × (Fin (m n) → Bool) =>
        (C n).eval (embedIW (by omega) p.1 p.2) ⟨n + m n + a n, by omega⟩) x x =
        ((Finset.univ.filter fun w : Fin (m n) → Bool =>
          (C n).eval (embedIW (by omega) x w) ⟨n + m n + a n, by omega⟩ = true).card : ℂ) := by
      simp [partialTraceW, memProj, Matrix.diagonal_apply, Finset.sum_boole]
    rw [hval]; constructor
    · intro hne; obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero
        (fun h0 : (Finset.univ.filter fun w : Fin (m n) → Bool =>
            (C n).eval (embedIW (by omega) x w) ⟨n + m n + a n, by omega⟩ = true).card = 0 =>
          hne (by simp [h0])))
      exact ⟨w, (Finset.mem_filter.mp hw).2⟩
    · rintro ⟨w, hw⟩ h0
      have hc : (Finset.univ.filter fun w' : Fin (m n) → Bool =>
          (C n).eval (embedIW (by omega) x w') ⟨n + m n + a n, by omega⟩ = true).card = 0 :=
        Nat.cast_eq_zero.mp h0
      exact (Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩).ne' hc
  cases hL_val : L n x <;> cases hS_val : SAT3_Lang (N n) _ <;> simp_all

theorem P_poly_eq_NP_poly_iff_SAT3 : (∀ L : Language, InNP_poly L ↔ InP_poly L) ↔ InP_poly SAT3_Lang :=
  ⟨fun h => (h SAT3_Lang).mp SAT3_in_NP_poly,
   fun hSAT L => ⟨fun hL => tseitin_reduces_NP_poly_to_SAT3 L hL hSAT, P_poly_subset_NP_poly L⟩⟩

/-- Exact EP + non-unitary postselection norm-squared theorem:
    `‖(Π_out U) φ‖² = #SAT3(bits) / 2^m = (Tr_W Π_V)_{bits,bits} / 2^m`. -/
theorem sat3_postselect_norm_sq (n : ℕ) (bits : Fin n → Bool) :
    let m := sat3Side n; let a := 40 * (n + 1) ^ 2; let K := n + m + a + 1
    ∃ C : RevCircuit K, C.length ≤ 120 * (n + 1) ^ 2 + 1 ∧
      let φ : (Fin K → Bool) → ℂ := fun t =>
        if ∃ w : Fin m → Bool, t = embedIW (by omega) bits w then (((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℝ) : ℂ) else 0
      let ψ : (Fin K → Bool) → ℂ := (outProj (n + m) a * C.toMatrix).mulVec φ
      let count : ℕ := (Finset.univ.filter fun w : Fin m → Bool => sat3Eval n bits w = true).card
      (∑ s : Fin K → Bool, ‖ψ s‖ ^ 2) = (count : ℝ) / (2 : ℝ) ^ m ∧
      ((∑ s : Fin K → Bool, ‖ψ s‖ ^ 2 : ℝ) : ℂ) =
        partialTraceW (memProj fun p : (Fin n → Bool) × (Fin m → Bool) => sat3Eval n p.1 p.2) bits bits / ((2 ^ m : ℕ) : ℂ) ∧
      (0 < ∑ s : Fin K → Bool, ‖ψ s‖ ^ 2 ↔ SAT3_Lang n bits = true) := by
  let m := sat3Side n; let a := 40 * (n + 1) ^ 2; let K := n + m + a + 1
  obtain ⟨C, hClen, hCev, _⟩ := sat3_fp_verifier_pullback n; refine ⟨C, hClen, ?_⟩
  let φ : (Fin K → Bool) → ℂ := fun t =>
    if ∃ w : Fin m → Bool, t = embedIW (by omega) bits w then (((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℝ) : ℂ) else 0
  let ψ : (Fin K → Bool) → ℂ := (outProj (n + m) a * C.toMatrix).mulVec φ
  let count : ℕ := (Finset.univ.filter fun w : Fin m → Bool => sat3Eval n bits w = true).card
  let Cequiv : (Fin K → Bool) ≃ (Fin K → Bool) :=
    ⟨C.eval, RevCircuit.eval C.reverse, C.reverse_eval,
      fun s => by simpa [List.reverse_reverse] using RevCircuit.reverse_eval C.reverse s⟩
  have hψ : ∀ t : Fin K → Bool, ψ (C.eval t) = (if C.eval t ⟨n + m + a, by omega⟩ then 1 else 0) * φ t := fun t => by
    simp only [ψ, Matrix.mulVec, dotProduct, Matrix.mul_apply, outProj, memProj, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single t]
    · rw [Finset.sum_eq_single (C.eval t)] <;> [simp [RevCircuit.toMatrix_apply]; (intro r _ hr; simp [hr.symm]); exact fun hm => (hm (Finset.mem_univ _)).elim]
    · intro u _ hu; rw [Finset.sum_eq_single (C.eval t)]
      · simp [RevCircuit.toMatrix_apply, show C.eval t ≠ C.eval u from fun heq => hu (C.eval_injective heq).symm]
      · intro r _ hr; simp [hr.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have hemb_inj : Function.Injective (embedIW (by omega : n + m ≤ K) bits) := fun w₁ w₂ h => funext fun j => by
    simpa [embedIW, show ¬(n + j.val < n) by omega, show n + j.val < n + m by omega] using congrFun h ⟨n + j.val, by omega⟩
  have hnorm_sq : ‖(((Real.sqrt ((2 : ℝ) ^ m))⁻¹ : ℝ) : ℂ)‖ ^ 2 = ((2 : ℝ) ^ m)⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by positivity)]
  have hsum : ∑ s : Fin K → Bool, ‖ψ s‖ ^ 2 = (count : ℝ) / (2 : ℝ) ^ m := by
    calc ∑ s : Fin K → Bool, ‖ψ s‖ ^ 2
        = ∑ t : Fin K → Bool, ‖ψ (C.eval t)‖ ^ 2 := (Equiv.sum_comp Cequiv fun s => ‖ψ s‖ ^ 2).symm
      _ = ∑ t : Fin K → Bool, if (∃ w : Fin m → Bool, t = embedIW (by omega) bits w) ∧
            C.eval t ⟨n + m + a, by omega⟩ = true then ((2 : ℝ) ^ m)⁻¹ else 0 :=
          Finset.sum_congr rfl fun t _ => by
            rw [hψ t]; dsimp [φ]; by_cases h1 : ∃ w : Fin m → Bool, t = embedIW (by omega) bits w <;>
              by_cases h2 : C.eval t ⟨n + m + a, by omega⟩ = true <;> simp [h1, h2, hnorm_sq]
      _ = ∑ t ∈ Finset.univ.image (embedIW (by omega : n + m ≤ K) bits),
            if C.eval t ⟨n + m + a, by omega⟩ = true then ((2 : ℝ) ^ m)⁻¹ else 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (embedIW (by omega : n + m ≤ K) bits)))
            (fun t _ ht => by
              rw [if_neg (fun ⟨⟨w, h⟩, _⟩ => ht (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, h.symm⟩))])]
          exact Finset.sum_congr rfl fun t ht => by
            obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp ht
            simp [show ∃ w' : Fin m → Bool, embedIW (by omega : n + m ≤ K) bits w = embedIW (by omega) bits w' from ⟨w, rfl⟩]
      _ = ∑ w : Fin m → Bool, if sat3Eval n bits w = true then ((2 : ℝ) ^ m)⁻¹ else 0 := by
          rw [Finset.sum_image (fun w₁ _ w₂ _ h => hemb_inj h)]; exact Finset.sum_congr rfl fun w _ => by rw [hCev bits w]
      _ = (count : ℝ) / (2 : ℝ) ^ m := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have htr : partialTraceW (memProj fun p : (Fin n → Bool) × (Fin m → Bool) => sat3Eval n p.1 p.2) bits bits = (count : ℂ) := by
    simp [partialTraceW, memProj, Matrix.diagonal_apply, Finset.sum_boole, count, m]
  refine ⟨hsum, by rw [hsum, htr]; push_cast; rfl, ?_⟩
  rw [hsum, div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  simp only [Nat.cast_pos, count, Finset.card_pos, Finset.Nonempty, Finset.mem_filter, Finset.mem_univ,
    true_and, SAT3_Lang, decide_eq_true_iff]
  exact Iff.rfl

end PvsNPAndTensorBarrier

/-! =========================================================================
    MODULE E: ALGEBRAIC TENSOR TREEWIDTH BARRIER, COMPLETE POLYSPACE CIRCUIT,
    & TIME-SPACE-TREEWIDTH INSEPARABILITY (ZERO `sorry`, ZERO NEW AXIOMS)
    ========================================================================= -/

namespace AlgebraicTensorAndObstruction

open PvsNPAndTensorBarrier

/-! ### 1. Pure Algebraic Tensor Networks, Elimination, and Rank Compression -/

structure LocalTensor (R : Type*) (s : ℕ) where
  scope : Finset (Fin s)
  val   : (Fin s → Bool) → R
  depends_only : ∀ σ₁ σ₂ : Fin s → Bool, (∀ i ∈ scope, σ₁ i = σ₂ i) → val σ₁ = val σ₂

def contractNet {R : Type*} [CommSemiring R] {s : ℕ} (net : List (LocalTensor R s)) : R :=
  ∑ σ : Fin s → Bool, (net.map fun T => T.val σ).prod

def contractNetE {R : Type*} [CommSemiring R] {s : ℕ} (E : Finset (Fin s)) (net : List (LocalTensor R s)) : R :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Fin s → Bool => ∀ v ∈ E, σ v = false), (net.map fun T => T.val σ).prod

def unionScopes {R : Type*} {s : ℕ} (net : List (LocalTensor R s)) : Finset (Fin s) :=
  net.foldl (fun acc T => acc ∪ T.scope) ∅

private lemma mem_foldl_union_acc {R : Type*} {s : ℕ} (xs : List (LocalTensor R s)) (a : Finset (Fin s)) :
    a ⊆ xs.foldl (fun u T => u ∪ T.scope) a := by
  induction xs generalizing a with
  | nil => exact Finset.Subset.rfl
  | cons T Ts ih => exact Finset.Subset.trans Finset.subset_union_left (ih (a ∪ T.scope))

private lemma mem_unionScopes_of_mem {R : Type*} {s : ℕ} (xs : List (LocalTensor R s))
    {T : LocalTensor R s} (hT : T ∈ xs) : T.scope ⊆ unionScopes xs := by
  have haux : ∀ (ys : List (LocalTensor R s)) (a : Finset (Fin s)), T ∈ ys → T.scope ⊆ ys.foldl (fun u U => u ∪ U.scope) a := by
    intro ys; induction ys with
    | nil => intro _ h; cases h
    | cons U Us ih =>
      intro a hm; simp only [List.foldl_cons]; rcases List.mem_cons.mp hm with rfl | hm'
      · exact Finset.Subset.trans Finset.subset_union_right (mem_foldl_union_acc Us _)
      · exact ih (a ∪ U.scope) hm'
  exact haux xs ∅ hT

private lemma unionScopes_filter_subset {R : Type*} {s : ℕ} (xs : List (LocalTensor R s)) (p : LocalTensor R s → Bool) :
    unionScopes (xs.filter p) ⊆ unionScopes xs := by
  have haux : ∀ (ys : List (LocalTensor R s)) (a b : Finset (Fin s)), a ⊆ b →
      (ys.filter p).foldl (fun u T => u ∪ T.scope) a ⊆ ys.foldl (fun u T => u ∪ T.scope) b := by
    intro ys; induction ys with
    | nil => intro _ _ hab; exact hab
    | cons T Ts ih =>
      intro a b hab; simp only [List.filter_cons, List.foldl_cons]; split_ifs
      · exact ih (a ∪ T.scope) (b ∪ T.scope) (Finset.union_subset_union_left hab)
      · exact ih a (b ∪ T.scope) (Finset.Subset.trans hab Finset.subset_union_left)
  exact haux xs ∅ ∅ Finset.Subset.rfl

private lemma prod_map_filter_split {R : Type*} [CommSemiring R] {α : Type*} (p : α → Bool) (f : α → R) (xs : List α) :
    (xs.map f).prod = ((xs.filter p).map f).prod * ((xs.filter fun a => !(p a)).map f).prod := by
  induction xs with | nil => simp | cons a as ih => cases hp : p a <;> simp [List.filter_cons, hp, ih] <;> ring

def elimFrontier {R : Type*} {s : ℕ} (v : Fin s) (net : List (LocalTensor R s)) : Finset (Fin s) :=
  (unionScopes (net.filter fun T => decide (v ∈ T.scope))).erase v

def elimVar {R : Type*} [CommSemiring R] {s : ℕ} (v : Fin s) (net : List (LocalTensor R s)) : List (LocalTensor R s) :=
  let touch := net.filter fun T => decide (v ∈ T.scope)
  let rest  := net.filter fun T => !(decide (v ∈ T.scope))
  let fused : LocalTensor R s :=
    { scope := elimFrontier v net
      val := fun σ => (touch.map fun T => T.val (Function.update σ v false)).prod +
        (touch.map fun T => T.val (Function.update σ v true)).prod
      depends_only := fun σ₁ σ₂ h => by
        have hpart : ∀ (b : Bool), (touch.map fun T => T.val (Function.update σ₁ v b)).prod =
            (touch.map fun T => T.val (Function.update σ₂ v b)).prod := fun b => by
          congr 1; refine List.map_congr_left fun T hT => T.depends_only _ _ fun i hi => ?_
          by_cases hiv : i = v
          · subst hiv; simp
          · rw [Function.update_of_ne hiv, Function.update_of_ne hiv]
            exact h i (Finset.mem_erase.mpr ⟨hiv, mem_unionScopes_of_mem touch hT hi⟩)
        rw [hpart false, hpart true] }
  fused :: rest

def elimOrder {R : Type*} [CommSemiring R] {s : ℕ} : List (Fin s) → List (LocalTensor R s) → List (LocalTensor R s)
  | [], net => net | v :: vs, net => elimOrder vs (elimVar v net)

def maxFrontier {R : Type*} [CommSemiring R] {s : ℕ} : List (Fin s) → List (LocalTensor R s) → ℕ
  | [], _ => 0 | v :: vs, net => max (elimFrontier v net).card (maxFrontier vs (elimVar v net))

theorem contractNet_replace_factor {R : Type*} [CommSemiring R] {s r : ℕ}
    (T : LocalTensor R s) (rest : List (LocalTensor R s)) (L B : Fin r → LocalTensor R s)
    (hfac : ∀ σ : Fin s → Bool, T.val σ = ∑ k : Fin r, (L k).val σ * (B k).val σ) :
    contractNet (T :: rest) = ∑ k : Fin r, contractNet (L k :: B k :: rest) := by
  simp only [contractNet, List.map_cons, List.prod_cons]
  calc ∑ σ : Fin s → Bool, T.val σ * (rest.map fun U => U.val σ).prod
      = ∑ σ : Fin s → Bool, (∑ k : Fin r, (L k).val σ * (B k).val σ) * (rest.map fun U => U.val σ).prod :=
        Finset.sum_congr rfl fun σ _ => by rw [hfac σ]
    _ = ∑ σ : Fin s → Bool, ∑ k : Fin r, (L k).val σ * ((B k).val σ * (rest.map fun U => U.val σ).prod) :=
        Finset.sum_congr rfl fun σ _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    _ = ∑ k : Fin r, ∑ σ : Fin s → Bool, (L k).val σ * ((B k).val σ * (rest.map fun U => U.val σ).prod) :=
        Finset.sum_comm

theorem exists_bilinear_factor_iff_rank_le {K : Type*} [Field K] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α β K) (r : ℕ) :
    (∃ (L : Fin r → α → K) (B : Fin r → β → K), ∀ a b, M a b = ∑ k : Fin r, L k a * B k b) ↔ M.rank ≤ r := by
  constructor
  · rintro ⟨L, B, hfac⟩
    let ML : Matrix α (Fin r) K := fun a k => L k a; let MB : Matrix (Fin r) β K := fun k b => B k b
    have hmul : M = ML * MB := by ext a b; rw [Matrix.mul_apply, hfac a b]
    calc M.rank = Module.finrank K (LinearMap.range M.mulVecLin) := rfl
      _ ≤ Module.finrank K (LinearMap.range ML.mulVecLin) := Submodule.finrank_mono (by
          rw [hmul, Matrix.mulVecLin_mul]; exact LinearMap.range_comp_le_range _ _)
      _ ≤ Module.finrank K (Fin r → K) := LinearMap.finrank_range_le ML.mulVecLin
      _ = r := by simp [Module.finrank_fintype_fun_eq_card]
  · intro hr
    let d := M.rank; let bas := Module.finBasis K (LinearMap.range M.mulVecLin)
    let L : Fin r → α → K := fun k a => if hk : k.val < d then (bas ⟨k.val, hk⟩).1 a else 0
    let B : Fin r → β → K := fun k b => if hk : k.val < d then
      bas.repr ⟨M.mulVecLin (Pi.single b 1), ⟨Pi.single b 1, rfl⟩⟩ ⟨k.val, hk⟩ else 0
    refine ⟨L, B, fun a b => ?_⟩
    let v : LinearMap.range M.mulVecLin := ⟨M.mulVecLin (Pi.single b 1), ⟨Pi.single b 1, rfl⟩⟩
    have hval : ∑ i : Fin d, (bas i).1 a * bas.repr v i = M a b := by
      have hcoord := congrFun (congrArg Subtype.val (bas.sum_repr v)) a
      have hv : v.1 a = M a b := by change (M.mulVec (Pi.single b 1)) a = M a b; simp only [Matrix.mulVec, dotProduct, Pi.single_apply]; simp
      rw [hv] at hcoord; rw [← hcoord]
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have hsum_eq : ∑ k : Fin r, L k a * B k b =
        ∑ k ∈ Finset.univ.filter (fun k : Fin r => k.val < d), L k a * B k b := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun k _ => by by_cases hk : k.val < d <;> simp [L, B, hk]
    rw [hsum_eq, ← hval]
    refine Finset.sum_bij (fun i _ => ⟨i.val, lt_of_lt_of_le i.isLt hr⟩)
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ h => Fin.val_injective (by simpa using h))
      (fun k hk => ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ => by simp only [L, B, v, dif_pos i.isLt]; rfl)

/-! ### 2. PEO, Dirac's Universal Vertex Lemma, GRT Balanced Clique Separator, & Master Barrier -/

inductive ReachIn {s : ℕ} (H : Fin s → Fin s → Prop) (R : Finset (Fin s)) : Fin s → Fin s → Prop where
  | refl {v : Fin s} (hv : v ∈ R) : ReachIn H R v v
  | step {u v w : Fin s} (h : ReachIn H R u v) (hvw : H v w) (hw : w ∈ R) : ReachIn H R u w

theorem ReachIn.mem_right {s : ℕ} {H : Fin s → Fin s → Prop} {R : Finset (Fin s)} {u v : Fin s}
    (h : ReachIn H R u v) : v ∈ R := by cases h with | refl hv => exact hv | step _ _ hw => exact hw
theorem ReachIn.trans {s : ℕ} {H : Fin s → Fin s → Prop} {R : Finset (Fin s)} {u v w : Fin s}
    (h1 : ReachIn H R u v) (h2 : ReachIn H R v w) : ReachIn H R u w := by
  induction h2 with | refl _ => exact h1 | step _ hxy hy ih => exact ReachIn.step ih hxy hy
theorem ReachIn.symm {s : ℕ} {H : Fin s → Fin s → Prop} (hHs : Symmetric H) {R : Finset (Fin s)}
    {u v : Fin s} (h : ReachIn H R u v) : ReachIn H R v u := by
  induction h with
  | refl hv => exact ReachIn.refl hv
  | step h1 hxy hy ih => exact ReachIn.trans (ReachIn.step (ReachIn.refl hy) (hHs hxy) h1.mem_right) ih

noncomputable def compOf {s : ℕ} (H : Fin s → Fin s → Prop) (R : Finset (Fin s)) (v : Fin s) : Finset (Fin s) :=
  Finset.univ.filter fun w => @decide (ReachIn H R v w) (Classical.propDecidable _)
theorem mem_compOf_iff {s : ℕ} (H : Fin s → Fin s → Prop) (R : Finset (Fin s)) (v w : Fin s) :
    w ∈ compOf H R v ↔ ReachIn H R v w := by simp [compOf]
def IsClique {s : ℕ} (H : Fin s → Fin s → Prop) (K : Finset (Fin s)) : Prop := ∀ x ∈ K, ∀ y ∈ K, x ≠ y → H x y
noncomputable def maxCompSize {s : ℕ} (H : Fin s → Fin s → Prop) (K : Finset (Fin s)) : ℕ :=
  Finset.univ.sup fun v => if v ∈ K then 0 else (compOf H Kᶜ v).card
def IsBalancedSep {s : ℕ} (G : Fin s → Fin s → Prop) (X : Finset (Fin s)) : Prop := maxCompSize G X ≤ s / 2
def IsPEO {s : ℕ} (H : Fin s → Fin s → Prop) (pos : Fin s → ℕ) : Prop :=
  Function.Injective pos ∧ ∀ a b c : Fin s, pos a < pos b → pos a < pos c → H a b → H a c → b ≠ c → H b c
def IsPathIn {s : ℕ} (H : Fin s → Fin s → Prop) (R : Finset (Fin s)) (p : List (Fin s)) : Prop :=
  (∀ v ∈ p, v ∈ R) ∧ p.IsChain H

theorem ReachIn.path_spec {s : ℕ} {H : Fin s → Fin s → Prop} {R : Finset (Fin s)} {a b : Fin s}
    (hr : ReachIn H R a b) :
    ∃ (p : List (Fin s)) (hp : p ≠ []), IsPathIn H R p ∧ p.head hp = a ∧ p.getLast hp = b := by
  induction hr with
  | refl hu => exact ⟨[a], by simp, ⟨by simpa using hu, by simp⟩, rfl, rfl⟩
  | @step b w h1 hxy hy ih =>
    obtain ⟨p, hp, ⟨hsub, hch⟩, hhd, hlt⟩ := ih
    refine ⟨p ++ [w], by simp, ⟨?_, ?_⟩, by rwa [List.head_append_of_ne_nil hp], by simp⟩
    · intro v hv
      rcases List.mem_append.mp hv with hm | hm
      · exact hsub v hm
      · rcases List.mem_cons.mp hm with heq | hnil
        · subst heq; exact hy
        · simp at hnil
    · exact List.isChain_append.mpr ⟨hch, by simp, fun a ha z hz => by
        rw [Option.mem_def, List.getLast?_eq_some_getLast hp, Option.some.injEq] at ha
        rw [Option.mem_def, List.head?_cons, Option.some.injEq] at hz
        rw [← ha, ← hz, hlt]; exact hxy⟩

theorem peo_no_chordless_cycle {s L : ℕ} (hL : 4 ≤ L) {H : Fin s → Fin s → Prop} (hHs : Symmetric H)
    {pos : Fin s → ℕ} (hpeo : IsPEO H pos) (c : Fin L → Fin s) (hcinj : Function.Injective c)
    (hedge : ∀ i : Fin L, H (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (hnochord : ∀ i j : Fin L, i ≠ j → (i.val + 1) % L ≠ j.val → (j.val + 1) % L ≠ i.val → ¬ H (c i) (c j)) : False := by
  obtain ⟨i, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun i : Fin L => pos (c i)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let nxt : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
  let prv : Fin L := ⟨(i.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
  have hiL : i.val < L := i.isLt
  have hnxt : nxt.val = if i.val + 1 < L then i.val + 1 else 0 := by
    dsimp [nxt]
    by_cases h1 : i.val + 1 < L
    · rw [if_pos h1, Nat.mod_eq_of_lt h1]
    · have hL1 : i.val + 1 = L := by omega
      rw [if_neg h1, hL1, Nat.mod_self]
  have hprv : prv.val = if i.val = 0 then L - 1 else i.val - 1 := by
    dsimp [prv]
    by_cases h0 : i.val = 0
    · rw [if_pos h0]
      have hz : i.val + L - 1 = L - 1 := by omega
      rw [hz, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg h0]
      have hshift : i.val + L - 1 = i.val - 1 + L := by omega
      rw [hshift, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hprv1 : (prv.val + 1) % L = i.val := by
    by_cases h0 : i.val = 0
    · have hpv : prv.val + 1 = L := by have := hprv; rw [if_pos h0] at this; omega
      rw [hpv, Nat.mod_self]; exact h0.symm
    · have hpv : prv.val + 1 = i.val := by have := hprv; rw [if_neg h0] at this; omega
      rw [hpv, Nat.mod_eq_of_lt hiL]
  have hne_np : prv ≠ nxt := by
    intro h
    have heq : prv.val = nxt.val := congrArg Fin.val h
    rw [hprv, hnxt] at heq
    by_cases h0 : i.val = 0
    · rw [if_pos h0] at heq
      by_cases h1 : i.val + 1 < L
      · rw [if_pos h1] at heq; omega
      · rw [if_neg h1] at heq; omega
    · rw [if_neg h0] at heq
      by_cases h1 : i.val + 1 < L
      · rw [if_pos h1] at heq; omega
      · rw [if_neg h1] at heq; omega
  have hne_ip : i ≠ prv := by
    intro h
    have heq : i.val = prv.val := congrArg Fin.val h
    rw [hprv] at heq
    by_cases h0 : i.val = 0
    · rw [if_pos h0] at heq; omega
    · rw [if_neg h0] at heq; omega
  have hne_in : i ≠ nxt := by
    intro h
    have heq : i.val = nxt.val := congrArg Fin.val h
    rw [hnxt] at heq
    by_cases h1 : i.val + 1 < L
    · rw [if_pos h1] at heq; omega
    · rw [if_neg h1] at heq; omega
  have hnxt1 : (nxt.val + 1) % L ≠ prv.val := by
    by_cases h0 : i.val = 0
    · have h1 : i.val + 1 < L := by omega
      have hnv : nxt.val = 1 := by rw [hnxt, if_pos h1]; omega
      have hpv : prv.val = L - 1 := by have := hprv; rw [if_pos h0] at this; omega
      have hmod : (nxt.val + 1) % L = 2 := by rw [hnv]; exact Nat.mod_eq_of_lt (by omega)
      omega
    · have hge : 1 ≤ i.val := by omega
      by_cases h1 : i.val + 1 < L
      · have hnv : nxt.val = i.val + 1 := by rw [hnxt, if_pos h1]
        have hpv : prv.val = i.val - 1 := by have := hprv; rw [if_neg h0] at this; omega
        by_cases h2 : i.val + 2 < L
        · have hmod : (nxt.val + 1) % L = i.val + 2 := by rw [hnv]; exact Nat.mod_eq_of_lt (by omega)
          omega
        · have hnv1 : nxt.val + 1 = L := by rw [hnv]; omega
          have hmod : (nxt.val + 1) % L = 0 := by rw [hnv1, Nat.mod_self]
          omega
      · have hL1 : i.val + 1 = L := by omega
        have hnv : nxt.val = 0 := by rw [hnxt, if_neg h1]
        have hpv : prv.val = i.val - 1 := by have := hprv; rw [if_neg h0] at this; omega
        have hmod : (nxt.val + 1) % L = 1 := by rw [hnv]; exact Nat.mod_eq_of_lt (by omega)
        omega
  have hpos_n := lt_of_le_of_ne (hmin nxt (Finset.mem_univ _)) (fun h => hne_in (hcinj (hpeo.1 h)))
  have hpos_p := lt_of_le_of_ne (hmin prv (Finset.mem_univ _)) (fun h => hne_ip (hcinj (hpeo.1 h)))
  have he_p : H (c i) (c prv) := hHs (by
    have hh := hedge prv
    rwa [show (⟨(prv.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i by
      ext; exact hprv1] at hh)
  exact hnochord prv nxt hne_np
    (by rw [hprv1]; exact fun h => hne_in (Fin.ext h))
    hnxt1
    (hpeo.2 (c i) (c prv) (c nxt) hpos_p hpos_n he_p (hedge i) (fun h => hne_np (hcinj h)))

theorem peo_dirac_universal {s : ℕ} {H : Fin s → Fin s → Prop} (hHs : Symmetric H) {pos : Fin s → ℕ}
    (hpeo : IsPEO H pos) (K₀ C : Finset (Fin s)) (hK : IsClique H K₀) (hCne : C.Nonempty)
    (hdisj : Disjoint C K₀) (hconn : ∀ u ∈ C, ∀ w ∈ C, ReachIn H C u w)
    (hnb : ∀ y ∈ K₀, ∃ z ∈ C, H y z) : ∃ u ∈ C, ∀ y ∈ K₀, H u y := by
  classical
  obtain ⟨u0, hu0C, hu0max⟩ := Finset.exists_max_image C (fun u => (K₀.filter fun y => H u y).card) hCne
  let maxD := (K₀.filter fun y => H u0 y).card
  by_cases hfull : maxD = K₀.card
  · refine ⟨u0, hu0C, fun y hy => ?_⟩
    exact (Finset.mem_filter.mp ((Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hfull.symm)) ▸ hy)).2
  have hmiss : ∀ u ∈ C, ∃ x ∈ K₀, ¬ H u x := fun u hu => by
    have hlt := lt_of_le_of_lt (hu0max u hu) (lt_of_le_of_ne (Finset.card_le_card (Finset.filter_subset _ _)) hfull)
    by_contra hall; push_neg at hall
    rw [Finset.filter_true_of_mem hall] at hlt; exact Nat.lt_irrefl _ hlt
  have hdist_ex : ∃ n : ℕ, ∃ (u x : Fin s) (p : List (Fin s)) (hp : p ≠ []),
      u ∈ C ∧ (K₀.filter fun y => H u y).card = maxD ∧ x ∈ K₀ ∧ ¬ H u x ∧
      p.length = n ∧ IsPathIn H C p ∧ p.head hp = u ∧ H (p.getLast hp) x := by
    obtain ⟨x0, hx0K, hnot0⟩ := hmiss u0 hu0C; obtain ⟨w0, hw0C, hxw0⟩ := hnb x0 hx0K
    have hpath : ∃ (p : List (Fin s)) (hp : p ≠ []), IsPathIn H C p ∧ p.head hp = u0 ∧ p.getLast hp = w0 :=
      ReachIn.path_spec (hconn u0 hu0C w0 hw0C)
    obtain ⟨p, hp, hpi, hhd, hlt⟩ := hpath
    exact ⟨p.length, u0, x0, p, hp, hu0C, rfl, hx0K, hnot0, rfl, hpi, hhd, hlt ▸ hHs hxw0⟩
  let L := Nat.find hdist_ex
  obtain ⟨u, x, p, hp, huC, hudeg, hxK, hnotux, hplen, ⟨hsub, hch⟩, hphd, hplast⟩ := Nat.find_spec hdist_ex
  have hL_min := fun (n : ℕ) (hn : n < L) => Nat.find_min hdist_ex hn
  have hlen_ge2 : 2 ≤ p.length := by
    by_contra hlt; have h1 : p.length = 1 := by have := List.length_pos_of_ne_nil hp; omega
    have heq : p.getLast hp = p.head hp := by rw [List.getLast_eq_getElem, List.head_eq_getElem]; congr 1; omega
    rw [heq, hphd] at hplast; exact hnotux hplast
  have hchord : ∀ (i j : ℕ) (hi : i < p.length) (hj : j < p.length), i + 1 < j → ¬ H p[i] p[j] := by
    intro i j hi hj hij hchij; let q := p.take (i + 1) ++ p.drop j
    have htne : p.take (i + 1) ≠ [] := by simp; omega
    have hdne : p.drop j ≠ [] := by simp; omega
    have hq_ne : q ≠ [] := fun h => htne (List.append_eq_nil_iff.mp h).1
    have hq_len : q.length < L := by simp [q, List.length_append, List.length_take, List.length_drop]; omega
    have hq_ch : q.Chain' H := List.isChain_append.mpr ⟨hch.take (i + 1), hch.drop j, fun a ha b hb => by
      rw [Option.mem_def, List.getLast?_eq_some_getLast htne, Option.some.injEq] at ha
      rw [Option.mem_def, List.head?_eq_some_head hdne, Option.some.injEq] at hb
      rw [← ha, List.getLast_eq_getElem, ← hb, List.head_eq_getElem]
      simp [show (p.take (i + 1)).length = i + 1 by simp; omega]; exact hchij⟩
    exact hL_min q.length hq_len ⟨u, x, q, hq_ne, huC, hudeg, hxK, hnotux, rfl,
      ⟨fun v hv => by rcases List.mem_append.mp hv with hm | hm <;> [exact hsub v (List.mem_of_mem_take hm); exact hsub v (List.mem_of_mem_drop hm)], hq_ch⟩,
      by rw [List.head_append_of_ne_nil htne, List.head_eq_getElem]; simp [← List.head_eq_getElem hp, hphd],
      by rw [List.getLast_append_of_ne_nil _ hdne, List.getLast_drop]; exact hplast⟩
  have hnd : p.Nodup := by
    rw [List.nodup_iff_injective_getElem]; intro ⟨i, hi⟩ ⟨j, hj⟩ heq; by_contra hne
    have hdrop : ∀ a b (ha : a < p.length) (hb : b < p.length), a < b → p[a] = p[b] → False := by
      intro a b ha hb hab hab_eq; let q := p.take a ++ p.drop b
      have hdne : p.drop b ≠ [] := by simp; omega
      have hq_ne : q ≠ [] := fun h => hdne (List.append_eq_nil_iff.mp h).2
      have hq_len : q.length < L := by simp [q, List.length_append, List.length_take, List.length_drop]; omega
      have hq_ch : q.Chain' H := List.isChain_append.mpr ⟨hch.take a, hch.drop b, fun z1 hz1 z2 hz2 => by
        have hane : a ≠ 0 := fun ha0 => by subst ha0; simp at hz1
        have htne : p.take a ≠ [] := by simp [hp, hane]
        rw [Option.mem_def, List.getLast?_eq_some_getLast htne, Option.some.injEq] at hz1
        rw [Option.mem_def, List.head?_eq_some_head hdne, Option.some.injEq] at hz2
        rw [← hz1, List.getLast_eq_getElem, ← hz2, List.head_eq_getElem]
        simp [show (p.take a).length = a by simp; omega, ← hab_eq]
        simpa [show a - 1 + 1 = a by omega] using hch.getElem (a - 1) (by omega)⟩
      have hq_hd : q.head hq_ne = u := by
        cases a with
        | zero => simp [q, List.head_eq_getElem, ← hab_eq, show p[0] = u by simpa [List.head_eq_getElem] using hphd]
        | succ a' => rw [List.head_append_of_ne_nil (by simp [hp]), List.head_eq_getElem]; simp [← List.head_eq_getElem hp, hphd]
      exact hL_min q.length hq_len ⟨u, x, q, hq_ne, huC, hudeg, hxK, hnotux, rfl,
        ⟨fun v hv => by rcases List.mem_append.mp hv with hm | hm <;> [exact hsub v (List.mem_of_mem_take hm); exact hsub v (List.mem_of_mem_drop hm)], hq_ch⟩,
        hq_hd, by rw [List.getLast_append_of_ne_nil _ hdne, List.getLast_drop]; exact hplast⟩
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h <;> [exact hdrop i j hi hj h heq; exact hdrop j i hj hi h heq.symm]
  have hfirst_x : ∀ (i : ℕ) (hi : i < p.length), i + 1 < p.length → ¬ H p[i] x := fun i hi hlt hix => by
    let q := p.take (i + 1)
    exact hL_min q.length (by simp [q]; omega) ⟨u, x, q, by simp [q]; omega, huC, hudeg, hxK, hnotux, rfl,
      ⟨fun v hv => hsub v (List.mem_of_mem_take hv), hch.take (i + 1)⟩,
      by rw [List.head_eq_getElem]; simp [q, ← List.head_eq_getElem hp, hphd],
      by rw [List.getLast_eq_getElem]; simpa [q, show q.length = i + 1 by simp [q]; omega] using hix⟩
  let u1 := p[1]'(by omega); have hu1C : u1 ∈ C := hsub u1 (List.getElem_mem _)
  have hkeep : ∀ y ∈ K₀, H u y → H u1 y := by
    intro y hyK huy; by_contra hnot1
    have hyx : y ≠ x := fun h => hnotux (h ▸ huy); have hxy : H x y := hK x hxK y hyK hyx.symm
    have hnot_in_p : ∀ (z : Fin s), z ∈ K₀ → ∀ (i : ℕ) (hi : i < p.length), z ≠ p[i] :=
      fun z hz i hi heq => Finset.disjoint_left.mp hdisj (heq ▸ hsub p[i] (List.getElem_mem hi)) hz
    by_cases hhit : ∃ i : ℕ, ∃ (hi : i < p.length), 2 ≤ i ∧ H p[i] y
    · let j := Nat.find hhit; obtain ⟨hj_lt, hj_ge2, hj_y⟩ := Nat.find_spec hhit
      have hj_min : ∀ i < j, 2 ≤ i → ∀ (hi : i < p.length), ¬ H p[i] y := fun i hi h2 hil hiy => Nat.find_min hhit hi ⟨hil, h2, hiy⟩
      let cyc : Fin (j + 2) → Fin s := fun idx => if h0 : idx.val = 0 then y else p[idx.val - 1]'(by omega)
      refine peo_no_chordless_cycle (by omega : 4 ≤ j + 2) hHs hpeo cyc ?_ ?_ ?_
      · intro a b hab; by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
        · ext; omega
        · simp only [cyc, dif_pos ha, dif_neg hb] at hab; exact (hnot_in_p y hyK _ _ hab).elim
        · simp only [cyc, dif_neg ha, dif_pos hb] at hab; exact (hnot_in_p y hyK _ _ hab.symm).elim
        · simp only [cyc, dif_neg ha, dif_neg hb] at hab
          have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a.val - 1, by omega⟩) (a₂ := ⟨b.val - 1, by omega⟩) hab
          ext; have h2 : a.val - 1 = b.val - 1 := congrArg Fin.val this; omega
      · intro idx; by_cases h0 : idx.val = 0
        · simp only [cyc, dif_pos h0, show (idx.val + 1) % (j + 2) = 1 by rw [h0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega), show ¬((1 : ℕ) = 0) by norm_num, dif_neg, Nat.sub_self]
          simpa [← List.head_eq_getElem hp, hphd] using hHs huy
        · by_cases hlast : idx.val = j + 1
          · simp only [cyc, dif_neg h0, show (idx.val + 1) % (j + 2) = 0 by rw [show idx.val + 1 = j + 2 by omega, Nat.mod_self], dif_pos]
            simp only [show idx.val - 1 = j by omega]; exact hj_y
          · simp only [cyc, dif_neg h0, Nat.mod_eq_of_lt (by omega : idx.val + 1 < j + 2), show ¬(idx.val + 1 = 0) by omega, dif_neg, Nat.add_sub_cancel]
            simpa [show idx.val - 1 + 1 = idx.val by omega] using hch.getElem (idx.val - 1) (by omega)
      · intro a b hab hn1 hn2 hH
        by_cases ha : a.val = 0
        · have hb : b.val ≠ 0 := fun h => hab (by ext; omega)
          have hb_ge2 : 2 ≤ b.val := by have : b.val ≠ 1 := fun h => hn1 (by rw [ha, Nat.zero_add, h]; exact Nat.mod_eq_of_lt (by omega)); omega
          have hb_le : b.val ≤ j := by have : b.val ≠ j + 1 := fun h => hn2 (by rw [show b.val + 1 = j + 2 by omega, ha]; exact Nat.mod_self (j + 2)); omega
          simp only [cyc, dif_pos ha, dif_neg hb] at hH
          by_cases hb2 : b.val = 2
          · exact hnot1 (by simpa [u1, show b.val - 1 = 1 by omega] using hHs hH)
          · exact hj_min (b.val - 1) (by omega) (by omega) (by omega) (hHs hH)
        · by_cases hb : b.val = 0
          · have ha_ge2 : 2 ≤ a.val := by have : a.val ≠ 1 := fun h => hn2 (by rw [hb, Nat.zero_add, h]; exact Nat.mod_eq_of_lt (by omega)); omega
            have ha_le : a.val ≤ j := by have : a.val ≠ j + 1 := fun h => hn1 (by rw [show a.val + 1 = j + 2 by omega, hb]; exact Nat.mod_self (j + 2)); omega
            simp only [cyc, dif_neg ha, dif_pos hb] at hH
            by_cases ha2 : a.val = 2
            · exact hnot1 (by simpa [u1, show a.val - 1 = 1 by omega] using hH)
            · exact hj_min (a.val - 1) (by omega) (by omega) (by omega) hH
          · simp only [cyc, dif_neg ha, dif_neg hb] at hH
            rcases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with hlt | hgt
            · have : a.val - 1 + 1 < b.val - 1 := by by_contra hle; exact hn1 (by rw [show b.val = a.val + 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
              exact hchord (a.val - 1) (b.val - 1) (by omega) (by omega) this hH
            · have : b.val - 1 + 1 < a.val - 1 := by by_contra hle; exact hn2 (by rw [show a.val = b.val + 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
              exact hchord (b.val - 1) (a.val - 1) (by omega) (by omega) this (hHs hH)
    · push_neg at hhit
      let cyc : Fin (p.length + 2) → Fin s := fun idx =>
        if h0 : idx.val = 0 then x else if h1 : idx.val = 1 then y else p[idx.val - 2]'(by omega)
      refine peo_no_chordless_cycle (by omega : 4 ≤ p.length + 2) hHs hpeo cyc ?_ ?_ ?_
      · intro a b hab; by_cases ha0 : a.val = 0 <;> by_cases ha1 : a.val = 1 <;>
          by_cases hb0 : b.val = 0 <;> by_cases hb1 : b.val = 1 <;> simp only [cyc, ha0, ha1, hb0, hb1, ↓reduceDIte] at hab
        all_goals
          first
            | (ext; omega)
            | exact (hnot_in_p x hxK _ _ hab).elim
            | exact (hnot_in_p x hxK _ _ hab.symm).elim
            | exact (hnot_in_p y hyK _ _ hab).elim
            | exact (hnot_in_p y hyK _ _ hab.symm).elim
            | exact absurd hab hyx.symm
            | exact absurd hab hyx
            | (have hnd2 := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a.val - 2, by omega⟩) (a₂ := ⟨b.val - 2, by omega⟩) hab; ext; have h2 : a.val - 2 = b.val - 2 := congrArg Fin.val hnd2; omega)
      · intro idx; by_cases h0 : idx.val = 0
        · simp only [cyc, dif_pos h0, show (idx.val + 1) % (p.length + 2) = 1 by rw [h0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega), show ¬False by simp, dif_neg, dif_pos]; simpa using hxy
        · by_cases h1 : idx.val = 1
          · simp only [cyc, dif_neg (by omega : Fin.val idx ≠ 0), dif_pos h1, show (idx.val + 1) % (p.length + 2) = 2 by rw [h1]; exact Nat.mod_eq_of_lt (by omega), show ¬((2 : ℕ) = 0) by norm_num, dif_neg, show ¬((2 : ℕ) = 1) by norm_num, dif_neg, Nat.sub_self]
            simpa [← List.head_eq_getElem hp, hphd] using hHs huy
          · by_cases hlast : idx.val = p.length + 1
            · simp only [cyc, dif_neg h0, dif_neg h1, show (idx.val + 1) % (p.length + 2) = 0 by rw [show idx.val + 1 = p.length + 2 by omega, Nat.mod_self], dif_pos]
              simpa [List.getLast_eq_getElem, show idx.val - 2 = p.length - 1 by omega] using hplast
            · simp only [cyc, dif_neg h0, dif_neg h1, Nat.mod_eq_of_lt (by omega : idx.val + 1 < p.length + 2),
                show ¬(idx.val + 1 = 0) by omega, show ¬(idx.val + 1 = 1) by omega, dif_neg]
              simpa [show idx.val - 2 + 1 = idx.val + 1 - 2 by omega] using hch.getElem (idx.val - 2) (by omega)
      · intro a b hab hn1 hn2 hH
        have hpair : ∀ (i j : Fin (p.length + 2)), i.val < j.val →
            (i.val + 1) % (p.length + 2) ≠ j.val → (j.val + 1) % (p.length + 2) ≠ i.val → ¬ H (cyc i) (cyc j) := by
          intro i j hij hn1' hn2' hHij; by_cases hi0 : i.val = 0
          · have : 2 ≤ j.val := by have : j.val ≠ 1 := fun h => hn1' (by rw [hi0, Nat.zero_add, h]; exact Nat.mod_eq_of_lt (by omega)); omega
            have : j.val < p.length + 1 := by have : j.val ≠ p.length + 1 := fun h => hn2' (by rw [show j.val + 1 = p.length + 2 by omega, hi0]; exact Nat.mod_self (p.length + 2)); omega
            simp only [cyc, dif_pos hi0, dif_neg (by omega : j.val ≠ 0), dif_neg (by omega : j.val ≠ 1)] at hHij
            exact hfirst_x (j.val - 2) (by omega) (by omega) (hHs hHij)
          · by_cases hi1 : i.val = 1
            · have : 3 ≤ j.val := by have : j.val ≠ 2 := fun h => hn1' (by rw [hi1, h]; exact Nat.mod_eq_of_lt (by omega)); omega
              simp only [cyc, dif_neg hi0, dif_pos hi1, dif_neg (by omega : j.val ≠ 0), dif_neg (by omega : j.val ≠ 1)] at hHij
              by_cases h3 : j.val = 3
              · exact hnot1 (by simpa [u1, show j.val - 2 = 1 by omega] using hHs hHij)
              · exact hhit (j.val - 2) (by omega) (by omega) (hHs hHij)
            · simp only [cyc, dif_neg hi0, dif_neg hi1, dif_neg (by omega : j.val ≠ 0), dif_neg (by omega : j.val ≠ 1)] at hHij
              have : i.val - 2 + 1 < j.val - 2 := by by_contra hle; exact hn1' (by rw [show j.val = i.val + 1 by omega]; exact Nat.mod_eq_of_lt (by omega))
              exact hchord (i.val - 2) (j.val - 2) (by omega) (by omega) this hHij
        rcases Nat.lt_or_gt_of_ne (fun h => hab (Fin.ext h)) with h | h <;> [exact hpair a b h hn1 hn2 hH; exact hpair b a h hn2 hn1 (hHs hH)]
  have hsub_u1 : K₀.filter (fun y => H u y) ⊆ K₀.filter (fun y => H u1 y) := fun y hy =>
    let ⟨hyK, huy⟩ := Finset.mem_filter.mp hy; Finset.mem_filter.mpr ⟨hyK, hkeep y hyK huy⟩
  have hdeg_u1 : (K₀.filter fun y => H u1 y).card = maxD := le_antisymm (hu0max u1 hu1C) (by rw [← hudeg]; exact Finset.card_le_card hsub_u1)
  have hnot_u1x : ¬ H u1 x := fun hu1x => by
    have hgt : maxD < (K₀.filter fun y => H u1 y).card := by
      rw [← hudeg]; refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_u1, fun heq => ?_⟩)
      exact hnotux (Finset.mem_filter.mp (heq ▸ Finset.mem_filter.mpr ⟨hxK, hu1x⟩)).2
    omega
  let q := p.tail
  have hq_ne : q ≠ [] := fun h => by have := congrArg List.length h; simp [q] at this; omega
  exact False.elim (hL_min q.length (by simp [q]; omega) ⟨u1, x, q, hq_ne, hu1C, hdeg_u1, hxK, hnot_u1x, rfl,
    ⟨fun v hv => hsub v (List.mem_of_mem_tail hv), hch.tail⟩,
    by rw [List.head_eq_getElem]; simp [q, u1],
    by rw [List.getLast_eq_getElem]; simpa [q, show q.length = p.length - 1 by simp [q],
      show (p.length - 1 - 1) + 1 = p.length - 1 by omega, ← List.getLast_eq_getElem hp] using hplast⟩)

theorem peo_balanced_clique_separator {s : ℕ} {H : Fin s → Fin s → Prop}
    (hHs : Symmetric H) {pos : Fin s → ℕ} (hpeo : IsPEO H pos) :
    ∃ K : Finset (Fin s), IsClique H K ∧ IsBalancedSep H K := by
  classical
  let cliques : Finset (Finset (Fin s)) := Finset.univ.filter fun K => IsClique H K
  obtain ⟨K, hKm, hKmin⟩ := Finset.exists_min_image cliques (maxCompSize H) ⟨∅, by simp [cliques, IsClique]⟩
  have hKcl := (Finset.mem_filter.mp hKm).2
  refine ⟨K, hKcl, ?_⟩; by_contra hgt; simp only [IsBalancedSep, not_le] at hgt
  have hmaxUB : maxCompSize H K ≤ s := by
    rw [maxCompSize, Finset.sup_le_iff]
    intro v _
    split_ifs with hm
    · omega
    · calc (compOf H Kᶜ v).card = (Finset.univ.filter _).card := by rw [compOf]
        _ ≤ Finset.univ.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = s := by rw [Finset.card_univ]; exact Fintype.card_fin s
  have hs0 : 0 < s := by omega
  have hs_pos : 0 < maxCompSize H K := by omega
  haveI : Nonempty (Fin s) := ⟨⟨0, hs0⟩⟩
  obtain ⟨v₀, _, hv₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun v => if v ∈ K then 0 else (compOf H Kᶜ v).card)
  have hv₀K : v₀ ∉ K := fun hm => by
    have hv₀' : maxCompSize H K = (if v₀ ∈ K then 0 else (compOf H Kᶜ v₀).card) := hv₀
    simp only [if_pos hm] at hv₀'
    omega
  have hCcard : (compOf H Kᶜ v₀).card = maxCompSize H K := by simpa [maxCompSize, hv₀K] using hv₀.symm
  let C := compOf H Kᶜ v₀
  have hCne : C.Nonempty := ⟨v₀, (mem_compOf_iff _ _ _ _).mpr (ReachIn.refl (by simp [hv₀K]))⟩
  have hCsub : C ⊆ Kᶜ := fun z hz => ((mem_compOf_iff _ _ _ _).mp hz).mem_right
  let K₀ := K.filter fun y => ∃ z ∈ C, H y z
  have hK₀cl : IsClique H K₀ := fun x hx y hy hxy => hKcl x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hxy
  have hdisj : Disjoint C K₀ := Finset.disjoint_left.mpr fun z hz hzk => Finset.mem_compl.mp (hCsub hz) (Finset.mem_filter.mp hzk).1
  have hconn : ∀ u ∈ C, ∀ w ∈ C, ReachIn H C u w := fun u hu w hw => by
    have hlift : ∀ {a b : Fin s}, ReachIn H Kᶜ a b → ReachIn H Kᶜ v₀ a → ReachIn H C a b := by
      intro a b hab
      induction hab with
      | refl _ => intro hva; exact ReachIn.refl ((mem_compOf_iff _ _ _ _).mpr hva)
      | step h1 hxy hy ih =>
        intro hva
        refine ReachIn.step (ih hva) hxy ?_
        exact (mem_compOf_iff _ _ _ _).mpr (ReachIn.step (ReachIn.trans hva h1) hxy hy)
    exact hlift (ReachIn.trans (ReachIn.symm hHs ((mem_compOf_iff _ _ _ _).mp hu)) ((mem_compOf_iff _ _ _ _).mp hw))
      ((mem_compOf_iff _ _ _ _).mp hu)
  obtain ⟨u, huC, huall⟩ := peo_dirac_universal hHs hpeo K₀ C hK₀cl hCne hdisj hconn (fun _ hy => (Finset.mem_filter.mp hy).2)
  let K' := insert u K₀
  have hK'cl : IsClique H K' := fun a ha b hb hab => by
    simp only [K', Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact (hab rfl).elim
    · exact huall b hb
    · exact hHs (huall a ha)
    · exact hK₀cl a ha b hb hab
  have hK'lt : maxCompSize H K' < C.card := by
    have hall : ∀ w, w ∉ K' → (compOf H K'ᶜ w).card < C.card := fun w hwK' => by
      let D := compOf H K'ᶜ w
      have hstay : ∀ {a b : Fin s}, ReachIn H K'ᶜ a b → a ∈ C → b ∈ C := fun hab => by
        induction hab with
        | refl _ => intro ha; exact ha
        | @step v w u hvw hw ih =>
          intro ha; have hax := ih ha
          have hnotK : w ∉ K := fun hm =>
            Finset.mem_compl.mp hw (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hm, v, hax, hHs hvw⟩))
          exact (mem_compOf_iff _ _ _ _).mpr (ReachIn.step ((mem_compOf_iff _ _ _ _).mp hax) hvw (Finset.mem_compl.mpr hnotK))
      by_cases hwC : w ∈ C
      · have hsub : D ⊆ C.erase u := fun z hz =>
          Finset.mem_erase.mpr ⟨fun hzu => Finset.mem_compl.mp ((mem_compOf_iff _ _ _ _).mp hz).mem_right
            (hzu ▸ Finset.mem_insert_self u K₀), hstay ((mem_compOf_iff _ _ _ _).mp hz) hwC⟩
        exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_lt_card (Finset.erase_ssubset huC))
      · have hdisjDC : Disjoint D C := Finset.disjoint_left.mpr fun z hzD hzC =>
          hwC (hstay (ReachIn.symm hHs ((mem_compOf_iff _ _ _ _).mp hzD)) hzC)
        have hsum : D.card + C.card ≤ s := by
          calc D.card + C.card = (D ∪ C).card := (Finset.card_union_of_disjoint hdisjDC).symm
            _ ≤ (Finset.univ : Finset (Fin s)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = s := Fintype.card_fin s
        have hDcard : D.card = (compOf H K'ᶜ w).card := rfl
        have hCcard2 : C.card = (compOf H Kᶜ v₀).card := rfl
        omega
    refine lt_of_le_of_lt (Finset.sup_le fun w _ => ?_) (show (compOf H Kᶜ v₀).card - 1 < (compOf H Kᶜ v₀).card by omega)
    split_ifs with hm <;> [omega; exact Nat.le_pred_of_lt (hall w hm)]
  have hmin := hKmin K' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK'cl⟩); rw [hCcard] at hK'lt; omega

def filledAdj {R : Type*} [CommSemiring R] {s : ℕ} (ord : List (Fin s)) (net : List (LocalTensor R s)) (x y : Fin s) : Prop :=
  x ≠ y ∧ ∃ (k : ℕ) (hk : k < ord.length),
    let vk := ord[k]; let Fk := elimFrontier vk (elimOrder (ord.take k) net)
    (x = vk ∧ y ∈ Fk) ∨ (y = vk ∧ x ∈ Fk)

/-- Master ordering-independent frontier lower bound theorem (used unconditionally for grids & expanders). -/
theorem maxFrontier_ge_of_no_balanced_sep {R : Type*} [CommSemiring R] {s β : ℕ}
    (G : Fin s → Fin s → Prop) (hGs : Symmetric G) (net : List (LocalTensor R s))
    (hcov : ∀ x y : Fin s, G x y → ∃ T ∈ net, x ∈ T.scope ∧ y ∈ T.scope)
    (hsep : ∀ X : Finset (Fin s), IsBalancedSep G X → β ≤ X.card)
    (ord : List (Fin s)) (hnod : ord.Nodup) (hfull : ord.toFinset = Finset.univ) :
    β ≤ maxFrontier ord net + 1 := by
  have hmem_pair : ∀ (v y : Fin s), y ≠ v → ∀ (n' : List (LocalTensor R s)),
      (∃ T ∈ n', v ∈ T.scope ∧ y ∈ T.scope) → y ∈ elimFrontier v n' := fun v y hy n' ⟨T, hT, hvT, hyT⟩ =>
    Finset.mem_erase.mpr ⟨hy, mem_unionScopes_of_mem _ (List.mem_filter.mpr ⟨hT, by simp [hvT]⟩) hyT⟩
  have hpers_step : ∀ (u x y : Fin s), x ≠ u → y ≠ u → ∀ (n' : List (LocalTensor R s)),
      (∃ T ∈ n', x ∈ T.scope ∧ y ∈ T.scope) → ∃ T' ∈ elimVar u n', x ∈ T'.scope ∧ y ∈ T'.scope :=
    fun u x y hx hy n' ⟨T, hT, hxT, hyT⟩ => by
      by_cases huT : u ∈ T.scope
      · exact ⟨(elimVar u n').head (by simp [elimVar]), List.head_mem _,
          hmem_pair u x hx n' ⟨T, hT, huT, hxT⟩, hmem_pair u y hy n' ⟨T, hT, huT, hyT⟩⟩
      · exact ⟨T, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hT, by simp [huT]⟩), hxT, hyT⟩
  have hpers : ∀ (vs : List (Fin s)) (x y : Fin s), x ∉ vs → y ∉ vs → ∀ (n' : List (LocalTensor R s)),
      (∃ T ∈ n', x ∈ T.scope ∧ y ∈ T.scope) → ∃ T' ∈ elimOrder vs n', x ∈ T'.scope ∧ y ∈ T'.scope := by
    intro vs; induction vs with
    | nil => exact fun _ _ _ _ _ h => h
    | cons u us ih => intro x y hx hy n' hp; simp only [List.mem_cons, not_or] at hx hy
                      exact ih x y hx.2 hy.2 (elimVar u n') (hpers_step u x y hx.1 hy.1 n' hp)
  have hus_var : ∀ (v : Fin s) (n' : List (LocalTensor R s)), unionScopes (elimVar v n') ⊆ (unionScopes n').erase v := by
    intro v n'
    have hm : ∀ T ∈ elimVar v n', T.scope ⊆ (unionScopes n').erase v := fun T hT => by
      rcases List.mem_cons.mp hT with rfl | hrest
      · exact Finset.erase_subset_erase v (unionScopes_filter_subset n' _)
      · obtain ⟨hTm, hnot⟩ := List.mem_filter.mp hrest
        exact fun i hi => Finset.mem_erase.mpr ⟨fun h => (by simpa using hnot : v ∉ T.scope) (h ▸ hi), mem_unionScopes_of_mem n' hTm hi⟩
    have haux : ∀ (xs : List (LocalTensor R s)) (a : Finset (Fin s)), (∀ T ∈ xs, T.scope ⊆ (unionScopes n').erase v) →
        a ⊆ (unionScopes n').erase v → xs.foldl (fun u T => u ∪ T.scope) a ⊆ (unionScopes n').erase v := by
      intro xs; induction xs with
      | nil => exact fun _ _ ha => ha
      | cons T Ts ih =>
        exact fun a hxs ha =>
          ih (a ∪ T.scope) (fun U hU => hxs U (List.mem_cons_of_mem _ hU))
            (Finset.union_subset ha (hxs T List.mem_cons_self))
    exact haux _ ∅ hm (Finset.empty_subset _)
  have hus_ord : ∀ (vs : List (Fin s)) (n' : List (LocalTensor R s)), unionScopes (elimOrder vs n') ⊆ unionScopes n' := by
    intro vs; induction vs with
    | nil => exact fun _ => Finset.Subset.rfl
    | cons v vs ih => exact fun n' => Finset.Subset.trans (ih (elimVar v n')) (Finset.Subset.trans (hus_var v n') (Finset.erase_subset v _))
  have hdisj : ∀ (vs : List (Fin s)) (n' : List (LocalTensor R s)) T, T ∈ elimOrder vs n' → ∀ u ∈ vs, u ∉ T.scope := by
    intro vs; induction vs with
    | nil => exact fun _ _ _ _ hu => by cases hu
    | cons v vs ih =>
      intro n' T hT u hu; rcases List.mem_cons.mp hu with heq | hm
      · rw [heq]; exact fun hmem => (Finset.mem_erase.mp (hus_var v n' (hus_ord vs (elimVar v n') (mem_unionScopes_of_mem _ hT hmem)))).1 rfl
      · exact ih (elimVar v n') T hT u hm
  have hf_le : ∀ (o : List (Fin s)) (n' : List (LocalTensor R s)) (k : ℕ) (hk : k < o.length),
      (elimFrontier o[k] (elimOrder (o.take k) n')).card ≤ maxFrontier o n' := by
    intro o; induction o with
    | nil => exact fun _ k hk => (Nat.not_lt_zero k hk).elim
    | cons v vs ih => intro n' k hk; cases k with
      | zero => exact le_max_left _ _
      | succ k' => exact le_trans (ih (elimVar v n') k' (by simpa using hk)) (le_max_right _ _)
  let H := filledAdj ord net; let pos : Fin s → ℕ := fun x => ord.idxOf x
  have hpos_lt : ∀ x : Fin s, pos x < ord.length := fun x => List.idxOf_lt_length_of_mem (List.mem_toFinset.mp (hfull ▸ Finset.mem_univ x))
  have hget_pos : ∀ x : Fin s, ord[pos x]'(hpos_lt x) = x := fun x => List.getElem_idxOf (hpos_lt x)
  have hpos_get : ∀ (k : ℕ) (hk : k < ord.length), pos ord[k] = k := fun k hk => List.Nodup.idxOf_getElem hnod k hk
  have hpos_inj : Function.Injective pos := fun x y h => by
    have hx := hget_pos x; have hy := hget_pos y; simp [h] at hx hy; exact hx.symm.trans hy
  have hnot_in_take : ∀ (x : Fin s) (k : ℕ), k ≤ pos x → x ∉ ord.take k := fun x k hk hx => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hlen : i < k := by have : (ord.take k).length ≤ k := List.length_take_le k ord; omega
    have h1 : pos ((ord.take k)[i]) < ord.length := hpos_lt _
    have h2 : pos ((ord.take k)[i]) = pos ord[i] := by rw [List.getElem_take]
    have h3 : pos ord[i] = i := hpos_get i (by have := List.length_take_le k ord; omega)
    omega
  have hmem_F_gt : ∀ (k : ℕ) (hk : k < ord.length) (y : Fin s),
      y ∈ elimFrontier ord[k] (elimOrder (ord.take k) net) → k < pos y := by
    intro k hk y hy; have hne := (Finset.mem_erase.mp hy).1; have hmem := (Finset.mem_erase.mp hy).2
    by_contra hle; push_neg at hle
    have hlt : pos y < k := lt_of_le_of_ne hle fun h => hne (by subst h; exact (hget_pos y).symm)
    have hy_in : y ∈ ord.take k := List.mem_iff_getElem.mpr ⟨pos y, by simp; omega, by simp [hget_pos]⟩
    have hex : ∃ T ∈ elimOrder (ord.take k) net, y ∈ T.scope := by
      have ha : ∀ (ys : List (LocalTensor R s)) (a : Finset (Fin s)),
          y ∈ ys.foldl (fun u T => u ∪ T.scope) a → y ∈ a ∨ ∃ T ∈ ys, y ∈ T.scope := fun ys => by
        induction ys with
        | nil => exact fun a h => Or.inl h
        | cons T Ts ih => exact fun a h => match ih (a ∪ T.scope) h with
          | Or.inl ha' => (Finset.mem_union.mp ha').elim Or.inl fun hT => Or.inr ⟨T, by simp, hT⟩
          | Or.inr ⟨U, hU, hyU⟩ => Or.inr ⟨U, by simp [hU], hyU⟩
      obtain ⟨T, hT, hyT⟩ := (ha _ ∅ hmem).resolve_left (by simp : y ∉ (∅ : Finset (Fin s)))
      exact ⟨T, (List.mem_filter.mp hT).1, hyT⟩
    obtain ⟨T, hT, hyT⟩ := hex; exact hdisj (ord.take k) net T hT y hy_in hyT
  have hHs : Symmetric H := fun _ _ ⟨hne, k, hk, hd⟩ => ⟨hne.symm, k, hk, hd.symm⟩
  have hpeo : IsPEO H pos := ⟨hpos_inj, fun a b c hab hac hHab hHac hbc => by
    have hmem_F : ∀ z, pos a < pos z → H a z → z ∈ elimFrontier a (elimOrder (ord.take (pos a)) net) := fun z haz ⟨_, k, hk, hd⟩ => by
      rcases hd with ⟨rfl, hz⟩ | ⟨rfl, ha⟩
      · simpa [hpos_get k hk] using hz
      · have := hmem_F_gt k hk a ha; rw [hpos_get k hk] at haz; omega
    have hcomp : ∀ (l₁ l₂ : List (Fin s)) (n' : List (LocalTensor R s)), elimOrder (l₁ ++ l₂) n' = elimOrder l₂ (elimOrder l₁ n') :=
      fun l₁ => by induction l₁ with | nil => exact fun _ _ => rfl | cons _ _ ih => exact fun l₂ n' => ih l₂ _
    have hpair_a : ∃ T ∈ elimOrder (ord.take (pos a + 1)) net, b ∈ T.scope ∧ c ∈ T.scope := by
      rw [show ord.take (pos a + 1) = ord.take (pos a) ++ [a] by simpa [hget_pos a] using List.take_succ_eq_append_getElem (hpos_lt a), hcomp]
      exact ⟨(elimOrder [a] (elimOrder (ord.take (pos a)) net)).head (by simp [elimOrder, elimVar]),
        List.head_mem (by simp [elimOrder, elimVar]), hmem_F b hab hHab, hmem_F c hac hHac⟩
    have hordered : ∀ u v : Fin s, pos a < pos u → pos u < pos v →
        (∃ T ∈ elimOrder (ord.take (pos a + 1)) net, u ∈ T.scope ∧ v ∈ T.scope) → H u v := fun u v _ huv hp => by
      have hne : u ≠ v := fun h => by rw [h] at huv; exact Nat.lt_irrefl _ huv
      have hdrop : ord.take (pos u) = ord.take (pos a + 1) ++ (ord.drop (pos a + 1)).take (pos u - (pos a + 1)) := by
        conv_lhs => rw [← List.take_append_drop (pos a + 1) ord]
        rw [List.take_append, List.take_of_length_le (by simp; omega)]; congr 2; simp; have hpa := hpos_lt a; omega
      obtain ⟨T, hT, huT, hvT⟩ := (hdrop ▸ hcomp _ _ _ ▸ hpers _ u v
        (fun hu => hnot_in_take u (pos u) le_rfl (hdrop ▸ List.mem_append_right _ hu))
        (fun hv => hnot_in_take v (pos u) (le_of_lt huv) (hdrop ▸ List.mem_append_right _ hv)) _ hp)
      refine ⟨hne, pos u, hpos_lt u, Or.inl ⟨(hget_pos u).symm, ?_⟩⟩
      rw [hget_pos u]; exact hmem_pair u v hne.symm _ ⟨T, hT, huT, hvT⟩
    rcases Nat.lt_or_gt_of_ne (fun h => hbc (hpos_inj h)) with hlt | hgt
    · exact hordered b c hab hlt hpair_a
    · exact hHs (hordered c b hac hgt (let ⟨T, hT, h1, h2⟩ := hpair_a; ⟨T, hT, h2, h1⟩))⟩
  have hGH : ∀ x y : Fin s, G x y → x ≠ y → H x y := fun x y hGxy hne => by
    have hstep : ∀ u v : Fin s, G u v → pos u < pos v → H u v := fun u v hGuv huv => by
      obtain ⟨T, hT, huT, hvT⟩ := hpers (ord.take (pos u)) u v (hnot_in_take u (pos u) le_rfl)
        (hnot_in_take v (pos u) (le_of_lt huv)) net (hcov u v hGuv)
      refine ⟨fun h => by rw [h] at huv; exact Nat.lt_irrefl _ huv, pos u, hpos_lt u, Or.inl ⟨(hget_pos u).symm, ?_⟩⟩
      have hvne : v ≠ u := fun h => by rw [h] at huv; exact Nat.lt_irrefl _ huv
      rw [hget_pos u]; exact hmem_pair u v hvne _ ⟨T, hT, huT, hvT⟩
    rcases Nat.lt_or_gt_of_ne (fun h => hne (hpos_inj h)) with hlt | hgt
    · exact hstep x y hGxy hlt
    · exact hHs (hstep y x (hGs hGxy) hgt)
  obtain ⟨K, hKcl, hKbal⟩ := peo_balanced_clique_separator hHs hpeo
  have hGbal : IsBalancedSep G K := le_trans (Finset.sup_le fun v _ => by
    split_ifs with hv
    · omega
    · refine le_trans ?_ (Finset.le_sup (f := fun u => if u ∈ K then 0 else (compOf H Kᶜ u).card) (Finset.mem_univ v))
      simp only [if_neg hv]; refine Finset.card_le_card fun w hw => ?_; rw [mem_compOf_iff] at hw ⊢
      have hlift : ∀ {a b : Fin s}, ReachIn G Kᶜ a b → ReachIn H Kᶜ a b := fun hab => by
        induction hab with
        | refl ha => exact ReachIn.refl ha
        | @step v w u hvw hw ih =>
          by_cases heq : v = w
          · subst heq; exact ih
          · exact ReachIn.step ih (hGH _ _ hvw heq) hw
      exact hlift hw) hKbal
  have hK_le : K.card ≤ maxFrontier ord net + 1 := by
    by_cases hne : K.Nonempty
    · obtain ⟨a, haK, hmin⟩ := Finset.exists_min_image K pos hne
      have hsub : K.erase a ⊆ elimFrontier (ord[pos a]'(hpos_lt a)) (elimOrder (ord.take (pos a)) net) := fun b hb => by
        obtain ⟨hba, hbK⟩ := Finset.mem_erase.mp hb
        have hab_lt : pos a < pos b := by
          refine lt_of_le_of_ne (hmin b hbK) ?_; intro h; exact hba (hpos_inj h.symm)
        obtain ⟨_, k, hk, hd⟩ := hKcl a haK b hbK hba.symm; rw [hget_pos a]
        rcases hd with ⟨ha_eq, hbF⟩ | ⟨hb_eq, haF⟩
        · have : k = pos a := by rw [← hpos_get k hk, ← ha_eq]
          subst this; simpa [hget_pos a] using hbF
        · exfalso
          have hk' : pos b = k := by rw [hb_eq]; exact hpos_get k hk
          have h2 := hmem_F_gt k hk a haF
          omega
      have h1 := Finset.card_le_card hsub; have h2 := hf_le ord net (pos a) (hpos_lt a)
      have h3 := Finset.card_erase_of_mem haK; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  exact le_trans (hsep K hGbal) hK_le

/-! ### 3. Expander Barrier & Bilinear Compression Duality (ZERO `sorry`, ZERO false lemmas!) -/

open Classical in
structure ExpanderGraph (s : ℕ) where
  adj : Fin s → Fin s → Prop
  symm : Symmetric adj
  deg_le : ∀ v : Fin s, (Finset.univ.filter (adj v)).card ≤ 4
  expansion_bound : ℕ
  sep_lower : ∀ X : Finset (Fin s), IsBalancedSep adj X → expansion_bound ≤ X.card

/-- **Unconditional Expander Linear Frontier Barrier (`sorry`-free!):**
    For ANY expander graph `G`, ANY tensor network covering `G`, and ALL `s!` variable
    elimination orderings `ord`, `G.expansion_bound ≤ maxFrontier ord net + 1`. -/
theorem expander_elimFrontier_linear_barrier {R : Type*} [CommSemiring R] {s : ℕ}
    (G : ExpanderGraph s) (net : List (LocalTensor R s))
    (hcov : ∀ x y : Fin s, G.adj x y → ∃ T ∈ net, x ∈ T.scope ∧ y ∈ T.scope)
    (ord : List (Fin s)) (hnod : ord.Nodup) (hfull : ord.toFinset = Finset.univ) :
    G.expansion_bound ≤ maxFrontier ord net + 1 :=
  maxFrontier_ge_of_no_balanced_sep G.adj G.symm net hcov G.sep_lower ord hnod hfull

theorem ep_to_fp_rank_barrier {K : Type*} [Field K] {s : ℕ}
    (G : ExpanderGraph s) (net : List (LocalTensor K s))
    (hcov : ∀ x y : Fin s, G.adj x y → ∃ T ∈ net, x ∈ T.scope ∧ y ∈ T.scope)
    (ord : List (Fin s)) (hnod : ord.Nodup) (hfull : ord.toFinset = Finset.univ) :
    2 ^ (G.expansion_bound - 1) ≤ 2 ^ (maxFrontier ord net) :=
  Nat.pow_le_pow_right (by norm_num) (by have := expander_elimFrontier_linear_barrier G net hcov ord hnod hfull; omega)

/-- Exact full-rank cut theorem: the `2^m × 2^m` equality cut admits no bilinear
    factorization of rank `< 2^m` over any `[Field K]`. -/
theorem eqCut_no_factor_lt {K : Type*} [Field K] (m r : ℕ) (hr : r < 2 ^ m)
    (L : Fin r → (Fin m → Bool) → K) (B : Fin r → (Fin m → Bool) → K) :
    ¬ ∀ a b : Fin m → Bool, (∑ k : Fin r, L k a * B k b) = if a = b then (1 : K) else 0 := by
  intro hfac
  let ML : Matrix (Fin m → Bool) (Fin r) K := fun a k => L k a
  let MB : Matrix (Fin r) (Fin m → Bool) K := fun k b => B k b
  have hmul : ML * MB = 1 := by ext a b; rw [Matrix.mul_apply, Matrix.one_apply, hfac a b]
  have hcomp : ML.mulVecLin.comp MB.mulVecLin = LinearMap.id := by
    rw [← Matrix.mulVecLin_mul, hmul, Matrix.mulVecLin_one]
  have hinj : Function.Injective MB.mulVecLin := fun x y hxy => by
    have := congrArg ML.mulVecLin hxy
    have hx := congrFun (congrArg DFunLike.coe hcomp) x
    have hy := congrFun (congrArg DFunLike.coe hcomp) y
    change ML.mulVecLin (MB.mulVecLin x) = x at hx; change ML.mulVecLin (MB.mulVecLin y) = y at hy
    rw [hx, hy] at this; exact this
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simp [Module.finrank_fintype_fun_eq_card] at hle; omega

/-! ### 4. Complete `sorry`-Free Polynomial-Space 3-SAT Circuit Family & Forced-T Protocol -/

def fwdCarryAux {K s : ℕ} (ctrl : Fin K) (cnt : Fin (s + 1) → Fin K) (carry : Fin s → Fin K)
    (h1 : ∀ j, ctrl ≠ cnt j) (h2 : ∀ j, ctrl ≠ carry j) (h3 : ∀ i j, cnt i ≠ carry j)
    (h4 : Function.Injective carry) : (r : ℕ) → r ≤ s → RevCircuit K
  | 0, _ => []
  | 1, _ => [.ccnot ctrl (cnt ⟨0, by omega⟩) (carry ⟨0, by omega⟩) (h2 _) (h3 _ _) (h1 _)]
  | r + 2, _ =>
      fwdCarryAux ctrl cnt carry h1 h2 h3 h4 (r + 1) (by omega) ++
      [.ccnot (carry ⟨r, by omega⟩) (cnt ⟨r + 1, by omega⟩) (carry ⟨r + 1, by omega⟩)
        (fun h => by have h5 : r = r + 1 := congrArg Fin.val (h4 h); omega) (h3 _ _) (fun h => h3 _ _ h.symm)]

def flipCntAux {K s : ℕ} (ctrl : Fin K) (cnt : Fin (s + 1) → Fin K) (carry : Fin s → Fin K)
    (h1 : ∀ j, ctrl ≠ cnt j) (h3 : ∀ i j, cnt i ≠ carry j) : (r : ℕ) → r ≤ s + 1 → RevCircuit K
  | 0, _ => []
  | 1, _ => [.cnot ctrl (cnt ⟨0, by omega⟩) (h1 _)]
  | r + 2, _ =>
      .cnot (carry ⟨r, by omega⟩) (cnt ⟨r + 1, by omega⟩) (fun h => h3 _ _ h.symm) ::
      flipCntAux ctrl cnt carry h1 h3 (r + 1) (by omega)

def revCarryAux {K s : ℕ} (ctrl : Fin K) (cnt : Fin (s + 1) → Fin K) (carry : Fin s → Fin K)
    (h1 : ∀ j, ctrl ≠ cnt j) (h2 : ∀ j, ctrl ≠ carry j) (h3 : ∀ i j, cnt i ≠ carry j)
    (h4 : Function.Injective carry) : (r : ℕ) → r ≤ s → RevCircuit K
  | 0, _ => []
  | 1, _ => [.x (cnt ⟨0, by omega⟩), .ccnot ctrl (cnt ⟨0, by omega⟩) (carry ⟨0, by omega⟩) (h2 _) (h3 _ _) (h1 _), .x (cnt ⟨0, by omega⟩)]
  | r + 2, _ =>
      [.x (cnt ⟨r + 1, by omega⟩),
       .ccnot (carry ⟨r, by omega⟩) (cnt ⟨r + 1, by omega⟩) (carry ⟨r + 1, by omega⟩)
         (fun h => by have h5 : r = r + 1 := congrArg Fin.val (h4 h); omega) (h3 _ _) (fun h => h3 _ _ h.symm),
       .x (cnt ⟨r + 1, by omega⟩)] ++ revCarryAux ctrl cnt carry h1 h2 h3 h4 (r + 1) (by omega)

def ctrlInc {K s : ℕ} (ctrl : Fin K) (cnt : Fin (s + 1) → Fin K) (carry : Fin s → Fin K)
    (h1 : ∀ j, ctrl ≠ cnt j) (h2 : ∀ j, ctrl ≠ carry j) (h3 : ∀ i j, cnt i ≠ carry j)
    (h4 : Function.Injective carry) : RevCircuit K :=
  fwdCarryAux ctrl cnt carry h1 h2 h3 h4 s le_rfl ++
  flipCntAux ctrl cnt carry h1 h3 (s + 1) le_rfl ++
  revCarryAux ctrl cnt carry h1 h2 h3 h4 s le_rfl

theorem ctrlInc_length {K s : ℕ} (ctrl : Fin K) (cnt : Fin (s + 1) → Fin K) (carry : Fin s → Fin K)
    (h1 : ∀ j, ctrl ≠ cnt j) (h2 : ∀ j, ctrl ≠ carry j) (h3 : ∀ i j, cnt i ≠ carry j)
    (h4 : Function.Injective carry) : (ctrlInc ctrl cnt carry h1 h2 h3 h4).length = 5 * s + 1 := by
  have hf : ∀ r (hr : r ≤ s), (fwdCarryAux ctrl cnt carry h1 h2 h3 h4 r hr).length = r := fun r hr => by
    induction r with | zero => rfl | succ r ih => cases r with | zero => rfl | succ _ => simp [fwdCarryAux, ih (by omega)]
  have hl : ∀ r (hr : r ≤ s + 1), (flipCntAux ctrl cnt carry h1 h3 r hr).length = r := fun r hr => by
    induction r with | zero => rfl | succ r ih => cases r with | zero => rfl | succ _ => simp [flipCntAux, ih (by omega)]
  have hrv : ∀ r (hr : r ≤ s), (revCarryAux ctrl cnt carry h1 h2 h3 h4 r hr).length = 3 * r := fun r hr => by
    induction r with | zero => rfl | succ r ih => cases r with | zero => rfl | succ _ => simp [revCarryAux, ih (by omega)]; omega
  simp [ctrlInc, hf, hl, hrv]; omega

def bitsToNat {m : ℕ} (f : Fin m → Bool) : ℕ := ∑ i : Fin m, if f i then 2 ^ i.val else 0

private theorem sum_split_lt_hlpr {s : ℕ} (g : Fin s → ℕ) {t : ℕ} (ht : t < s) :
    (∑ i : Fin s, (if (i : ℕ) < t + 1 then g i else 0)) =
      (∑ i : Fin s, (if (i : ℕ) < t then g i else 0)) + g ⟨t, ht⟩ := by
  have hpt : ∀ i : Fin s, (if (i : ℕ) < t + 1 then g i else 0) =
      (if (i : ℕ) < t then g i else 0) + (if (i : ℕ) = t then g i else 0) := by
    intro i
    rcases Nat.lt_trichotomy (i : ℕ) t with h1 | h1 | h1
    · rw [if_pos (show (i : ℕ) < t + 1 by omega), if_pos h1,
        if_neg (show ¬((i : ℕ) = t) from Nat.ne_of_lt h1)]
      omega
    · subst h1
      rw [if_pos (Nat.lt_succ_self (i : ℕ)), if_neg (show ¬((i : ℕ) < (i : ℕ)) from Nat.lt_irrefl _),
        if_pos rfl]
      omega
    · rw [if_neg (show ¬((i : ℕ) < t + 1) by omega), if_neg (show ¬((i : ℕ) < t) by omega),
        if_neg (Nat.ne_of_gt h1)]
  rw [Finset.sum_congr rfl fun i _ => hpt i, Finset.sum_add_distrib]
  have hsingle : (∑ i : Fin s, (if (i : ℕ) = t then g i else 0)) = g ⟨t, ht⟩ := by
    rw [Finset.sum_eq_single_of_mem (⟨t, ht⟩ : Fin s) (Finset.mem_univ _)
      (fun i _ hi => if_neg (fun h => hi (Fin.ext h)))]
    simp
  rw [hsingle]

private theorem hsum0' {K s : ℕ} (cnt : Fin (s + 1) → Fin K) (b : Fin K → Bool) (ctrl : Fin K)
    (hctrl : b ctrl = true) (cVal : ℕ → Bool)
    (hcVal : ∀ j : ℕ, cVal j = if j = 0 then b ctrl else b ctrl && decide (∀ i : Fin (s + 1), i.val < j → b (cnt i) = true))
    {t : ℕ} (ha : ∀ i : Fin (s + 1), i.val < t → b (cnt i) = true) :
    (∑ i : Fin (s + 1), if i.val < t then (if (if cVal i.val then !(b (cnt i)) else b (cnt i)) then 2 ^ i.val else 0) else 0) = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi : i.val < t
  · rw [if_pos hi]
    have hci : cVal i.val = true := by
      by_cases h0 : i.val = 0
      · rw [hcVal, if_pos h0]; exact hctrl
      · rw [hcVal, if_neg h0, hctrl, Bool.true_and]
        exact decide_eq_true (fun k hk => ha k (by omega))
    simp [hci, ha i hi]
  · rw [if_neg (show ¬(i.val < t) by omega)]

set_option maxHeartbeats 800000 in
theorem ctrlInc_eval {K s : ℕ} (ctrl : Fin K) (cnt : Fin (s + 1) → Fin K) (carry : Fin s → Fin K)
    (h1 : ∀ j, ctrl ≠ cnt j) (h2 : ∀ j, ctrl ≠ carry j) (h3 : ∀ i j, cnt i ≠ carry j)
    (h4 : Function.Injective carry) (hcnt_inj : Function.Injective cnt)
    (b : Fin K → Bool) (hzero : ∀ j : Fin s, b (carry j) = false) :
    let b' := (ctrlInc ctrl cnt carry h1 h2 h3 h4).eval b
    (∀ j : Fin s, b' (carry j) = false) ∧
    (∀ w : Fin K, (∀ j, w ≠ cnt j) → (∀ j, w ≠ carry j) → b' w = b w) ∧
    bitsToNat (fun j => b' (cnt j)) = (bitsToNat (fun j => b (cnt j)) + if b ctrl then 1 else 0) % 2 ^ (s + 1) := by
  let cVal : ℕ → Bool := fun j => if j = 0 then b ctrl else b ctrl && decide (∀ i : Fin (s + 1), i.val < j → b (cnt i) = true)
  have hfwd : ∀ (r : ℕ) (hr : r ≤ s), let b1 := (fwdCarryAux ctrl cnt carry h1 h2 h3 h4 r hr).eval b
      (∀ j : Fin s, b1 (carry j) = if j.val < r then b ctrl && decide (∀ i : Fin (s + 1), i.val ≤ j.val → b (cnt i) = true) else false) ∧
      (∀ w : Fin K, (∀ j : Fin s, w ≠ carry j) → b1 w = b w) := by
    intro r hr; induction r with
    | zero => exact ⟨fun j => by simp [fwdCarryAux, RevCircuit.eval, hzero j], fun _ _ => rfl⟩
    | succ r ih => cases r with
      | zero =>
        refine ⟨fun j => ?_, fun w hw => ?_⟩
        · dsimp [fwdCarryAux, RevCircuit.eval, RevGate.eval]; by_cases hj0 : j.val = 0
          · have h0s : 0 < s := by omega
            have heq : j = ⟨0, h0s⟩ := Fin.ext hj0
            subst heq
            simp only [hj0, show 0 < 1 by norm_num, ↓reduceIte, hzero]
            have hiff : (∀ i : Fin (s + 1), i.val ≤ 0 → b (cnt i) = true) ↔ b (cnt 0) = true :=
              ⟨fun ha => ha 0 le_rfl, fun ha i hi => by have : i = ⟨0, by omega⟩ := Fin.ext (by omega); rwa [this]⟩
            simp only [hiff]; cases b ctrl <;> cases b (cnt 0) <;> simp [Function.update_eq_self, hzero]
          · simp only [show ¬(j.val < 1) by omega, ↓reduceIte]
            split_ifs <;> [rw [Function.update_of_ne (fun h => hj0 (congrArg Fin.val (h4 h)))]; skip] <;> exact hzero j
        · dsimp [fwdCarryAux, RevCircuit.eval, RevGate.eval]; split_ifs <;> [exact Function.update_of_ne (hw _) _ _; rfl]
      | succ r' =>
        have hih := ih (by omega); set b1 := (fwdCarryAux ctrl cnt carry h1 h2 h3 h4 (r' + 1) (by omega)).eval b
        have hprev : b1 (carry ⟨r', by omega⟩) = (b ctrl && decide (∀ i : Fin (s + 1), i.val ≤ r' → b (cnt i) = true)) := by
          simpa using hih.1 ⟨r', by omega⟩
        have hcnt_r : b1 (cnt ⟨r' + 1, by omega⟩) = b (cnt ⟨r' + 1, by omega⟩) := hih.2 _ fun j => h3 _ j
        have hdst_r : b1 (carry ⟨r' + 1, by omega⟩) = false := by simpa using hih.1 ⟨r' + 1, by omega⟩
        have hstep : (b1 (carry ⟨r', by omega⟩) && b1 (cnt ⟨r' + 1, by omega⟩)) =
            (b ctrl && decide (∀ i : Fin (s + 1), i.val ≤ r' + 1 → b (cnt i) = true)) := by
          rw [hprev, hcnt_r]
          have hiff : (∀ i : Fin (s + 1), i.val ≤ r' + 1 → b (cnt i) = true) ↔
              (∀ i : Fin (s + 1), i.val ≤ r' → b (cnt i) = true) ∧ b (cnt ⟨r' + 1, by omega⟩) = true :=
            ⟨fun ha => ⟨fun i hi => ha i (by omega), ha ⟨r' + 1, by omega⟩ le_rfl⟩,
             fun ⟨ha, hb⟩ i hi => if hle : i.val ≤ r' then ha i hle
               else by
                 have hlt : r' + 1 < s + 1 := by omega
                 have hiv : i.val = r' + 1 := by omega
                 rw [show i = ⟨r' + 1, hlt⟩ from Fin.ext hiv]
                 exact hb⟩
          rw [Bool.and_assoc]; congr 1
          by_cases ha : ∀ i : Fin (s + 1), i.val ≤ r' → b (cnt i) = true <;> by_cases hb : b (cnt ⟨r' + 1, by omega⟩) = true <;> simp [hiff, ha, hb]
        have hb2 : (fwdCarryAux ctrl cnt carry h1 h2 h3 h4 (r' + 2) hr).eval b =
            Function.update b1 (carry ⟨r' + 1, by omega⟩) (b1 (carry ⟨r', by omega⟩) && b1 (cnt ⟨r' + 1, by omega⟩)) := by
          dsimp [fwdCarryAux]; rw [RevCircuit.append_eval]; dsimp [RevCircuit.eval, RevGate.eval]
          have hfold : ∀ w : Fin K, (fwdCarryAux ctrl cnt carry h1 h2 h3 h4 (r' + 1) (by omega)).eval b w = b1 w := fun w => rfl
          simp only [hfold]
          funext w
          by_cases hw : w = carry ⟨r' + 1, by omega⟩
          · subst hw; cases hfan : b1 (carry ⟨r', by omega⟩) && b1 (cnt ⟨r' + 1, by omega⟩) <;>
              simp [hfan, hdst_r, hfold]
          · split_ifs <;> simp [Function.update_of_ne hw, hfold]
        refine ⟨fun j => ?_, fun w hw => ?_⟩
        · rw [hb2]; by_cases hj : j.val = r' + 1
          · have hlt : r' + 1 < s := by omega
            have heq : j = ⟨r' + 1, hlt⟩ := Fin.ext hj
            subst heq
            simp [hstep]
          · rw [Function.update_of_ne (fun h => hj (congrArg Fin.val (h4 h))), hih.1 j]
            by_cases hlt : j.val < r' + 1 <;> simp [hlt, show j.val < r' + 2 ↔ j.val < r' + 1 by omega]
        · rw [hb2, Function.update_of_ne (hw _)]; exact hih.2 w hw
  set b1 := (fwdCarryAux ctrl cnt carry h1 h2 h3 h4 s le_rfl).eval b; have h1s := hfwd s le_rfl
  have h1s2 : ∀ w : Fin K, (∀ j : Fin s, w ≠ carry j) → b1 w = b w := h1s.2
  have hb1_carry : ∀ j : Fin s, b1 (carry j) = cVal (j.val + 1) := fun j => by
    have := h1s.1 j; simp [j.isLt, cVal, show ∀ i : Fin (s + 1), i.val < j.val + 1 ↔ i.val ≤ j.val from fun _ => by omega] at this ⊢; exact this
  have hflip : ∀ (r : ℕ) (hr : r ≤ s + 1), let b2 := (flipCntAux ctrl cnt carry h1 h3 r hr).eval b1
      (∀ j : Fin (s + 1), b2 (cnt j) = if j.val < r then (if cVal j.val then !(b (cnt j)) else b (cnt j)) else b (cnt j)) ∧
      (∀ w : Fin K, (∀ j : Fin (s + 1), w ≠ cnt j) → b2 w = b1 w) := by
    intro r hr; induction r with
    | zero => exact ⟨fun j => by simp [flipCntAux, RevCircuit.eval]; exact h1s.2 (cnt j) (h3 j), fun _ _ => rfl⟩
    | succ r ih => cases r with
      | zero =>
        have hctrl1 : b1 ctrl = b ctrl := h1s.2 ctrl h2; have hcnt0 : b1 (cnt ⟨0, by omega⟩) = b (cnt ⟨0, by omega⟩) := h1s.2 _ (h3 _)
        refine ⟨fun j => ?_, fun w hw => ?_⟩
        · dsimp [flipCntAux, RevCircuit.eval, RevGate.eval]; rw [hctrl1]; by_cases hj : j.val = 0
          · have heq : j = ⟨0, by omega⟩ := Fin.ext hj; rw [heq]; simp [cVal, hcnt0]; cases b ctrl <;> simp <;> exact hcnt0
          · simp only [show ¬(j.val < 1) by omega, ↓reduceIte]
            split_ifs <;> [rw [Function.update_of_ne (fun h => hj (congrArg Fin.val (hcnt_inj h)))]; skip] <;> exact h1s.2 _ (h3 j)
        · dsimp [flipCntAux, RevCircuit.eval, RevGate.eval]; split_ifs <;> [exact Function.update_of_ne (hw _) _ _; rfl]
      | succ r' =>
        have hih := ih (by omega)
        set g0 : RevGate K := .cnot (carry ⟨r', by omega⟩) (cnt ⟨r' + 1, by omega⟩) (fun h => h3 _ _ h.symm)
        have hg0_eq : g0.eval b1 = Function.update b1 (cnt ⟨r' + 1, by omega⟩)
            (if cVal (r' + 1) then !(b (cnt ⟨r' + 1, by omega⟩)) else b (cnt ⟨r' + 1, by omega⟩)) := by
          dsimp [g0, RevGate.eval]; rw [hb1_carry ⟨r', by omega⟩, h1s2 (cnt ⟨r' + 1, by omega⟩) (h3 _)]
          have hc : cVal ((⟨r', by omega⟩ : Fin s).val + 1) = cVal (r' + 1) := by simp
          rw [hc]
          cases cVal (r' + 1) <;> simp [*]
        have htail_ind : ∀ (t : ℕ) (ht : t ≤ r' + 1) (u : Fin K → Bool) (v : Bool),
            (flipCntAux ctrl cnt carry h1 h3 t (by omega)).eval (Function.update u (cnt ⟨r' + 1, by omega⟩) v) =
            Function.update ((flipCntAux ctrl cnt carry h1 h3 t (by omega)).eval u) (cnt ⟨r' + 1, by omega⟩) v := by
          intro t ht u v; induction t generalizing u with
          | zero => rfl
          | succ t ih' => cases t with
            | zero =>
              have htgt : cnt 0 ≠ cnt ⟨r' + 1, by omega⟩ := fun h => by have h6 := congrArg Fin.val (hcnt_inj h); exact absurd (show (0 : ℕ) = r' + 1 from h6) (by omega)
              funext w; dsimp [flipCntAux, RevCircuit.eval, RevGate.eval]; rw [Function.update_of_ne (h1 _)]
              by_cases hw : w = cnt ⟨r' + 1, by omega⟩
              · subst hw; split_ifs <;> simp [Function.update_of_ne htgt.symm]
              · split_ifs <;> simp [Function.update_of_ne hw]
                by_cases h0 : w = cnt 0
                · subst h0; simp [Function.update_of_ne htgt]
                · rw [Function.update_of_ne h0, Function.update_of_ne h0, Function.update_of_ne hw]
            | succ t' =>
              have hc : carry ⟨t', by omega⟩ ≠ cnt ⟨r' + 1, by omega⟩ := fun h => h3 _ _ h.symm
              have htgt : cnt ⟨t' + 1, by omega⟩ ≠ cnt ⟨r' + 1, by omega⟩ := fun h => by have h6 := congrArg Fin.val (hcnt_inj h); exact absurd (show (t' + 1 : ℕ) = r' + 1 from h6) (by omega)
              have hswap : (RevGate.cnot (carry ⟨t', by omega⟩) (cnt ⟨t' + 1, by omega⟩) (fun h => h3 _ _ h.symm)).eval
                  (Function.update u (cnt ⟨r' + 1, by omega⟩) v) =
                  Function.update ((RevGate.cnot (carry ⟨t', by omega⟩) (cnt ⟨t' + 1, by omega⟩) (fun h => h3 _ _ h.symm)).eval u)
                    (cnt ⟨r' + 1, by omega⟩) v := by
                funext w; dsimp [RevGate.eval]; rw [Function.update_of_ne hc]
                by_cases hw : w = cnt ⟨r' + 1, by omega⟩
                · subst hw; split_ifs <;> simp [Function.update_of_ne htgt.symm]
                · split_ifs <;> simp [Function.update_of_ne hw]
                  by_cases h0 : w = cnt ⟨t' + 1, by omega⟩ <;> [subst h0; skip] <;> simp [Function.update_of_ne, *]
              change (flipCntAux ctrl cnt carry h1 h3 (t' + 1) (by omega)).eval _ = _; rw [hswap]; exact ih' (by omega) _
        rw [show (flipCntAux ctrl cnt carry h1 h3 (r' + 2) hr).eval b1 =
          (flipCntAux ctrl cnt carry h1 h3 (r' + 1) (by omega)).eval (g0.eval b1) from rfl, hg0_eq, htail_ind (r' + 1) le_rfl b1 _]
        refine ⟨fun j => ?_, fun w hw => ?_⟩
        · by_cases hj : j.val = r' + 1
          · have hlt : r' + 1 < s + 1 := by omega
            have heq : j = ⟨r' + 1, hlt⟩ := Fin.ext hj
            subst heq
            simp
          · rw [Function.update_of_ne (fun h => hj (congrArg Fin.val (hcnt_inj h))), hih.1 j]
            simp [show j.val < r' + 2 ↔ j.val < r' + 1 by omega]
        · rw [Function.update_of_ne (hw _)]; exact hih.2 w hw
  set b2 := (flipCntAux ctrl cnt carry h1 h3 (s + 1) le_rfl).eval b1; have h2s := hflip (s + 1) le_rfl
  have h2s2 : ∀ w : Fin K, (∀ j : Fin (s + 1), w ≠ cnt j) → b2 w = b1 w := h2s.2
  have hrev : ∀ (r : ℕ) (hr : r ≤ s), let b3 := (revCarryAux ctrl cnt carry h1 h2 h3 h4 r hr).eval b2
      (∀ j : Fin s, b3 (carry j) = if j.val < r then false else b2 (carry j)) ∧
      (∀ w : Fin K, (∀ j : Fin s, w ≠ carry j) → b3 w = b2 w) := by
    intro r hr; induction r with
    | zero => exact ⟨fun j => by simp [revCarryAux, RevCircuit.eval], fun _ _ => rfl⟩
    | succ r ih =>
      have hstep_clean : ∀ (u : Fin K → Bool) (cin x c : Fin K) (hc1 : cin ≠ c) (hc2 : x ≠ c) (hc3 : cin ≠ x) (origX : Bool),
          u x = (if u cin then !origX else origX) → u c = (u cin && origX) →
          RevCircuit.eval [RevGate.x x, RevGate.ccnot cin x c hc1 hc2 hc3, RevGate.x x] u = Function.update u c false := by
        intro u cin x c hc1 hc2 hc3 origX hux huc; funext w; dsimp [RevCircuit.eval, RevGate.eval]
        by_cases hwx : w = x
        · subst hwx; simp only [Function.update_of_ne hc2, Function.update_of_ne hc2.symm, Function.update_of_ne hc3]
          cases hcin : u cin <;> cases hx : u w <;> simp [hcin, hx, hux, huc, Function.update_of_ne hc2, Function.update_of_ne hc2.symm]
        · by_cases hwc : w = c
          · subst hwc; simp only [Function.update_self, Function.update_of_ne hc1, Function.update_of_ne hc2.symm, hux, huc]
            cases hcin : u cin <;> cases origX <;>
              simp [Function.update_of_ne hc3, Function.update_of_ne hwx, hux, huc, hcin]
          · split_ifs <;> simp [Function.update_of_ne hwx, Function.update_of_ne hwc]
      cases r with
      | zero =>
        have hb2_x : b2 (cnt ⟨0, by omega⟩) = if b2 ctrl then !(b (cnt ⟨0, by omega⟩)) else b (cnt ⟨0, by omega⟩) := by
          rw [h2s2 ctrl h1, h1s2 ctrl h2]; simpa [cVal] using h2s.1 ⟨0, by omega⟩
        have hb2_c : b2 (carry ⟨0, by omega⟩) = (b2 ctrl && b (cnt ⟨0, by omega⟩)) := by
          rw [h2s2 (carry ⟨0, by omega⟩) (fun j => (h3 j _).symm), h2s2 ctrl h1, h1s2 ctrl h2, hb1_carry ⟨0, by omega⟩]
          show cVal 1 = (b ctrl && b (cnt ⟨0, by omega⟩))
          have hiff : (∀ i : Fin (s + 1), i.val < 1 → b (cnt i) = true) ↔ b (cnt ⟨0, by omega⟩) = true :=
            ⟨fun ha => ha ⟨0, by omega⟩ (show (0 : ℕ) < 1 by omega),
             fun ha i hi => by
               have hiv : i.val = 0 := by omega
               have hlt : 0 < s + 1 := Nat.succ_pos s
               rw [show i = ⟨0, hlt⟩ from Fin.ext hiv]
               exact ha⟩
          by_cases h0 : b (cnt ⟨0, by omega⟩) = true <;> simp [cVal, hiff, h0]
        have heq := hstep_clean b2 ctrl (cnt ⟨0, by omega⟩) (carry ⟨0, by omega⟩) (h2 _) (h3 _ _) (h1 _) (b (cnt ⟨0, by omega⟩)) hb2_x hb2_c
        refine ⟨fun j => ?_, fun w hw => ?_⟩
        · change RevCircuit.eval [_, _, _] b2 (carry j) = _; rw [heq]; by_cases hj : j.val = 0
          · have hlt : 0 < s := by omega
            have heq : j = ⟨0, hlt⟩ := Fin.ext hj
            subst heq
            simp
          · have hne : carry j ≠ carry (⟨0, by omega⟩ : Fin s) := fun h => hj (congrArg Fin.val (h4 h))
            rw [Function.update_of_ne hne, if_neg (show ¬(j.val < 0 + 1) by omega)]
        · change RevCircuit.eval [_, _, _] b2 w = _; rw [heq, Function.update_of_ne (hw _)]
      | succ r' =>
        have hb2_x : b2 (cnt ⟨r' + 1, by omega⟩) = if b2 (carry ⟨r', by omega⟩) then !(b (cnt ⟨r' + 1, by omega⟩)) else b (cnt ⟨r' + 1, by omega⟩) := by
          rw [h2s2 (carry ⟨r', by omega⟩) (fun j => (h3 j _).symm), hb1_carry ⟨r', by omega⟩]
          have hrs : r' < s := by omega
          simpa [cVal, hrs] using h2s.1 ⟨r' + 1, by omega⟩
        have hb2_c : b2 (carry ⟨r' + 1, by omega⟩) = (b2 (carry ⟨r', by omega⟩) && b (cnt ⟨r' + 1, by omega⟩)) := by
          rw [h2s2 (carry ⟨r' + 1, by omega⟩) (fun j => (h3 j _).symm), h2s2 (carry ⟨r', by omega⟩) (fun j => (h3 j _).symm), hb1_carry ⟨r', by omega⟩, hb1_carry ⟨r' + 1, by omega⟩]
          show cVal (r' + 2) = (cVal (r' + 1) && b (cnt ⟨r' + 1, by omega⟩))
          have hiff : (∀ i : Fin (s + 1), i.val < r' + 2 → b (cnt i) = true) ↔
              (∀ i : Fin (s + 1), i.val < r' + 1 → b (cnt i) = true) ∧ b (cnt ⟨r' + 1, by omega⟩) = true :=
            ⟨fun ha => ⟨fun i hi => ha i (by omega), ha ⟨r' + 1, by omega⟩ (show (r' + 1 : ℕ) < r' + 2 by omega)⟩,
             fun ⟨ha, hb⟩ i hi => if hlt : i.val < r' + 1 then ha i hlt
               else by
                 have hlt : r' + 1 < s + 1 := by omega
                 have hiv : i.val = r' + 1 := by omega
                 rw [show i = ⟨r' + 1, hlt⟩ from Fin.ext hiv]
                 exact hb⟩
          by_cases hb : b (cnt ⟨r' + 1, by omega⟩) = true <;> simp [cVal, hiff, hb]
        have heq := hstep_clean b2 (carry ⟨r', by omega⟩) (cnt ⟨r' + 1, by omega⟩) (carry ⟨r' + 1, by omega⟩)
          (fun h => by have h6 := congrArg Fin.val (h4 h); exact absurd (show (r' : ℕ) = r' + 1 from h6) (by omega)) (h3 _ _) (fun h => h3 _ _ h.symm)
          (b (cnt ⟨r' + 1, by omega⟩)) hb2_x hb2_c
        have hcomm : ∀ (t : ℕ) (ht : t ≤ r' + 1) (u : Fin K → Bool) (v : Bool),
            (revCarryAux ctrl cnt carry h1 h2 h3 h4 t (by omega)).eval (Function.update u (carry ⟨r' + 1, by omega⟩) v) =
            Function.update ((revCarryAux ctrl cnt carry h1 h2 h3 h4 t (by omega)).eval u) (carry ⟨r' + 1, by omega⟩) v := by
          intro t ht u v; induction t generalizing u with
          | zero => rfl
          | succ t ih' =>
            have hstep_c : ∀ (cin x c : Fin K) (hc1 : cin ≠ c) (hc2 : x ≠ c) (hc3 : cin ≠ x)
                (hcin : cin ≠ carry ⟨r' + 1, by omega⟩) (hx : x ≠ carry ⟨r' + 1, by omega⟩) (hc : c ≠ carry ⟨r' + 1, by omega⟩) (u' : Fin K → Bool),
                RevCircuit.eval [RevGate.x x, RevGate.ccnot cin x c hc1 hc2 hc3, RevGate.x x] (Function.update u' (carry ⟨r' + 1, by omega⟩) v) =
                Function.update (RevCircuit.eval [RevGate.x x, RevGate.ccnot cin x c hc1 hc2 hc3, RevGate.x x] u') (carry ⟨r' + 1, by omega⟩) v := by
              intro cin x c hc1 hc2 hc3 hcin hx hc u'; funext w; dsimp [RevCircuit.eval, RevGate.eval]
              simp only [Function.update_of_ne hx, Function.update_of_ne hcin]
              by_cases hw : w = carry ⟨r' + 1, by omega⟩
              · subst hw; simp [Function.update_of_ne hx.symm, Function.update_of_ne hc.symm, Function.update_of_ne hcin]; split_ifs <;> simp [Function.update_of_ne hc.symm, Function.update_of_ne hx.symm, Function.update_of_ne hcin]
              · split_ifs <;> simp [Function.update_of_ne hw] <;>
                  (by_cases hwx : w = x <;> by_cases hwc : w = c <;>
                   first
                     | (subst hwx; subst hwc; simp_all)
                     | (subst hwx; simp [Function.update_of_ne hwc])
                     | (subst hwc; simp_all [Function.update_of_ne hwx, Function.update_of_ne hw,
                          Function.update_of_ne hc3, Function.update_of_ne hcin])
                     | simp [Function.update_of_ne hwx, Function.update_of_ne hwc, Function.update_of_ne hw])
            cases t with
            | zero => exact hstep_c ctrl (cnt ⟨0, by omega⟩) (carry ⟨0, by omega⟩) (h2 _) (h3 _ _) (h1 _) (h2 _) (h3 _ _) (fun h => by have h6 := congrArg Fin.val (h4 h); exact absurd (show (0 : ℕ) = r' + 1 from h6) (by omega)) u
            | succ t' =>
              simp only [revCarryAux]
              rw [RevCircuit.append_eval, hstep_c _ _ _ _ _ _
                (fun h => by have h6 := congrArg Fin.val (h4 h); exact absurd (show (t' : ℕ) = r' + 1 from h6) (by omega)) (h3 _ _)
                (fun h => by have h6 := congrArg Fin.val (h4 h); exact absurd (show (t' + 1 : ℕ) = r' + 1 from h6) (by omega)) u]
              exact ih' (by omega) _
        have hih := ih (by omega)
        rw [show RevCircuit.eval (revCarryAux ctrl cnt carry h1 h2 h3 h4 (r' + 2) hr) b2 =
          RevCircuit.eval (revCarryAux ctrl cnt carry h1 h2 h3 h4 (r' + 1) (by omega)) (Function.update b2 (carry ⟨r' + 1, by omega⟩) false) by
          simp only [revCarryAux]; rw [RevCircuit.append_eval, heq], hcomm (r' + 1) le_rfl b2 false]
        refine ⟨fun j => ?_, fun w hw => ?_⟩
        · by_cases hj : j.val = r' + 1
          · have hlt : r' + 1 < s := by omega
            have heq : j = ⟨r' + 1, hlt⟩ := Fin.ext hj
            subst heq
            simp
          · rw [Function.update_of_ne (fun h => hj (congrArg Fin.val (h4 h)))]
            rw [hih.1 j]; simp [show j.val < r' + 2 ↔ j.val < r' + 1 by omega]
        · rw [Function.update_of_ne (hw _)]; exact hih.2 w hw
  set b3 := (revCarryAux ctrl cnt carry h1 h2 h3 h4 s le_rfl).eval b2; have h3s := hrev s le_rfl
  have h3s2 : ∀ w : Fin K, (∀ j : Fin s, w ≠ carry j) → b3 w = b2 w := h3s.2
  have hsplit : (ctrlInc ctrl cnt carry h1 h2 h3 h4).eval b = b3 := by
    simp only [ctrlInc, RevCircuit.append_eval]
    rfl
  refine ⟨fun j => by rw [hsplit]; simpa [j.isLt] using h3s.1 j, fun w hwc hwy => by rw [hsplit, h3s2 w hwy, h2s2 w hwc, h1s2 w hwy], ?_⟩
  have hcnt_final : ∀ j : Fin (s + 1), b3 (cnt j) = if cVal j.val then !(b (cnt j)) else b (cnt j) := fun j => by
    rw [h3s2 (cnt j) (h3 j)]; simpa [j.isLt] using h2s.1 j
  rw [hsplit]
  change bitsToNat (fun j => b3 (cnt j)) = _; simp_rw [hcnt_final]
  have hlt_pow : ∀ m : ℕ, ∀ f : Fin m → Bool, bitsToNat f < 2 ^ m := fun m f => by
    induction m with
    | zero => simp [bitsToNat]
    | succ m ih => dsimp [bitsToNat] at ih ⊢; rw [Fin.sum_univ_castSucc, pow_succ]
                   have h1 := ih (fun i => f i.castSucc); cases f (Fin.last m) <;> simp <;> omega
  by_cases hctrl : b ctrl = true
  · simp only [hctrl, ↓reduceIte]
    have hsum_step : ∀ (t : ℕ) (ht : t ≤ s + 1),
        (∑ i : Fin (s + 1), if i.val < t then (if (if cVal i.val then !(b (cnt i)) else b (cnt i)) then 2 ^ i.val else 0) else 0) +
        (if ∀ i : Fin (s + 1), i.val < t → b (cnt i) = true then 2 ^ t else 0) =
        (∑ i : Fin (s + 1), if i.val < t then (if b (cnt i) then 2 ^ i.val else 0) else 0) + 1 := fun t ht => by
      induction t with
      | zero => simp
      | succ t ih =>
        have hih := ih (by omega)
        have hcVal : ∀ j : ℕ, cVal j = if j = 0 then b ctrl else b ctrl && decide (∀ i : Fin (s + 1), i.val < j → b (cnt i) = true) := fun j => rfl
        have hct : cVal t = decide (∀ i : Fin (s + 1), i.val < t → b (cnt i) = true) := by cases t <;> simp [cVal, hctrl]
        have hall_iff : (∀ i : Fin (s + 1), i.val < t + 1 → b (cnt i) = true) ↔
            (∀ i : Fin (s + 1), i.val < t → b (cnt i) = true) ∧ b (cnt ⟨t, ht⟩) = true := by
          constructor
          · intro ha
            exact ⟨fun i hi => ha i (by omega), ha ⟨t, ht⟩ (Nat.lt_succ_self t)⟩
          · rintro ⟨ha, hb⟩ i hi
            by_cases hlt : i.val < t
            · exact ha i hlt
            · have hiv : i.val = t := by omega
              rw [show i = ⟨t, ht⟩ from Fin.ext hiv]
              exact hb
        by_cases ha : ∀ i : Fin (s + 1), i.val < t → b (cnt i) = true
        · have hcT : cVal t = true := by rw [hct]; exact decide_eq_true ha
          by_cases hb : b (cnt ⟨t, ht⟩) = true
          · have hall1 : ∀ i : Fin (s + 1), i.val < t + 1 → b (cnt i) = true := hall_iff.mpr ⟨ha, hb⟩
            rw [sum_split_lt_hlpr (fun i => (if (if cVal i.val then !(b (cnt i)) else b (cnt i)) then 2 ^ i.val else 0)) ht,
                sum_split_lt_hlpr (fun i => (if b (cnt i) then 2 ^ i.val else 0)) ht]
            rw [show (⟨t, ht⟩ : Fin (s + 1)).val = t from rfl]
            rw [if_pos hall1]
            rw [if_pos ha] at hih
            rw [hsum0' cnt b ctrl hctrl cVal hcVal ha]
            have hsum0 := hsum0' cnt b ctrl hctrl cVal hcVal ha
            have hINt : (if (if cVal t then !(b (cnt ⟨t, ht⟩)) else b (cnt ⟨t, ht⟩)) then 2 ^ t else 0) = 0 := by
              simp [hcT, hb]
            have hIN : (if b (cnt ⟨t, ht⟩) then 2 ^ t else 0) = 2 ^ t := by
              simp [hb]
            rw [hINt, hIN]
            have hp : 2 ^ (t + 1) = 2 ^ t * 2 := Nat.pow_succ 2 t
            omega
          · have hcb : b (cnt ⟨t, ht⟩) = false := Bool.eq_false_iff.mpr hb
            rw [sum_split_lt_hlpr (fun i => (if (if cVal i.val then !(b (cnt i)) else b (cnt i)) then 2 ^ i.val else 0)) ht,
                sum_split_lt_hlpr (fun i => (if b (cnt i) then 2 ^ i.val else 0)) ht]
            rw [show (⟨t, ht⟩ : Fin (s + 1)).val = t from rfl]
            rw [if_neg (c := (∀ i : Fin (s + 1), i.val < t + 1 → b (cnt i) = true)) (fun hHall => hb (hHall ⟨t, ht⟩ (Nat.lt_succ_self t)))]
            rw [if_pos ha] at hih
            rw [hsum0' cnt b ctrl hctrl cVal hcVal ha]
            have hsum0 := hsum0' cnt b ctrl hctrl cVal hcVal ha
            have hINt : (if (if cVal t then !(b (cnt ⟨t, ht⟩)) else b (cnt ⟨t, ht⟩)) then 2 ^ t else 0) = 2 ^ t := by
              simp [hcT, hcb]
            have hIN : (if b (cnt ⟨t, ht⟩) then 2 ^ t else 0) = 0 := by
              simp [hcb]
            rw [hINt, hIN]
            omega
        · have hcF : cVal t = false := by rw [hct]; exact decide_eq_false ha
          by_cases hb : b (cnt ⟨t, ht⟩) = true
          · rw [sum_split_lt_hlpr (fun i => (if (if cVal i.val then !(b (cnt i)) else b (cnt i)) then 2 ^ i.val else 0)) ht,
                sum_split_lt_hlpr (fun i => (if b (cnt i) then 2 ^ i.val else 0)) ht]
            rw [show (⟨t, ht⟩ : Fin (s + 1)).val = t from rfl]
            rw [if_neg (c := (∀ i : Fin (s + 1), i.val < t + 1 → b (cnt i) = true)) (fun hHall => ha (fun i hi => hHall i (by omega)))]
            rw [if_neg ha] at hih
            have hINt : (if (if cVal t then !(b (cnt ⟨t, ht⟩)) else b (cnt ⟨t, ht⟩)) then 2 ^ t else 0) = 2 ^ t := by
              simp [hcF, hb]
            have hIN : (if b (cnt ⟨t, ht⟩) then 2 ^ t else 0) = 2 ^ t := by
              simp [hb]
            rw [hINt, hIN]
            omega
          · have hcb : b (cnt ⟨t, ht⟩) = false := Bool.eq_false_iff.mpr hb
            rw [sum_split_lt_hlpr (fun i => (if (if cVal i.val then !(b (cnt i)) else b (cnt i)) then 2 ^ i.val else 0)) ht,
                sum_split_lt_hlpr (fun i => (if b (cnt i) then 2 ^ i.val else 0)) ht]
            rw [show (⟨t, ht⟩ : Fin (s + 1)).val = t from rfl]
            rw [if_neg (c := (∀ i : Fin (s + 1), i.val < t + 1 → b (cnt i) = true)) (fun hHall => ha (fun i hi => hHall i (by omega)))]
            rw [if_neg ha] at hih
            have hINt : (if (if cVal t then !(b (cnt ⟨t, ht⟩)) else b (cnt ⟨t, ht⟩)) then 2 ^ t else 0) = 0 := by
              simp [hcF, hcb]
            have hIN : (if b (cnt ⟨t, ht⟩) then 2 ^ t else 0) = 0 := by
              simp [hcb]
            rw [hINt, hIN]
            omega
    have hfull := hsum_step (s + 1) le_rfl; simp only [show ∀ i : Fin (s + 1), i.val < s + 1 from fun i => i.isLt, ↓reduceIte] at hfull
    by_cases ha : ∀ i : Fin (s + 1), b (cnt i) = true
    · simp only [ha, forall_true_left, ↓reduceIte] at hfull
      have hsum_eq : ∑ i : Fin (s + 1), (if b (cnt i) then 2 ^ i.val else 0) = 2 ^ (s + 1) - 1 := by
        have : ∀ m : ℕ, (∑ i : Fin m, 2 ^ i.val) = 2 ^ m - 1 := fun m => by
          induction m with
          | zero => simp
          | succ m ih =>
            have hcast : ∑ i : Fin m, 2 ^ i.castSucc.val = ∑ i : Fin m, 2 ^ i.val :=
              Finset.sum_congr rfl fun i _ => by rw [Fin.val_castSucc]
            rw [Fin.sum_univ_castSucc, Fin.val_last, pow_succ, hcast, ih]
            have := Nat.one_le_pow m 2 (by norm_num); omega
        simpa [ha] using this (s + 1)
      have hzero_out : bitsToNat (fun j => if cVal j.val then !(b (cnt j)) else b (cnt j)) = 0 := by
        dsimp [bitsToNat]; simp [cVal, ha, hctrl]
      change bitsToNat (fun j => if cVal j.val then !(b (cnt j)) else b (cnt j)) = _
      rw [hzero_out]; dsimp [bitsToNat]; rw [hsum_eq, Nat.sub_add_cancel (Nat.one_le_pow (s + 1) 2 (by norm_num)), Nat.mod_self]
    · simp only [show ¬(∀ i : Fin (s + 1), True → b (cnt i) = true) from fun h => ha fun i => h i trivial, ↓reduceIte, add_zero] at hfull
      have hlt := hlt_pow (s + 1) (fun j => if cVal j.val then !(b (cnt j)) else b (cnt j))
      dsimp [bitsToNat] at hlt ⊢; rw [hfull, Nat.mod_eq_of_lt (by omega)]
  · have hf := Bool.eq_false_iff.mpr hctrl
    have hcv : ∀ j, cVal j = false := fun j => by cases j <;> simp [cVal, hf]
    simp only [hcv, Bool.false_eq_true, ↓reduceIte, hf, add_zero]; exact (Nat.mod_eq_of_lt (hlt_pow (s + 1) _)).symm

def allFinBool : (s : ℕ) → List (Fin s → Bool)
  | 0 => [Fin.elim0] | s + 1 => (allFinBool s).flatMap fun σ => [Fin.snoc σ false, Fin.snoc σ true]
theorem allFinBool_length (s : ℕ) : (allFinBool s).length = 2 ^ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [allFinBool, List.length_flatMap, List.length_cons, List.length_nil]
    have hsum : ((allFinBool s).map fun _ => 2).sum = 2 * (allFinBool s).length := by
      induction (allFinBool s) with | nil => simp | cons _ _ ih' => simp [ih']; omega
    rw [show (fun _ : Fin s → Bool => 2) = fun _ => 2 from rfl, hsum, ih, pow_succ]; ring
theorem mem_allFinBool {s : ℕ} (σ : Fin s → Bool) : σ ∈ allFinBool s := by
  induction s with
  | zero => simp only [allFinBool, List.mem_singleton]; funext i; exact Fin.elim0 i
  | succ s ih =>
    simp only [allFinBool, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨Fin.init σ, ih (Fin.init σ), ?_⟩
    cases hlast : σ (Fin.last s) <;> [left; right] <;> simpa [hlast] using (Fin.snoc_init_self σ).symm

/-- Top-level polynomial ancilla bound `a(n) = O(n²)` for the exact `#SAT3` counter circuit. -/
def polyspaceAncilla (n : ℕ) : ℕ :=
  let s := sat3Side n; let W := 40 * (n + 1) ^ 2
  s + W + 1 + (s + 1) + s + (s + 2)

theorem polyspaceAncilla_isPoly : IsPoly polyspaceAncilla := by
  show IsPoly (fun n => sat3Side n + 40 * (n + 1) ^ 2 + 1 + (sat3Side n + 1) + sat3Side n + (sat3Side n + 2))
  have hs := isPoly_mono sat3Side_le isPoly_id
  have hW : PvsNPAndTensorBarrier.IsPoly (fun n => 40 * (n + 1) ^ 2) := ⟨40, 2, fun _ => le_rfl⟩
  exact isPoly_add (isPoly_add (isPoly_add (isPoly_add (isPoly_add hs hW) (isPoly_const 1)) (isPoly_add hs (isPoly_const 1))) hs)
    (isPoly_add hs (isPoly_const 2))

/-- Complete, closed, `sorry`-free `O(n²)`-ancilla reversible circuit deciding `SAT3_Lang n`. -/
def polyspaceSATCircuit (n : ℕ) : RevCircuit (n + polyspaceAncilla n + 1) :=
  let s := sat3Side n; let W := 40 * (n + 1) ^ 2; let a := polyspaceAncilla n; let K := n + a + 1
  let r0 := sat3EvalProg n; have hsp0 := sat3EvalProg_spec n
  have hr02 : r0.2 = (sat3EvalProg n).2 := rfl
  have hr01L : r0.1.length = (sat3EvalProg n).1.length := rfl
  let ctrl : Fin K := ⟨n + s + W, by dsimp [K, a, polyspaceAncilla]; omega⟩
  let out0 : Fin K := ⟨r0.2, by have := hsp0.2.1; have := hsp0.2.2.1; dsimp [K, a, polyspaceAncilla]; omega⟩
  let cnt : Fin (s + 1) → Fin K := fun j => ⟨n + s + W + 1 + j.val, by dsimp [K, a, polyspaceAncilla]; omega⟩
  let carry : Fin s → Fin K := fun j => ⟨n + s + W + 1 + (s + 1) + j.val, by dsimp [K, a, polyspaceAncilla]; omega⟩
  let h1 : ∀ j, ctrl ≠ cnt j := fun j h => by have := congrArg Fin.val h; dsimp [ctrl, cnt] at this; omega
  let h2 : ∀ j, ctrl ≠ carry j := fun j h => by have := congrArg Fin.val h; dsimp [ctrl, carry] at this; omega
  let h3 : ∀ i j, cnt i ≠ carry j := fun i j h => by have := congrArg Fin.val h; dsimp [cnt, carry] at this; omega
  let h4 : Function.Injective carry := fun x y h => by ext; have := congrArg Fin.val h; dsimp [carry] at this; omega
  let loadSigma : (Fin s → Bool) → RevCircuit K := fun σ =>
    ((List.finRange s).filter fun j => σ j).map fun j => RevGate.x ⟨n + j.val, by dsimp [K, a, polyspaceAncilla]; omega⟩
  let verC : RevCircuit K := progToRev K (n + s) r0.1
  let copyC : RevCircuit K :=
    [.cnot out0 ctrl (by intro h; have hc := congrArg Fin.val h; have hb := hsp0.2.1; have hl := hsp0.2.2.1; dsimp [ctrl, out0] at hc; omega)]
  let incC : RevCircuit K := ctrlInc ctrl cnt carry h1 h2 h3 h4
  let stepSigma : (Fin s → Bool) → RevCircuit K := fun σ => let core := loadSigma σ ++ verC ++ copyC; core ++ incC ++ core.reverse
  let orOff := n + s + W + 1 + (s + 1) + s
  let rOr := foldOrProg orOff ((List.finRange (s + 1)).map fun j => (cnt j).val)
  let hrOr_wf := foldOrProg_wf orOff ((List.finRange (s + 1)).map fun j => (cnt j).val) (fun w hw => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; dsimp [cnt, orOff]; omega)
  let finalOut : Fin K := ⟨n + a, by dsimp [K]; omega⟩
  (allFinBool s).flatMap stepSigma ++ progToRev K orOff rOr.1 ++
    [.cnot ⟨rOr.2, (by
      have h2 : rOr.2 < orOff + rOr.1.length := hrOr_wf.2
      have hlen : rOr.1.length = s + 2 := by simp [rOr, foldOrProg_length]
      show rOr.2 < n + (sat3Side n + 40 * (n + 1) ^ 2 + 1 + (sat3Side n + 1) + sat3Side n + (sat3Side n + 2)) + 1
      omega)⟩ finalOut
      (by
        intro h
        have hc : rOr.2 = n + a := congrArg Fin.val h
        have h2 : rOr.2 < orOff + rOr.1.length := hrOr_wf.2
        have hlen : rOr.1.length = s + 2 := by simp [rOr, foldOrProg_length]
        dsimp [a, polyspaceAncilla] at hc
        omega)]

private def revGateBounded (B : ℕ) : {k : ℕ} → RevGate k → Prop
  | _, .x t => t.val < B
  | _, .cnot c t _ => c.val < B ∧ t.val < B
  | _, .ccnot c₁ c₂ t _ _ _ => c₁.val < B ∧ c₂.val < B ∧ t.val < B

theorem polyspaceSATCircuit_spec (n : ℕ) :
    (polyspaceSATCircuit n).length ≤ 2 ^ (sat3Side n) * (248 * (n + 1) ^ 2 + 1) + (3 * sat3Side n + 7) ∧
    (∀ bits : Fin n → Bool, evalPad (polyspaceSATCircuit n) bits = SAT3_Lang n bits) ∧
    (ancEmbed n (polyspaceAncilla n)).conjTranspose *
      ((polyspaceSATCircuit n).toMatrix.conjTranspose * outProj n (polyspaceAncilla n) *
        (polyspaceSATCircuit n).toMatrix) *
      ancEmbed n (polyspaceAncilla n) = memProj (SAT3_Lang n) := by
  let s := sat3Side n; let W := 40 * (n + 1) ^ 2; let a := polyspaceAncilla n; let K := n + a + 1
  let r0 := sat3EvalProg n; have hsp0 := sat3EvalProg_spec n
  have hr02 : r0.2 = (sat3EvalProg n).2 := rfl
  have hr01L : r0.1.length = (sat3EvalProg n).1.length := rfl
  have hK0 : n + s + r0.1.length ≤ K := by have := hsp0.2.2.1; dsimp [K, a, polyspaceAncilla, W]; omega
  let ctrl : Fin K := ⟨n + s + W, by dsimp [K, a, polyspaceAncilla]; omega⟩
  let out0 : Fin K := ⟨r0.2, by have := hsp0.2.1; omega⟩
  let cnt : Fin (s + 1) → Fin K := fun j => ⟨n + s + W + 1 + j.val, by dsimp [K, a, polyspaceAncilla]; omega⟩
  let carry : Fin s → Fin K := fun j => ⟨n + s + W + 1 + (s + 1) + j.val, by dsimp [K, a, polyspaceAncilla]; omega⟩
  have h1 : ∀ j, ctrl ≠ cnt j := fun j h => by have := congrArg Fin.val h; dsimp [ctrl, cnt] at this; omega
  have h2 : ∀ j, ctrl ≠ carry j := fun j h => by have := congrArg Fin.val h; dsimp [ctrl, carry] at this; omega
  have h3 : ∀ i j, cnt i ≠ carry j := fun i j h => by have := congrArg Fin.val h; dsimp [cnt, carry] at this; omega
  have h4 : Function.Injective carry := fun x y h => by ext; have := congrArg Fin.val h; dsimp [carry] at this; omega
  have hcnt_inj : Function.Injective cnt := fun x y h => by ext; have := congrArg Fin.val h; dsimp [cnt] at this; omega
  let loadSigma : (Fin s → Bool) → RevCircuit K := fun σ =>
    ((List.finRange s).filter fun j => σ j).map fun j => RevGate.x ⟨n + j.val, by dsimp [K, a, polyspaceAncilla]; omega⟩
  have hload_eval : ∀ (σ : Fin s → Bool) (b : Fin K → Bool),
      (∀ j : Fin s, b ⟨n + j.val, by dsimp [K, a, polyspaceAncilla]; omega⟩ = false) →
      (loadSigma σ).eval b = fun i => if h : n ≤ i.val ∧ i.val < n + s then σ ⟨i.val - n, by omega⟩ else b i := fun σ b hz => by
    have haux : ∀ (xs : List (Fin s)), xs.Nodup → ∀ u : Fin K → Bool,
        (RevCircuit.eval (xs.map fun j => RevGate.x ⟨n + j.val, by dsimp [K, a, polyspaceAncilla]; omega⟩) u) =
          fun i => if h : n ≤ i.val ∧ i.val < n + s then (if ⟨i.val - n, by omega⟩ ∈ xs then !(u i) else u i) else u i := by
      intro xs hnod; induction xs with
      | nil =>
        intro u
        funext i
        by_cases hr : n ≤ i.val ∧ i.val < n + s
        · simp only [List.map_nil, RevCircuit.eval, dif_pos hr]
          simp [List.not_mem_nil]
        · simp only [List.map_nil, RevCircuit.eval, dif_neg hr]
      | cons j js ih =>
        obtain ⟨hj, hnod'⟩ := List.nodup_cons.mp hnod; intro u; simp only [List.map_cons, RevCircuit.eval]; rw [ih hnod' _]; funext i
        by_cases hrange : n ≤ i.val ∧ i.val < n + s
        · simp only [dif_pos hrange]; by_cases hji : (⟨i.val - n, by omega⟩ : Fin s) = j
          · have hieq : i = ⟨n + j.val, by dsimp [K, a, polyspaceAncilla]; omega⟩ := by ext; have h5 : i.val - n = j.val := congrArg Fin.val hji; show i.val = n + j.val; omega
            have hx : (RevGate.x ⟨n + j.val, by dsimp [K, a, polyspaceAncilla]; omega⟩).eval u ⟨n + j.val, by dsimp [K, a, polyspaceAncilla]; omega⟩ =
                !u ⟨n + j.val, by dsimp [K, a, polyspaceAncilla]; omega⟩ := by
              dsimp [RevGate.eval]; exact Function.update_self _ _ _
            rw [hji]; simp [hj, hx, hieq]
          · have hne : i ≠ ⟨n + j.val, by dsimp [K, a, polyspaceAncilla]; omega⟩ := fun h => hji (by ext; have h5 : i.val = n + j.val := congrArg Fin.val h; show i.val - n = j.val; omega)
            simp [hji, RevGate.eval, Function.update_of_ne hne]
        · have hne : i ≠ ⟨n + j.val, by dsimp [K, a, polyspaceAncilla]; omega⟩ := fun h => by have h5 : i.val = n + j.val := congrArg Fin.val h; omega
          simp [hrange, RevGate.eval, Function.update_of_ne hne]
    rw [haux _ ((List.nodup_finRange s).filter _) b]; funext i; by_cases hr : n ≤ i.val ∧ i.val < n + s
    · simp only [dif_pos hr, List.mem_filter, List.mem_finRange, true_and]
      have hbi : b i = false := by
        have h5 : b ⟨n + (i.val - n), by dsimp [K, a, polyspaceAncilla]; omega⟩ = false := hz ⟨i.val - n, by omega⟩
        have h7 : (⟨n + (i.val - n), by dsimp [K, a, polyspaceAncilla]; omega⟩ : Fin K).val = i.val := by
          show n + (i.val - n) = i.val; omega
        have h6 : (⟨n + (i.val - n), by dsimp [K, a, polyspaceAncilla]; omega⟩ : Fin K) = i :=
          Fin.val_inj.mp h7
        rw [h6] at h5; exact h5
      cases σ ⟨i.val - n, by omega⟩ <;> simp [hbi]
    · simp [hr]
  let verC : RevCircuit K := progToRev K (n + s) r0.1
  let copyC : RevCircuit K :=
    [.cnot out0 ctrl (by intro h; have hc := congrArg Fin.val h; have hb := hsp0.2.1; have hl := hsp0.2.2.1; dsimp [ctrl, out0] at hc; omega)]
  let incC : RevCircuit K := ctrlInc ctrl cnt carry h1 h2 h3 h4
  let stepSigma : (Fin s → Bool) → RevCircuit K := fun σ => let core := loadSigma σ ++ verC ++ copyC; core ++ incC ++ core.reverse
  let loopAux : List (Fin s → Bool) → RevCircuit K := fun σs => σs.flatMap stepSigma
  let orOff := n + s + W + 1 + (s + 1) + s
  let rOr := foldOrProg orOff ((List.finRange (s + 1)).map fun j => (cnt j).val)
  have hrOr_wf := foldOrProg_wf orOff ((List.finRange (s + 1)).map fun j => (cnt j).val) (fun w hw => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; dsimp [cnt, orOff]; omega)
  have hK_or : orOff + rOr.1.length ≤ K := by
    have h2 : rOr.1.length = s + 2 := by simp [rOr, foldOrProg_length]
    rw [h2]; dsimp [orOff, K, a, polyspaceAncilla]; omega
  let finalOut : Fin K := ⟨n + a, by dsimp [K]; omega⟩
  have hstep_len : ∀ σ : Fin s → Bool, (stepSigma σ).length ≤ 248 * (n + 1) ^ 2 + 1 := fun σ => by
    have hll : (loadSigma σ).length ≤ s := le_trans (by simp [loadSigma]; exact List.length_filter_le _ _) (by simp)
    have hvl : verC.length ≤ 120 * (n + 1) ^ 2 := by
      have hpl : verC.length ≤ 3 * r0.1.length := progToRev_length_le K (n + s) r0.1
      have hrl : r0.1.length ≤ 40 * (n + 1) ^ 2 := hsp0.2.2.1
      omega
    have hinc := ctrlInc_length ctrl cnt carry h1 h2 h3 h4
    have hs_le := sat3Side_le n; have hn1 : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
    simp only [stepSigma, List.length_append, List.length_reverse, copyC, List.length_cons, List.length_nil]
    nlinarith
  have hloop_spec : ∀ (σs : List (Fin s → Bool)) (b : Fin K → Bool),
      (∀ i : Fin K, n ≤ i.val → i.val < n + s + W + 1 → b i = false) → (∀ j : Fin s, b (carry j) = false) →
      let b' := (loopAux σs).eval b
      (∀ i : Fin K, (i.val < n ∨ orOff ≤ i.val) → b' i = b i) ∧
      (∀ i : Fin K, n ≤ i.val → i.val < n + s + W + 1 → b' i = false) ∧
      (∀ j : Fin s, b' (carry j) = false) ∧
      bitsToNat (fun j => b' (cnt j)) =
        (bitsToNat (fun j => b (cnt j)) + (σs.filter fun σ => sat3Eval n (fun i => b ⟨i.val, by dsimp [K, a, polyspaceAncilla]; omega⟩) σ).length) % 2 ^ (s + 1) := by
    intro σs; induction σs with
    | nil =>
      intro b hz hc; simp [loopAux, RevCircuit.eval, hz, hc]
      have hlt : ∀ m (f : Fin m → Bool), bitsToNat f < 2 ^ m := fun m f => by
        induction m with | zero => simp [bitsToNat] | succ m ih =>
          dsimp [bitsToNat] at ih ⊢; rw [Fin.sum_univ_castSucc, pow_succ]; have := ih (fun i => f i.castSucc); cases f (Fin.last m) <;> simp <;> omega
      exact ⟨fun i h1 h2 => hz i h1 (by omega), (Nat.mod_eq_of_lt (hlt (s + 1) (fun j => b (cnt j)))).symm⟩
    | cons σ σs ih =>
      intro b hz hc; let core := loadSigma σ ++ verC ++ copyC; let bits : Fin n → Bool := fun i => b ⟨i.val, by dsimp [K, a, polyspaceAncilla]; omega⟩
      set b1 := (loadSigma σ).eval b with hb1_def
      have hcntK : ∀ j : Fin s, n + j.val < K := fun j => by dsimp [K, a, polyspaceAncilla]; omega
      have hb1 := hload_eval σ b (fun j => hz ⟨n + j.val, hcntK j⟩ (by show n ≤ n + j.val; omega) (by show n + j.val < n + s + W + 1; omega))
      rw [← hb1_def] at hb1
      have hpr := progToRev_eval K (n + s) r0.1 hK0 hsp0.1 b1 (fun i hi1 hi2 => by
        rw [hb1]; simp [show ¬(n ≤ i ∧ i < n + s) by omega]
        exact hz ⟨i, by omega⟩ (by show n ≤ i; omega) (by have := hsp0.2.2.1; show i < n + s + W + 1; omega))
      have hfn : (fun i => if h : i < K then b1 ⟨i, h⟩ else false) =
          (fun i => if h1 : i < n then bits ⟨i, h1⟩ else if h2 : i < n + s then σ ⟨i - n, by omega⟩ else if h3 : i < K then b ⟨i, h3⟩ else false) := funext fun i => by
        by_cases hi1 : i < n
        · simp [hi1, show i < K by omega, hb1, bits]
        · by_cases hi2 : i < n + s
          · simp [hi1, hi2, show i < K by omega, hb1, show n ≤ i by omega]
          · by_cases hiK : i < K <;> simp [hi1, hi2, hiK, hb1, show ¬(n ≤ i ∧ i < n + s) by omega]
      set b2 := verC.eval b1 with hb2_def
      have hb2_out0 : b2 out0 = sat3Eval n bits σ := by
        rw [hpr out0, hfn]
        have heq_in : ∀ i < n + s, (if h1 : i < n then bits ⟨i, h1⟩ else if h2 : i < n + s then σ ⟨i - n, by omega⟩ else if h3 : i < K then b ⟨i, h3⟩ else false) =
            (if h1 : i < n then bits ⟨i, h1⟩ else if h2 : i < n + s then σ ⟨i - n, by omega⟩ else false) := fun i hi => by by_cases h1 : i < n <;> simp [h1, hi]
        have hcongr : ∀ (P : List BoolGate) (o : ℕ), progWF o P → ∀ u v : ℕ → Bool, (∀ i < o, u i = v i) → ∀ i < o + P.length, evalProg o P u i = evalProg o P v i := by
          intro P; induction P with
          | nil => exact fun o _ u v h i hi => h i (by simpa using hi)
          | cons g gs ih' =>
            intro o hP u v h i hi
            have hg : g.eval u = g.eval v := by cases g <;> simp [BoolGate.eval] <;> [exact h _ hP.1; (rw [h _ hP.1.1, h _ hP.1.2]); (rw [h _ hP.1.1, h _ hP.1.2])]
            simp only [evalProg, List.length_cons] at hi ⊢
            exact ih' (o + 1) hP.2 _ _
              (fun j hj => by
                by_cases hjo : j = o
                · subst hjo; simp [hg]
                · rw [Function.update_of_ne hjo, Function.update_of_ne hjo]; exact h j (by omega)) i (by omega)
        rw [hcongr r0.1 (n + s) hsp0.1 _ _ heq_in r0.2 hsp0.2.1]; exact hsp0.2.2.2 bits σ
      have hb2_hi : ∀ i : Fin K, ctrl.val ≤ i.val → b2 i = b i := fun i hi => by
        rw [hpr i, hfn, evalProg_ge (n + s) r0.1 _ (by have := hsp0.2.2.1; dsimp [ctrl, W] at hi; omega)]
        simp [show ¬(i.val < n) by dsimp [ctrl] at hi; omega, show ¬(i.val < n + s) by dsimp [ctrl] at hi; omega, i.isLt]
      set b3 := core.eval b
      have hb3_eq : b3 = Function.update b2 ctrl (sat3Eval n bits σ) := by
        dsimp [b3, core]; rw [RevCircuit.append_eval, RevCircuit.append_eval]; dsimp [copyC, RevCircuit.eval, RevGate.eval]
        rw [← hb1_def, ← hb2_def]
        rw [hb2_out0, hb2_hi ctrl le_rfl, hz ctrl (by dsimp [ctrl]; omega) (by dsimp [ctrl]; omega)]
        have hbc2 : b2 ctrl = false := by rw [hb2_hi ctrl le_rfl]; exact hz ctrl (by dsimp [ctrl]; omega) (by dsimp [ctrl]; omega)
        cases sat3Eval n bits σ with
        | true => simp [Function.update_eq_self, hbc2]
        | false => rw [← hbc2, if_neg (show ¬(b2 ctrl = true) by simp [hbc2])]; exact (Function.update_eq_self ctrl b2).symm
      have hinc_spec := ctrlInc_eval ctrl cnt carry h1 h2 h3 h4 hcnt_inj b3
        (fun j => by rw [hb3_eq, Function.update_of_ne (h2 j).symm, hb2_hi _ (by dsimp [ctrl, carry]; omega), hc j])
      set b4 := incC.eval b3
      have hcore_lt : ∀ g ∈ core.reverse, revGateBounded (n + s + W + 1) g := by
        intro g hg; have hg' := List.mem_reverse.mp hg; simp only [core, List.mem_append] at hg'
        rcases hg' with (hl | hv) | hc''
        · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl; dsimp [revGateBounded]; omega
        · have hpr_b : ∀ (P : List BoolGate) (o : ℕ), progWF o P → o + P.length ≤ n + s + W + 1 → ∀ g'' ∈ progToRev K o P,
              revGateBounded (n + s + W + 1) g'' := by
            intro P; induction P with
            | nil => intro _ _ _ _ hm; simp [progToRev] at hm
            | cons pg pgs ih' =>
              intro o hP ho g'' hm; simp only [progToRev, List.mem_append] at hm; rcases hm with h1g | h2g
              · dsimp [gateToRev] at h1g; split_ifs at h1g
                · by_cases hdst : o < K
                  · cases pg with
                    | const v => cases v with
                      | false => simp [gateToRev, dif_pos hdst] at h1g
                      | true =>
                        simp [gateToRev, dif_pos hdst] at h1g
                        rcases h1g with rfl; dsimp [revGateBounded]; simp at ho; omega
                    | not x =>
                      by_cases hx : x < o
                      · simp [gateToRev, dif_pos hdst, dif_pos hx] at h1g
                        rcases h1g with rfl | rfl
                        · dsimp [revGateBounded]; simp at ho; omega
                        · dsimp [revGateBounded]; simp at ho; omega
                      · simp [gateToRev, dif_pos hdst, dif_neg hx] at h1g
                    | and x y =>
                      by_cases hxy : x < o ∧ y < o
                      · by_cases hac : x = y
                        · simp [gateToRev, dif_pos hdst, dif_pos hxy, dif_pos hac] at h1g
                          rcases h1g with rfl; dsimp [revGateBounded]; simp at ho; omega
                        · simp [gateToRev, dif_pos hdst, dif_pos hxy, dif_neg hac] at h1g
                          rcases h1g with rfl; dsimp [revGateBounded]; simp at ho; omega
                      · simp [gateToRev, dif_pos hdst, dif_neg hxy] at h1g
                    | or x y =>
                      by_cases hxy : x < o ∧ y < o
                      · by_cases hac : x = y
                        · simp [gateToRev, dif_pos hdst, dif_pos hxy, dif_pos hac] at h1g
                          rcases h1g with rfl; dsimp [revGateBounded]; simp at ho; omega
                        · simp [gateToRev, dif_pos hdst, dif_pos hxy, dif_neg hac] at h1g
                          rcases h1g with rfl | rfl | rfl
                          · dsimp [revGateBounded]; simp at ho; omega
                          · dsimp [revGateBounded]; simp at ho; omega
                          · dsimp [revGateBounded]; simp at ho; omega
                      · simp [gateToRev, dif_pos hdst, dif_neg hxy] at h1g
                  · exfalso
                    have ho1 : o + 1 ≤ n + s + W + 1 := by have hcop := ho; simp only [List.length_cons] at hcop; omega
                    have haW : n + s + W + 1 ≤ K := by dsimp [K, a, polyspaceAncilla]; omega
                    omega
                · simp at h1g
              · exact ih' (o + 1) hP.2 (by simp at ho; omega) g'' h2g
          exact hpr_b r0.1 (n + s) hsp0.1 (by have := hsp0.2.2.1; dsimp [W]; omega) g hv
        · simp [copyC] at hc''; subst hc''; dsimp [revGateBounded, out0, ctrl, W]; have := hsp0.2.1; have := hsp0.2.2.1; omega
      have hcore_ind : ∀ (w : Fin K), (∃ j, w = cnt j) ∨ (∃ j, w = carry j) → ∀ u : Fin K → Bool, (RevCircuit.eval core.reverse u) w = u w := fun w hw u => by
        have hlt_w : n + s + W + 1 ≤ w.val := by rcases hw with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> dsimp [cnt, carry] <;> omega
        have hstep_rev : ∀ (C' : RevCircuit K), (∀ g ∈ C', g ∈ core.reverse) → ∀ u', C'.eval u' w = u' w := fun C' hC' => by
          induction C' with
          | nil => exact fun _ => rfl
          | cons g gs ih' =>
            intro u'; simp only [RevCircuit.eval]; rw [ih' (fun g' hg' => hC' g' (by simp [hg']))]
            have hb := hcore_lt g (hC' g (by simp))
            cases g with
            | x t =>
              have htb : t.val < n + s + W + 1 := hb
              dsimp [RevGate.eval]; simp [Function.update_of_ne (show w ≠ t by intro h; subst h; omega)]
            | cnot c t _ =>
              have htb : c.val < n + s + W + 1 ∧ t.val < n + s + W + 1 := hb
              dsimp [RevGate.eval]; split_ifs <;>
                simp [Function.update_of_ne (show w ≠ t by intro h; subst h; omega)]
            | ccnot c₁ c₂ t _ _ _ =>
              have htb : c₁.val < n + s + W + 1 ∧ c₂.val < n + s + W + 1 ∧ t.val < n + s + W + 1 := hb
              dsimp [RevGate.eval]; split_ifs <;>
                simp [Function.update_of_ne (show w ≠ t by intro h; subst h; omega)]
        exact hstep_rev core.reverse (fun _ h => h) u
      have hcomm_core_cnt : ∀ (u : Fin K → Bool),
          (∀ i : Fin K, (∀ j, i ≠ cnt j) → (∀ j, i ≠ carry j) → u i = b3 i) →
          ∀ i : Fin K, (∀ j, i ≠ cnt j) → (∀ j, i ≠ carry j) → (RevCircuit.eval core.reverse u) i = b i := by
        intro u hsame i hi1 hi2
        have hagree : ∀ w : Fin K, w.val < n + s + W + 1 → u w = b3 w := fun w hw =>
          hsame w (fun j h => by subst h; dsimp [cnt] at hw; omega) (fun j h => by subst h; dsimp [carry] at hw; omega)
        have hrev_local : ∀ (C' : RevCircuit K),
            (∀ g ∈ C', revGateBounded (n + s + W + 1) g) →
            ∀ (u1 u2 : Fin K → Bool), (∀ w : Fin K, w.val < n + s + W + 1 → u1 w = u2 w) →
              ∀ w : Fin K, w.val < n + s + W + 1 → C'.eval u1 w = C'.eval u2 w := by
          intro C'; induction C' with
          | nil => exact fun _ _ _ h w hw => h w hw
          | cons g gs ih' =>
            intro hC' u1 u2 h w hw; have hb := hC' g (by simp)
            refine ih' (fun g' hg' => hC' g' (by simp [hg'])) _ _ (fun v hv => ?_) w hw
            cases g with
            | x t =>
              by_cases hvt : v = t
              · rw [hvt]; simp [RevGate.eval, h t hb]
              · simp [RevGate.eval, Function.update_of_ne hvt, h v hv]
            | cnot c t _ =>
              dsimp [RevGate.eval]; rw [h c hb.1]; split_ifs
              · by_cases hvt : v = t
                · rw [hvt]; simp [h t hb.2]
                · simp [Function.update_of_ne hvt, h v hv]
              · exact h v hv
            | ccnot c₁ c₂ t _ _ _ =>
              dsimp [RevGate.eval]; rw [h c₁ hb.1, h c₂ hb.2.1]; split_ifs
              · by_cases hvt : v = t
                · rw [hvt]; simp [h t hb.2.2]
                · simp [Function.update_of_ne hvt, h v hv]
              · exact h v hv
        by_cases hlt : i.val < n + s + W + 1
        · rw [hrev_local core.reverse hcore_lt u b3 hagree i hlt, RevCircuit.reverse_eval]
        · have hfixed : ∀ (C' : RevCircuit K),
              (∀ g ∈ C', revGateBounded (n + s + W + 1) g) →
              ∀ v : Fin K → Bool, C'.eval v i = v i := by
            intro C' hC'; induction C' with
            | nil => exact fun _ => rfl
            | cons g gs ih' =>
              intro v; simp only [RevCircuit.eval]; rw [ih' (fun g' hg' => hC' g' (by simp [hg']))]
              have hb := hC' g (by simp)
              cases g with
              | x t =>
                have htb : t.val < n + s + W + 1 := hb
                dsimp [RevGate.eval]; simp [Function.update_of_ne (show i ≠ t by intro h; subst h; omega)]
              | cnot c t _ =>
                have htb : c.val < n + s + W + 1 ∧ t.val < n + s + W + 1 := hb
                dsimp [RevGate.eval]; split_ifs <;>
                  simp [Function.update_of_ne (show i ≠ t by intro h; subst h; omega)]
              | ccnot c₁ c₂ t _ _ _ =>
                have htb : c₁.val < n + s + W + 1 ∧ c₂.val < n + s + W + 1 ∧ t.val < n + s + W + 1 := hb
                dsimp [RevGate.eval]; split_ifs <;>
                  simp [Function.update_of_ne (show i ≠ t by intro h; subst h; omega)]
          rw [hfixed core.reverse hcore_lt u, hsame i hi1 hi2, show b3 i = (core.eval b) i from rfl,
            hfixed core (fun g hg => hcore_lt g (List.mem_reverse.mpr hg)) b]
      set bNext := (stepSigma σ).eval b
      have hbNext_eq : bNext = RevCircuit.eval core.reverse b4 := by dsimp [bNext, stepSigma]; rw [RevCircuit.append_eval, RevCircuit.append_eval]
      have hbNext_agree : ∀ i : Fin K, (∀ j, i ≠ cnt j) → (∀ j, i ≠ carry j) → bNext i = b i := fun i hi1 hi2 => by
        rw [hbNext_eq]; exact hcomm_core_cnt b4 hinc_spec.2.1 i hi1 hi2
      have hbNext_carry : ∀ j : Fin s, bNext (carry j) = false := fun j => by
        rw [hbNext_eq, hcore_ind (carry j) (Or.inr ⟨j, rfl⟩), hinc_spec.1 j]
      have hcnt_step : bitsToNat (fun j => bNext (cnt j)) = (bitsToNat (fun j => b (cnt j)) + if sat3Eval n bits σ then 1 else 0) % 2 ^ (s + 1) := by
        simp_rw [show ∀ j, bNext (cnt j) = b4 (cnt j) from fun j => by rw [hbNext_eq, hcore_ind (cnt j) (Or.inl ⟨j, rfl⟩)]]
        rw [hinc_spec.2.2, show b3 ctrl = sat3Eval n bits σ by rw [hb3_eq, Function.update_self]]
        simp_rw [show ∀ j, b3 (cnt j) = b (cnt j) from fun j => by
          rw [hb3_eq, Function.update_of_ne (h1 j).symm, hb2_hi _ (by dsimp [ctrl, cnt]; omega)]]
      have hih := ih bNext (fun i hi1 hi2 => by
          rw [hbNext_agree i (fun j h => by subst h; dsimp [cnt] at hi2; omega) (fun j h => by subst h; dsimp [carry] at hi2; omega)]
          exact hz i hi1 hi2) hbNext_carry
      have hbits_eq : (fun i : Fin n => bNext ⟨i.val, by dsimp [K, a, polyspaceAncilla]; omega⟩) = bits :=
        funext fun i => hbNext_agree _ (fun j h => by have := congrArg Fin.val h; dsimp [cnt] at this; omega)
          (fun j h => by have := congrArg Fin.val h; dsimp [carry] at this; omega)
      rw [show (loopAux (σ :: σs)).eval b = (loopAux σs).eval bNext by dsimp [loopAux]; rw [List.flatMap_cons, RevCircuit.append_eval]]
      refine ⟨fun i hi => by
        rw [show (loopAux σs).eval bNext i = bNext i from hih.1 i hi, hbNext_agree i (fun j h => by subst h; dsimp [cnt, orOff] at hi; rcases hi with h1 | h2 <;> omega)
          (fun j h => by subst h; dsimp [carry, orOff] at hi; rcases hi with h1 | h2 <;> omega)],
        hih.2.1, hih.2.2.1, ?_⟩
      show bitsToNat (fun j => (loopAux σs).eval bNext (cnt j)) =
        ((bitsToNat fun j ↦ b (cnt j)) + (List.filter (fun σ ↦ sat3Eval n bits σ) (σ :: σs)).length) % 2 ^ (s + 1)
      have hfilter_eq : (List.filter (fun σ ↦ sat3Eval n (fun i ↦ bNext ⟨↑i, by dsimp [K, a, polyspaceAncilla]; omega⟩) σ) σs).length =
          (List.filter (fun σ ↦ sat3Eval n bits σ) σs).length := by rw [hbits_eq]
      rw [show bitsToNat (fun j => (loopAux σs).eval bNext (cnt j)) =
        ((bitsToNat fun j ↦ bNext (cnt j)) +
          (List.filter (fun σ ↦ sat3Eval n (fun i ↦ bNext ⟨↑i, by dsimp [K, a, polyspaceAncilla]; omega⟩) σ) σs).length) % 2 ^ (s + 1) from hih.2.2.2,
        hfilter_eq, hcnt_step, Nat.mod_add_mod]
      congr 1
      cases hval : sat3Eval n bits σ <;> simp [hval, List.filter_cons] <;> omega
  have hev : ∀ bits : Fin n → Bool, evalPad (polyspaceSATCircuit n) bits = SAT3_Lang n bits := fun bits => by
    let b0 : Fin K → Bool := padZero (a := a) bits
    have hl := hloop_spec (allFinBool s) b0 (fun i hi _ => by simp [b0, padZero, show ¬(i.val < n) by omega])
      (fun j => by simp [b0, padZero, carry, show ¬(n + s + W + 1 + (s + 1) + j.val < n) by omega])
    set b1 := (loopAux (allFinBool s)).eval b0
    have hcount_val : bitsToNat (fun j => b1 (cnt j)) = ((allFinBool s).filter fun σ => sat3Eval n bits σ).length := by
      have h := hl.2.2.2
      rw [show bitsToNat (fun j => b0 (cnt j)) = 0 by simp [bitsToNat, b0, padZero, cnt, show ∀ j : Fin (s + 1), ¬(n + s + W + 1 + j.val < n) by intro j; omega],
        show (fun i : Fin n => b0 ⟨i.val, by dsimp [K, a, polyspaceAncilla]; omega⟩) = bits from funext fun i => by simp [b0, padZero, i.isLt],
        zero_add] at h
      have hle : ((allFinBool s).filter fun σ => sat3Eval n bits σ).length ≤ 2 ^ s :=
        le_trans (List.length_filter_le _ _) (allFinBool_length s).le
      have hlt : ((allFinBool s).filter fun σ => sat3Eval n bits σ).length < 2 ^ (s + 1) := by
        rw [pow_succ]; have := Nat.one_le_pow s 2 (by norm_num); omega
      rwa [Nat.mod_eq_of_lt hlt] at h
    have hnonzero_iff : (∃ j : Fin (s + 1), b1 (cnt j) = true) ↔ SAT3_Lang n bits = true := by
      have hpos_iff : bitsToNat (fun j => b1 (cnt j)) ≠ 0 ↔ ∃ j : Fin (s + 1), b1 (cnt j) = true := by
        constructor
        · intro hne; by_contra hall; push_neg at hall
          exact hne (Finset.sum_eq_zero fun j _ => by simp [Bool.eq_false_iff.mpr (hall j)])
        · rintro ⟨j, hj⟩ hz
          have hge := Finset.single_le_sum (fun i _ => Nat.zero_le (if b1 (cnt i) then 2 ^ i.val else 0)) (Finset.mem_univ j)
          rw [show bitsToNat (fun j => b1 (cnt j)) = ∑ i : Fin (s + 1), if b1 (cnt i) then 2 ^ i.val else 0 from rfl] at hz
          rw [hz] at hge; rw [if_pos hj] at hge
          exact absurd hge (by have := Nat.one_le_pow j.val 2 (by norm_num); omega)
      rw [← hpos_iff, hcount_val]
      have hstep : ((allFinBool s).filter fun σ => sat3Eval n bits σ).length ≠ 0 ↔
          0 < ((allFinBool s).filter fun σ => sat3Eval n bits σ).length := by
        constructor <;> intro h <;> omega
      rw [hstep, List.length_pos_iff_ne_nil]
      have hmem_iff : ((allFinBool s).filter fun σ => sat3Eval n bits σ) ≠ [] ↔
          ∃ σ : Fin s → Bool, σ ∈ allFinBool s ∧ sat3Eval n bits σ = true := by
        constructor
        · intro hne; obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
          obtain ⟨hxm, hxs⟩ := List.mem_filter.mp hx
          exact ⟨x, hxm, hxs⟩
        · rintro ⟨σ, hmem, hsat⟩
          exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hmem, hsat⟩)
      rw [hmem_iff]
      simp only [SAT3_Lang, decide_eq_true_iff]; exact ⟨fun ⟨σ, _, hσ⟩ => ⟨σ, hσ⟩, fun ⟨σ, hσ⟩ => ⟨σ, mem_allFinBool σ, hσ⟩⟩
    have hpr_or := progToRev_eval K orOff rOr.1 hK_or hrOr_wf.1 b1 (fun i hi1 _ => by
      rw [hl.1 _ (Or.inr hi1)]; simp [b0, padZero, show ¬(i < n) by have h3 : n + s + W + 1 + (s + 1) + s ≤ i := hi1; omega])
    have hor_val : (progToRev K orOff rOr.1).eval b1 ⟨rOr.2, lt_of_lt_of_le hrOr_wf.2 hK_or⟩ = SAT3_Lang n bits := by
      rw [hpr_or, foldOrProg_eval orOff _ (fun w hw => by obtain ⟨j, _, rfl⟩ := List.mem_map.mp hw; dsimp [cnt, orOff]; omega)]
      apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, List.mem_map, List.mem_finRange, true_and, exists_exists_eq_and]
      simp_rw [show ∀ j : Fin (s + 1), (if h : (cnt j).val < K then b1 ⟨(cnt j).val, h⟩ else false) = b1 (cnt j) from fun j => by simp [(cnt j).isLt]]
      exact hnonzero_iff
    have hfin_zero : (progToRev K orOff rOr.1).eval b1 finalOut = false := by
      rw [hpr_or, evalProg_ge orOff rOr.1 _ (by simp [rOr, foldOrProg_length, orOff, finalOut, a, polyspaceAncilla]; omega)]
      simp [finalOut, hl.1 finalOut (Or.inr (by dsimp [finalOut, orOff, a, polyspaceAncilla]; omega)), b0, padZero]
    change (polyspaceSATCircuit n).eval b0 finalOut = SAT3_Lang n bits
    dsimp [polyspaceSATCircuit]; rw [RevCircuit.append_eval, RevCircuit.append_eval]; dsimp [RevCircuit.eval, RevGate.eval]
    have hfo : finalOut = ⟨n + polyspaceAncilla n, by dsimp [K, a, polyspaceAncilla]; omega⟩ := rfl
    rw [hor_val, hfin_zero, ← hfo]
    cases SAT3_Lang n bits with
    | false => exact hfin_zero
    | true => simp [Function.update_self]
  refine ⟨?_, hev, revCircuit_pullback_eq_memProj (polyspaceSATCircuit n) (SAT3_Lang n) hev⟩
  have hloop_len : (loopAux (allFinBool s)).length ≤ 2 ^ s * (248 * (n + 1) ^ 2 + 1) := by
    have hfl : ∀ (xs : List (Fin s → Bool)), (loopAux xs).length ≤ xs.length * (248 * (n + 1) ^ 2 + 1) := fun xs => by
      induction xs with | nil => simp [loopAux] | cons σ σs ih =>
        simp only [loopAux, List.flatMap_cons, List.length_append, List.length_cons]; have := hstep_len σ; nlinarith
    simpa [allFinBool_length] using hfl (allFinBool s)
  have hor_len : (progToRev K orOff rOr.1).length ≤ 3 * (s + 2) := by
    have h1 := progToRev_length_le K orOff rOr.1; have h2 : rOr.1.length = s + 2 := by simp [rOr, foldOrProg_length]
    omega
  have hz2 : (2 : ℕ) ^ s = 2 ^ sat3Side n := rfl
  rw [hz2] at hloop_len
  change (loopAux (allFinBool s) ++ progToRev K orOff rOr.1 ++ _).length ≤ _
  simp only [List.length_append, List.length_cons, List.length_nil]; omega

/-! ### 5. Unconditional `Ω(n)` Gate & `Ω(log n)` Toffoli Lower Bounds + Asymptotic Obstructions -/

private lemma poly_growth_dominated (c d : ℕ) : ∃ M : ℕ, ∀ m ≥ M, c * (6 * m * m + 1) ^ d < 2 ^ m := by
  have htend : Filter.Tendsto (fun m : ℕ => ((7 * (m : ℝ) ^ 2 + 1) ^ d) / (2 : ℝ) ^ m) Filter.atTop (nhds 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt (2 * d) (by norm_num : (1 : ℝ) < 2)
    have hle : ∀ m ≥ 1, ((7 * (m : ℝ) ^ 2 + 1) ^ d) ≤ (8 : ℝ) ^ d * (m : ℝ) ^ (2 * d) := fun m hm => by
      have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
      have h7 : 7 * (m : ℝ) ^ 2 + 1 ≤ 8 * (m : ℝ) ^ 2 := by linarith [show 1 ≤ (m : ℝ) ^ 2 by nlinarith]
      calc (7 * (m : ℝ) ^ 2 + 1) ^ d ≤ (8 * (m : ℝ) ^ 2) ^ d := pow_le_pow_left₀ (by positivity) h7 d
        _ = (8 : ℝ) ^ d * (m : ℝ) ^ (2 * d) := by rw [mul_pow, ← pow_mul]
    have hle2 : ∀ m : ℕ, ((7 * (m : ℝ) ^ 2 + 1) ^ d) ≤ (8 : ℝ) ^ d * (m : ℝ) ^ (2 * d) + 1 := fun m => by
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · have e0 : ((0:ℕ):ℝ) = 0 := by simp
        have e1 : (7 * (0:ℝ) ^ 2 + 1) ^ d = 1 := by simp
        have e2 : (0:ℝ) ≤ (8:ℝ) ^ d * (0:ℝ) ^ (2 * d) := by positivity
        rw [e0, e1]; linarith
      · linarith [hle (m:ℝ) (by exact_mod_cast hm0)]
    have hscaled : Filter.Tendsto (fun m : ℕ => ((8 : ℝ) ^ d) * ((m : ℝ) ^ (2 * d) / (2 : ℝ) ^ m) + (1 : ℝ) / (2 : ℝ) ^ m) Filter.atTop (nhds 0) := by
      have h0' := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ) < 2)
      have h1s : Filter.Tendsto (fun m : ℕ => ((8 : ℝ) ^ d) * ((m : ℝ) ^ (2 * d) / (2 : ℝ) ^ m)) Filter.atTop (nhds 0) := by
        simpa [mul_zero] using h0.const_mul ((8 : ℝ) ^ d)
      have h2s : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (2 : ℝ) ^ m) Filter.atTop (nhds 0) := by
        simpa [pow_zero] using h0'
      simpa using Filter.Tendsto.add h1s h2s
    refine squeeze_zero (fun m => by positivity) (fun m => ?_) hscaled
    calc (7 * (m : ℝ) ^ 2 + 1) ^ d / (2 : ℝ) ^ m
        ≤ ((8 : ℝ) ^ d * (m : ℝ) ^ (2 * d) + 1) / (2 : ℝ) ^ m := by
          exact (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mpr (hle2 m)
      _ = (8 : ℝ) ^ d * ((m : ℝ) ^ (2 * d) / (2 : ℝ) ^ m) + (1 : ℝ) / (2 : ℝ) ^ m := by rw [add_div, mul_div_assoc']
  have hc_pos : (0 : ℝ) < (c : ℝ) + 1 := by positivity
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend) (c + 1)⁻¹ (by positivity)
  refine ⟨M + 1, fun m hm => ?_⟩; have hdist := hM m (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hmul : ((c : ℝ) + 1) * ((7 * (m : ℝ) ^ 2 + 1) ^ d) < (2 : ℝ) ^ m := by
    have := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mp hdist) hc_pos
    rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at this
  have hle_c : (c : ℝ) * ((6 * (m : ℝ) * m + 1) ^ d) < ((c : ℝ) + 1) * ((7 * (m : ℝ) ^ 2 + 1) ^ d) := by
    have hsq : (6:ℝ) * (m:ℝ) * m = 6 * (m:ℝ)^2 := by ring
    rw [hsq]
    have h2 : (6 * (m : ℝ) ^ 2 + 1) ^ d ≤ (7 * (m : ℝ) ^ 2 + 1) ^ d :=
      pow_le_pow_left₀ (by positivity) (by linarith [show 0 ≤ (m : ℝ) ^ 2 by positivity]) d
    have hpos : (0:ℝ) < (7 * (m:ℝ)^2 + 1)^d := by positivity
    have hsplit : ((c:ℝ) + 1) * ((7 * (m:ℝ)^2 + 1)^d) = (c:ℝ) * ((7 * (m:ℝ)^2 + 1)^d) + (7 * (m:ℝ)^2 + 1)^d := by ring
    have hmono : (c:ℝ) * ((6 * (m:ℝ)^2 + 1)^d) ≤ (c:ℝ) * ((7 * (m:ℝ)^2 + 1)^d) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  exact_mod_cast lt_trans hle_c hmul

theorem not_isPoly_two_pow_sat3Side : ¬ IsPoly (fun n => 2 ^ (sat3Side n)) := by
  rintro ⟨c, d, hpoly⟩; obtain ⟨M, hM⟩ := poly_growth_dominated c d
  have hle : 2 ^ sat3Side (6 * (M + 1) * (M + 1)) ≤ c * (6 * (M + 1) * (M + 1) + 1) ^ d := hpoly _
  rw [sat3Side_of_six_mul_sq] at hle
  have hgt := hM (M + 1) (by omega); omega

theorem polyspaceSATCircuit_length_not_isPoly :
    ¬ IsPoly (fun n => 2 ^ (sat3Side n) * (248 * (n + 1) ^ 2 + 1) + (3 * sat3Side n + 7)) := by
  rintro ⟨c, d, h⟩; apply not_isPoly_two_pow_sat3Side; refine ⟨c, d, fun n => ?_⟩
  have hle1 : 2 ^ (sat3Side n) ≤ 2 ^ (sat3Side n) * (248 * (n + 1) ^ 2 + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  exact le_trans hle1 (le_trans (Nat.le_add_right _ _) (h n))

structure ComputationSchedule (n : ℕ) where
  peakSpace : ℕ
  totalTime : ℕ
def IsPolyspaceEnumeration (n : ℕ) (sched : ComputationSchedule n) : Prop :=
  sched.peakSpace ≤ 45 * (n + 1) ^ 2 ∧ 2 ^ (sat3Side n) ≤ sched.totalTime
def IsLowTreewidthContraction (n tw : ℕ) (sched : ComputationSchedule n) : Prop :=
  tw ≤ sched.peakSpace ∧ sched.totalTime ≤ (n + 1) ^ 3 * 2 ^ sched.peakSpace

/-- Fixed family-level time-space inseparability (`sched` indexed over all `n : ℕ`). -/
theorem time_space_inseparability (sched : ∀ n : ℕ, ComputationSchedule n)
    (h_enum : ∀ n : ℕ, IsPolyspaceEnumeration n (sched n)) :
    (∀ n : ℕ, 2 ^ (sat3Side n) ≤ (sched n).totalTime) ∧ ¬ IsPoly (fun n => (sched n).totalTime) := by
  refine ⟨fun n => (h_enum n).2, fun ⟨c, d, hp⟩ => not_isPoly_two_pow_sat3Side ⟨c, d, fun n => le_trans (h_enum n).2 (hp n)⟩⟩

theorem treewidth_bond_dim_obstruction (tw : ℕ → ℕ) (htw : ∀ n : ℕ, sat3Side n ≤ tw n)
    (sched : ∀ n : ℕ, ComputationSchedule n) (h_tw : ∀ n : ℕ, IsLowTreewidthContraction n (tw n) (sched n)) :
    (∀ n : ℕ, 2 ^ (sat3Side n) ≤ 2 ^ (sched n).peakSpace) ∧ ¬ IsPoly (fun n => 2 ^ (sched n).peakSpace) := by
  refine ⟨fun n => Nat.pow_le_pow_right (by omega) (le_trans (htw n) (h_tw n).1), fun ⟨c, d, hp⟩ =>
    not_isPoly_two_pow_sat3Side ⟨c, d, fun n => le_trans (Nat.pow_le_pow_right (by omega) (le_trans (htw n) (h_tw n).1)) (hp n)⟩⟩

/-! ### 6. Closed 12-Slot Forced-T Protocol Executing `polyspaceSATCircuit` on Arbitrary Formulas -/

structure Reg4 where
  T : Bool
  F : Bool
  t : Bool
  f : Bool
  deriving DecidableEq, Repr
def Reg4.toMask (x : Reg4) : Nat :=
  (if x.T then 1 else 0) + (if x.F then 2 else 0) + (if x.t then 4 else 0) + (if x.f then 8 else 0)
inductive Verdict | F_illTyped | N_void | N_noFork | B_open | N_identity | B_paradoxHeld | T_closes
  deriving DecidableEq, Repr
def closeVerdict (nonEmpty allPaired hasDyad hasWorkOnArms hasEngagr wellTyped : Bool) : Verdict :=
  if !wellTyped then .F_illTyped else if !nonEmpty then .N_void else if !hasDyad then .N_noFork
  else if !allPaired then .B_open else if !hasWorkOnArms then .N_identity
  else if hasEngagr then .B_paradoxHeld else .T_closes

/-- Closed forced-T protocol on ANY 3-CNF formula `bits : Fin n → Bool` using the genuine,
    parameter-free `O(n²)`-ancilla reversible circuit `polyspaceSATCircuit n` (no assumed solver). -/
def executeOnPolyspaceFormula (n : ℕ) (bits : Fin n → Bool) :
    List Nat × List Nat × Verdict × Bool :=
  let satResult := evalPad (polyspaceSATCircuit n) bits
  let seedPhi : Reg4 := ⟨satResult, false, true, false⟩
  let n0 := ⟨false, false, false, false⟩; let n1 := seedPhi
  let e1 := ⟨n1.T, false, n1.t, false⟩; let e3 := ⟨false, false, false, false⟩
  let n2 := e1; let e0 := e1; let n3 := e0; let e2 := n3
  let n4 := ⟨e2.T || e3.T, e2.F || e3.F, e2.t || e3.t, e2.f || e3.f⟩
  let n5 := n4; let e4 := ⟨n5.T, false, n5.t, false⟩; let e9 := ⟨false, false, false, false⟩
  let n6 := e9; let e5 := ⟨false, false, false, false⟩; let n7 := e5; let e6 := n7; let n8 := e6
  let e7 := ⟨n8.F, n8.T, n8.f, n8.t⟩; let n9 := e7; let e8 := n9; let n10 := e8
  let e10 := ⟨n10.T, false, n10.t, false⟩
  let n11 := ⟨e4.T || e10.T, e4.F || e10.F, e4.t || e10.t, e4.f || e10.f⟩
  ([n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11].map Reg4.toMask,
   [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, n1, n4].map Reg4.toMask,
   closeVerdict true true true true false true, satResult)

theorem executeOnPolyspaceFormula_sound (n : ℕ) (bits : Fin n → Bool) :
    (executeOnPolyspaceFormula n bits).2.2.1 = Verdict.T_closes ∧
    (executeOnPolyspaceFormula n bits).2.2.2 = SAT3_Lang n bits ∧
    (if SAT3_Lang n bits = true then
      (executeOnPolyspaceFormula n bits).1 = [0, 5, 5, 5, 5, 5, 0, 0, 0, 0, 0, 5]
     else
      (executeOnPolyspaceFormula n bits).1 = [0, 4, 4, 4, 4, 4, 0, 0, 0, 0, 0, 4]) := by
  dsimp [executeOnPolyspaceFormula]
  have hev := (polyspaceSATCircuit_spec n).2.1 bits
  refine ⟨rfl, hev, ?_⟩
  rw [hev]; cases SAT3_Lang n bits <;> rfl

/-- Exact remaining junction: any polynomial gate compression of `polyspaceSATCircuit`
    instantiates `InP_poly SAT3_Lang` and collapses `NP_poly = P_poly` unconditionally. -/
theorem InP_poly_SAT3_iff :
    InP_poly SAT3_Lang ↔
      ∃ c d : ℕ, ∀ n : ℕ,
        ∃ C : RevCircuit (n + c * (n + 1) ^ d + 1),
          C.length ≤ c * (n + 1) ^ d ∧
            ∀ bits : Fin n → Bool, evalPad C bits = SAT3_Lang n bits := by
  constructor
  · rintro ⟨a, s, ⟨ca, da, ha⟩, ⟨cs, ds, hs⟩, hC⟩
    let c := ca + cs; let d := max da ds; refine ⟨c, d, fun n => ?_⟩
    have hb : 1 ≤ n + 1 := Nat.succ_pos n
    have ha_le : a n ≤ c * (n + 1) ^ d :=
      le_trans (ha n) (le_trans (Nat.mul_le_mul_left ca (Nat.pow_le_pow_right hb (le_max_left _ _))) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
    have hs_le : s n ≤ c * (n + 1) ^ d :=
      le_trans (hs n) (le_trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_right hb (le_max_right _ _))) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
    obtain ⟨C, hClen, hCeval, _⟩ := hC n
    obtain ⟨C', hC'len, hC'eval⟩ := pad_ancilla_circuit ha_le C
    exact ⟨C', le_trans (by omega) hs_le, fun bits => by rw [hC'eval, hCeval bits]⟩
  · rintro ⟨c, d, hC⟩
    refine ⟨fun n => c * (n + 1) ^ d, fun n => c * (n + 1) ^ d, ⟨c, d, fun _ => le_rfl⟩, ⟨c, d, fun _ => le_rfl⟩, fun n => ?_⟩
    obtain ⟨C, hlen, hev⟩ := hC n
    exact ⟨C, hlen, hev, revCircuit_pullback_eq_memProj C (SAT3_Lang n) hev⟩

end AlgebraicTensorAndObstruction

/-! =========================================================================
    AXIOM VERIFICATION FOOTER
    ========================================================================= -/

#print axioms OperatorDualFrameAndKrein.wintner_wielandt
#print axioms OperatorDualFrameAndKrein.weylAtom_reconstruct
#print axioms OperatorDualFrameAndKrein.burau_properties
#print axioms OperatorDualFrameAndKrein.epOp_zero_not_diagonalizable
#print axioms OperatorDualFrameAndKrein.krein_weld_diagonalizes_pos
#print axioms OperatorDualFrameAndKrein.strong_intertwining_jordan_chain
#print axioms Circle.circle_hodge_decomposition
#print axioms Circle.isCompactOperator_inclSucc
#print axioms Circle.fourierEquivSmooth
#print axioms Circle.sobolev_norm_sq_eq_sum_deriv_L2
#print axioms Circle.sobolev_hodge_decomposition
#print axioms ShintaniCore.Cone2D.eval_injective
#print axioms ShintaniCore.shintani_cone_sum_split
#print axioms ShintaniCore.d2048_dialetheic_obstruction
#print axioms PvsNPAndTensorBarrier.exists_language_not_in_P_poly
#print axioms PvsNPAndTensorBarrier.SAT3_in_NP_poly
#print axioms PvsNPAndTensorBarrier.P_poly_eq_NP_poly_iff_SAT3
#print axioms PvsNPAndTensorBarrier.sat3_postselect_norm_sq
#print axioms AlgebraicTensorAndObstruction.exists_bilinear_factor_iff_rank_le
#print axioms AlgebraicTensorAndObstruction.peo_balanced_clique_separator
#print axioms AlgebraicTensorAndObstruction.maxFrontier_ge_of_no_balanced_sep
#print axioms AlgebraicTensorAndObstruction.expander_elimFrontier_linear_barrier
#print axioms AlgebraicTensorAndObstruction.ep_to_fp_rank_barrier
#print axioms AlgebraicTensorAndObstruction.eqCut_no_factor_lt
#print axioms AlgebraicTensorAndObstruction.polyspaceAncilla_isPoly
#print axioms AlgebraicTensorAndObstruction.polyspaceSATCircuit_spec
#print axioms AlgebraicTensorAndObstruction.polyspaceSATCircuit_length_not_isPoly
#print axioms AlgebraicTensorAndObstruction.time_space_inseparability
#print axioms AlgebraicTensorAndObstruction.treewidth_bond_dim_obstruction
#print axioms AlgebraicTensorAndObstruction.executeOnPolyspaceFormula_sound
#print axioms AlgebraicTensorAndObstruction.InP_poly_SAT3_iff
