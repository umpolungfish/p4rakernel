import Imscribing.Registers.PlasmaInclosure
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace Imscribing.PlasmaHolonomic

open PlasmaShtuka

/-!
  Augmentation of `PlasmaInclosure` (PlasmaShtuka: Powerset, PlasmaAlgebra, NerveSimplex,
  Horn, segal_weak_kan_horn_filling).

  The Belnap wire lives on `Powerset 2` (one T coordinate, one F coordinate).  The
  5-stage collapse walk concatenates a wire walk on `Powerset n` with the stage walk on
  `Powerset 4` into a single monotone walk on `Powerset (n + 4)`, so the Segal weak
  Kan horn-filling theorem applies on the nose.
-/

/-! ### 6. Belnap Wire Frobenius Split-Fuse & Atomic Sheaf Cover (`Both = 11`) -/

/-- The T wire mask: coordinate `0`. -/
def maskWireT {n : Nat} [NeZero n] : Powerset n := fun j => decide (j.val = 0)

/-- The F wire mask: coordinate `1`. -/
def maskWireF {n : Nat} (_hn : 2 ≤ n) : Powerset n := fun j => decide (j.val = 1)

def wireDeltaT {n : Nat} [NeZero n] (w : Powerset n) : Powerset n :=
  Powerset.inter w (maskWireT (n := n))

def wireDeltaF {n : Nat} (hn : 2 ≤ n) (w : Powerset n) : Powerset n :=
  Powerset.inter w (maskWireF hn)

private theorem powerset2_ext {p q : Powerset 2} (h0 : p (0 : Fin 2) = q (0 : Fin 2))
    (h1 : p (1 : Fin 2) = q (1 : Fin 2)) : p = q := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

theorem wireDelta_symmDiff_eq (w : Powerset 2) :
    Powerset.symmDiff (wireDeltaT w) (wireDeltaF (by omega) w) = w := by
  funext i
  dsimp only [Powerset.symmDiff, wireDeltaT, wireDeltaF, Powerset.inter, maskWireT,
    maskWireF]
  obtain ⟨iv, hiv⟩ := i
  have hv : iv = 0 ∨ iv = 1 := by omega
  rcases hv with rfl | rfl
  · cases w ⟨0, hiv⟩ <;> simp
  · cases w ⟨1, hiv⟩ <;> simp

theorem wireDelta_union_eq (w : Powerset 2) :
    Powerset.union (wireDeltaT w) (wireDeltaF (by omega) w) = w := by
  funext i
  dsimp only [Powerset.union, wireDeltaT, wireDeltaF, Powerset.inter, maskWireT,
    maskWireF]
  obtain ⟨iv, hiv⟩ := i
  have hv : iv = 0 ∨ iv = 1 := by omega
  rcases hv with rfl | rfl
  · cases w ⟨0, hiv⟩ <;> simp
  · cases w ⟨1, hiv⟩ <;> simp

private theorem bne_bne_cancel {a b : Bool} (h : (a != (a != b)) = true) : b = true := by
  cases a <;> cases b <;> simp_all

theorem wire_frobenius_singleton (w z : Powerset 2) :
    z ∈ₚ PlasmaAlgebra.hadd (wireDeltaT w) (wireDeltaF (by omega) w) ↔ z = w := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [wireDelta_symmDiff_eq] at h1
    rw [wireDelta_union_eq] at h2
    funext i
    cases hwi : w i with
    | true => exact h1 i hwi
    | false =>
      exact Bool.of_not_eq_true fun hc => Bool.noConfusion (hwi.symm.trans (h2 i hc))
  · intro h
    subst h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [wireDelta_symmDiff_eq] at hi
      exact hi
    · rw [wireDelta_union_eq]
      exact hi

theorem wireDeltaT_in_atomic_stalk {n : Nat} [NeZero n] (w : Powerset n) :
    wireDeltaT w ∈ₚ InclosureStalk (Powerset n) maskWireT := by
  by_cases h0 : w ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ = true
  · refine Or.inr ?_
    funext j
    dsimp only [wireDeltaT, Powerset.inter, maskWireT]
    by_cases hj : j.val = 0
    · have hjE : j = ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ := Fin.ext hj
      rw [hjE, h0]
      simp
    · have hjz : decide (j.val = 0) = false := by simp [hj]
      rw [hjz]
      simp
  · refine Or.inl ?_
    funext j
    dsimp only [wireDeltaT, Powerset.inter, maskWireT, Powerset.empty]
    by_cases hj : j.val = 0
    · have hjE : j = ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ := Fin.ext hj
      rw [hjE, Bool.of_not_eq_true h0]
      rfl
    · have hjz : decide (j.val = 0) = false := by simp [hj]
      rw [hjz]
      exact Bool.and_false (w j)

theorem wireDeltaF_in_atomic_stalk {n : Nat} [NeZero n] (hn : 2 ≤ n) (w : Powerset n) :
    wireDeltaF hn w ∈ₚ InclosureStalk (Powerset n) (maskWireF hn) := by
  by_cases h1 : w ⟨1, hn⟩ = true
  · refine Or.inr ?_
    funext j
    dsimp only [wireDeltaF, Powerset.inter, maskWireF]
    by_cases hj : j.val = 1
    · have hjE : j = ⟨1, hn⟩ := Fin.ext hj
      rw [hjE, h1]
      simp
    · have hjz : decide (j.val = 1) = false := by simp [hj]
      rw [hjz]
      simp
  · refine Or.inl ?_
    funext j
    dsimp only [wireDeltaF, Powerset.inter, maskWireF, Powerset.empty]
    by_cases hj : j.val = 1
    · have hjE : j = ⟨1, hn⟩ := Fin.ext hj
      rw [hjE, Bool.of_not_eq_true h1]
      rfl
    · have hjz : decide (j.val = 1) = false := by simp [hj]
      rw [hjz]
      exact Bool.and_false (w j)

/-! ### 7. Boundary-Conditioned Moat / Bridge Split & Unpinned `IdealStalk` Subspace -/

def unpinnedMask {n : Nat} (pinned : Powerset n) : Powerset n := fun i => !(pinned i)
def boundaryMoat {n : Nat} (pinned x : Powerset n) : Powerset n := Powerset.inter x pinned
def subspaceBridge {n : Nat} (pinned x : Powerset n) : Powerset n :=
  Powerset.inter x (unpinnedMask pinned)

private theorem boundary_xor_or (b p : Bool) :
    ((b && p) != (b && (!p))) = b ∧ ((b && p) || (b && (!p))) = b := by
  cases b <;> cases p <;> exact ⟨rfl, rfl⟩

theorem moat_bridge_disjoint {n : Nat} (pinned : Powerset n) :
    Powerset.inter pinned (unpinnedMask pinned) = Powerset.empty n := by
  funext i
  dsimp only [Powerset.inter, unpinnedMask, Powerset.empty]
  cases pinned i <;> rfl

theorem moat_bridge_boundary_frobenius {n : Nat} [NeZero n] (pinned x z : Powerset n) :
    z ∈ₚ PlasmaAlgebra.hadd (boundaryMoat pinned x) (subspaceBridge pinned x) ↔ z = x := by
  constructor
  · rintro ⟨h1, h2⟩
    funext i
    obtain ⟨hx, ho⟩ := boundary_xor_or (x i) (pinned i)
    have h1i := h1 i
    have h2i := h2 i
    dsimp only [Powerset.le, Powerset.symmDiff, Powerset.union, boundaryMoat, subspaceBridge,
      Powerset.inter, unpinnedMask] at h1i h2i
    rw [hx] at h1i
    rw [ho] at h2i
    cases hxi : x i with
    | true => exact h1i hxi
    | false =>
      exact Bool.of_not_eq_true fun hc => Bool.noConfusion (hxi.symm.trans (h2i hc))
  · intro h
    subst h
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · obtain ⟨hx, _⟩ := boundary_xor_or (z i) (pinned i)
      dsimp only [Powerset.symmDiff, boundaryMoat, subspaceBridge, Powerset.inter,
        unpinnedMask] at hi
      rw [hx] at hi
      exact hi
    · obtain ⟨_, ho⟩ := boundary_xor_or (z i) (pinned i)
      dsimp only [Powerset.union, boundaryMoat, subspaceBridge, Powerset.inter,
        unpinnedMask] at ⊢
      rw [ho]
      exact hi

/-- The down-set generated by a mask: all `x` with `x ≤ mask` pointwise. -/
def IdealStalk {n : Nat} (mask : Powerset n) : NonEmptySet (Powerset n) where
  pred x := Powerset.le x mask
  nonempty := ⟨Powerset.empty n, fun i hi => by simp [Powerset.empty] at hi⟩

theorem subspaceBridge_in_idealStalk {n : Nat} (pinned x : Powerset n) :
    subspaceBridge pinned x ∈ₚ IdealStalk (unpinnedMask pinned) := by
  dsimp only [NonEmptySet.mem, IdealStalk]
  intro i hi
  dsimp only [subspaceBridge, Powerset.inter, unpinnedMask] at hi ⊢
  simp only [Bool.and_eq_true] at hi
  exact hi.2

theorem f2_kernel_splits_on_boundary {n : Nat} (pinned a b : Powerset n) :
    a = b ↔ (boundaryMoat pinned a = boundaryMoat pinned b ∧
      subspaceBridge pinned a = subspaceBridge pinned b) := by
  constructor
  · intro h; subst h; exact ⟨rfl, rfl⟩
  · rintro ⟨hmoat, hbridge⟩
    funext i
    cases hp : pinned i
    · have hb := congrFun hbridge i
      dsimp only [subspaceBridge, Powerset.inter, unpinnedMask] at hb
      rw [hp] at hb
      simpa using hb
    · have hb := congrFun hmoat i
      dsimp only [boundaryMoat, Powerset.inter] at hb
      rw [hp] at hb
      simpa using hb

/-! ### 8. Simplicial 3-Horn / 4-Horn Kan Filling (`m = 4`) & 5-Stage Collapse Walk -/

theorem segal_weak_kan_3horn_filling {n : Nat} [NeZero n] (j : Fin 4)
    (horn : Horn (Powerset n) 1 j) :
    ∃ (filler : NerveSimplex (Powerset n) 3), ∀ (fidx : Fin 4) (hf : fidx ≠ j),
      NerveSimplex.face filler fidx = horn.faces fidx hf :=
  segal_weak_kan_horn_filling n 1 j horn

theorem segal_weak_kan_4horn_filling {n : Nat} [NeZero n] (j : Fin 5)
    (horn : Horn (Powerset n) 2 j) :
    ∃ (filler : NerveSimplex (Powerset n) 4), ∀ (fidx : Fin 5) (hf : fidx ≠ j),
      NerveSimplex.face filler fidx = horn.faces fidx hf :=
  segal_weak_kan_horn_filling n 2 j horn

/-- Pointwise concatenation of `u : Powerset n` and `s : Powerset m` as an element of
`Powerset (n + m)`. -/
def combinePowerset {n m : Nat} (u : Powerset n) (s : Powerset m) : Powerset (n + m) :=
  fun i => if h : i.val < n then u ⟨i.val, h⟩ else s ⟨i.val - n, by have := i.isLt; omega⟩

/-- Membership in `hadd` is preserved by pointwise concatenation. -/
theorem hadd_mem_combine {n m : Nat} [NeZero n] [NeZero m] [NeZero (n + m)]
    {x y z : Powerset n} {x' y' z' : Powerset m}
    (h : z ∈ₚ PlasmaAlgebra.hadd x y) (h' : z' ∈ₚ PlasmaAlgebra.hadd x' y') :
    combinePowerset z z' ∈ₚ PlasmaAlgebra.hadd (combinePowerset x x')
      (combinePowerset y y') := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · dsimp only [combinePowerset, Powerset.symmDiff] at hi ⊢
    by_cases hn : i.val < n
    · rw [dif_pos hn, dif_pos hn] at hi
      rw [dif_pos hn] at ⊢
      exact h1 ⟨i.val, hn⟩ hi
    · rw [dif_neg hn, dif_neg hn] at hi
      rw [dif_neg hn] at ⊢
      exact h1' ⟨i.val - n, by have := i.isLt; omega⟩ hi
  · dsimp only [combinePowerset, Powerset.union] at hi ⊢
    by_cases hn : i.val < n
    · rw [dif_pos hn] at hi
      rw [dif_pos hn, dif_pos hn] at ⊢
      exact h2 ⟨i.val, hn⟩ hi
    · rw [dif_neg hn] at hi
      rw [dif_neg hn, dif_neg hn] at ⊢
      exact h2' ⟨i.val - n, by have := i.isLt; omega⟩ hi

theorem collapseWalkConcat_vertices_monotone {n m : Nat} [NeZero n] [NeZero m]
    [NeZero (n + m)] (w : Fin 5 → Powerset n) (s : Fin 5 → Powerset m)
    (hw : ∀ p q : Fin 5, p.val ≤ q.val → Powerset.le (w p) (w q))
    (hs : ∀ p q : Fin 5, p.val ≤ q.val → Powerset.le (s p) (s q))
    (p q : Fin 5) (hpq : p.val ≤ q.val) :
    Powerset.le (combinePowerset (w p) (s p)) (combinePowerset (w q) (s q)) := by
  intro i hi
  dsimp only [combinePowerset] at hi ⊢
  rcases Nat.lt_or_ge i.val n with hn | hn
  · rw [dif_pos hn] at hi
    rw [dif_pos hn]
    exact hw p q hpq ⟨i.val, hn⟩ hi
  · have hnl : ¬ (i.val < n) := by omega
    rw [dif_neg hnl] at hi
    rw [dif_neg hnl]
    exact hs p q hpq ⟨i.val - n, by have := i.isLt; omega⟩ hi

theorem symmDiff_mem_hadd {n : Nat} [NeZero n] (x y : Powerset n) :
    Powerset.symmDiff x y ∈ₚ PlasmaAlgebra.hadd x y := by
  refine ⟨fun i hi => hi, fun i hi => ?_⟩
  dsimp only [Powerset.symmDiff, Powerset.union] at hi ⊢
  cases hx : x i <;> cases hy : y i
  · rw [hx, hy] at hi; simp at hi
  · rfl
  · rfl
  · rfl

/-- The 5-stage collapse walk: a wire walk on `Powerset n` concatenated with the
stage walk on `Powerset m`, as a 4-simplex on `Powerset (n + m)`. -/
def collapseWalkConcat {n m : Nat} [NeZero n] [NeZero m] [NeZero (n + m)]
    (w : Fin 5 → Powerset n) (s : Fin 5 → Powerset m) :
    NerveSimplex (Powerset (n + m)) 4 where
  vertices p := combinePowerset (w p) (s p)
  step p q := combinePowerset (Powerset.symmDiff (w p) (w q)) (Powerset.symmDiff (s p) (s q))
  coherent p q hpq := by
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · dsimp only [combinePowerset, Powerset.symmDiff] at hi ⊢
      by_cases hn : i.val < n
      · rw [dif_pos hn, dif_pos hn] at hi
        rw [dif_pos hn] at ⊢
        exact bne_bne_cancel hi
      · rw [dif_neg hn, dif_neg hn] at hi
        rw [dif_neg hn] at ⊢
        exact bne_bne_cancel hi
    · dsimp only [combinePowerset, Powerset.union, Powerset.symmDiff] at hi ⊢
      by_cases hn : i.val < n
      · rw [dif_pos hn] at hi
        rw [dif_pos hn, dif_pos hn] at ⊢
        cases w p ⟨i.val, hn⟩ <;> simp [hi]
      · rw [dif_neg hn] at hi
        rw [dif_neg hn, dif_neg hn] at ⊢
        have hm : i.val - n < m := by have := i.isLt; omega
        cases s p ⟨i.val - n, hm⟩ <;> simp [hi]

def wireSheafLeft : Fin 5 → Powerset 2
  | ⟨0, _⟩ => Powerset.empty 2
  | ⟨1, _⟩ => maskWireT (n := 2)
  | ⟨2, _⟩ => maskWireT (n := 2)
  | ⟨3, _⟩ => Powerset.top 2
  | ⟨4, _⟩ => Powerset.top 2

def wireSheafRight : Fin 5 → Powerset 2
  | ⟨0, _⟩ => Powerset.empty 2
  | ⟨1, _⟩ => Powerset.empty 2
  | ⟨2, _⟩ => maskWireF (n := 2) (by omega)
  | ⟨3, _⟩ => maskWireF (n := 2) (by omega)
  | ⟨4, _⟩ => Powerset.top 2

theorem wireSheafLeft_monotone (p q : Fin 5) (hpq : p.val ≤ q.val) :
    Powerset.le (wireSheafLeft p) (wireSheafLeft q) := by
  intro i hi
  fin_cases p <;> fin_cases q <;> fin_cases i <;>
    simp_all [wireSheafLeft, Powerset.empty, Powerset.top, maskWireT]

theorem wireSheafRight_monotone (p q : Fin 5) (hpq : p.val ≤ q.val) :
    Powerset.le (wireSheafRight p) (wireSheafRight q) := by
  intro i hi
  fin_cases p <;> fin_cases q <;> fin_cases i <;>
    simp_all [wireSheafRight, Powerset.empty, Powerset.top, maskWireF]

/-- The full Belnap wire walk: T-half from `wireSheafLeft`, F-half from
`wireSheafRight`, OR-ed pointwise. -/
def wireSheaf (p : Fin 5) : Powerset 2 :=
  fun i => (wireSheafLeft p i || wireSheafRight p i)

theorem wireSheaf_monotone (p q : Fin 5) (hpq : p.val ≤ q.val) :
    Powerset.le (wireSheaf p) (wireSheaf q) := by
  intro i hi
  simp only [wireSheaf, Bool.or_eq_true] at hi
  simp only [wireSheaf, Bool.or_eq_true]
  rcases hi with h | h
  · exact Or.inl (wireSheafLeft_monotone p q hpq i h)
  · exact Or.inr (wireSheafRight_monotone p q hpq i h)

def stageWalk4 (k : Fin 5) : Powerset 4 := fun i => decide (i.val < k.val)

theorem stageWalk4_monotone (p q : Fin 5) (hpq : p.val ≤ q.val) :
    Powerset.le (stageWalk4 p) (stageWalk4 q) := by
  intro i hi
  dsimp only [stageWalk4, Powerset.le] at hi ⊢
  exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hi) hpq)

def wireSheafSimplex4 : NerveSimplex (Powerset (2 + 4)) 4 := by
  haveI : NeZero (2 + 4) := ⟨by omega⟩
  exact collapseWalkConcat wireSheaf stageWalk4

def collapseWalkM4 {n : Nat} [NeZero n] [NeZero (n + 4)] (w : Fin 5 → Powerset n) :
    NerveSimplex (Powerset (n + 4)) 4 :=
  collapseWalkConcat w stageWalk4

theorem collapseWalkM4_4horn_fillable {n : Nat} [NeZero (n + 4)] (j : Fin 5)
    (horn : Horn (Powerset (n + 4)) 2 j) :
    ∃ (filler : NerveSimplex (Powerset (n + 4)) 4),
      ∀ (fidx : Fin 5) (hf : fidx ≠ j),
        NerveSimplex.face filler fidx = horn.faces fidx hf :=
  segal_weak_kan_horn_filling (n + 4) 2 j horn

#print axioms powerset2_ext
#print axioms wireDelta_symmDiff_eq
#print axioms wireDelta_union_eq
#print axioms bne_bne_cancel
#print axioms wire_frobenius_singleton
#print axioms wireDeltaT_in_atomic_stalk
#print axioms wireDeltaF_in_atomic_stalk
#print axioms boundary_xor_or
#print axioms moat_bridge_disjoint
#print axioms moat_bridge_boundary_frobenius
#print axioms subspaceBridge_in_idealStalk
#print axioms f2_kernel_splits_on_boundary
#print axioms segal_weak_kan_3horn_filling
#print axioms segal_weak_kan_4horn_filling
#print axioms hadd_mem_combine
#print axioms collapseWalkConcat_vertices_monotone
#print axioms symmDiff_mem_hadd
#print axioms wireSheafLeft_monotone
#print axioms wireSheafRight_monotone
#print axioms wireSheaf_monotone
#print axioms stageWalk4_monotone
#print axioms collapseWalkM4_4horn_fillable

end Imscribing.PlasmaHolonomic
