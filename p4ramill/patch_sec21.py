import re
from pathlib import Path

SECTION_21_CLEAN = r'''/-! ## 21. `AdelicSpecZFlow`: Multi-Prime Reciprocity, HN Slope Stability & `SIXTEEN_3` Functor -/

namespace AdelicSpecZFlow

open SpecZFlowShtuka

/-- Recursive composite Frobenius action `∏_i φ(ps i)^{e i}` on `X`. -/
def foldFrob {X : Type*} :
    ∀ {k : ℕ}, (Fin k → ℕ) → (ℕ → Equiv.Perm X) → (Fin k → ℤ) → Equiv.Perm X
  | 0, _, _, _ => 1
  | _ + 1, ps, φ, e =>
    (φ (ps 0)) ^ (e 0) * foldFrob (fun i => ps i.succ) φ (fun i => e i.succ)

theorem foldFrob_zero {X : Type*} :
    ∀ {k : ℕ} (ps : Fin k → ℕ) (φ : ℕ → Equiv.Perm X),
      foldFrob ps φ (fun _ => 0) = 1
  | 0, _, _ => rfl
  | _ + 1, ps, φ => by
    dsimp only [foldFrob]
    rw [zpow_zero, one_mul, foldFrob_zero (fun i => ps i.succ) φ]

private theorem commute_perm_zpow {G : Type*} [Group G] {a b : G}
    (h : a * b = b * a) (n : ℤ) : a ^ n * b = b * a ^ n := by
  have hcomm : Commute a b := h
  exact (hcomm.zpow_left n).eq

private theorem commute_foldFrob {X : Type*} (φ : ℕ → Equiv.Perm X)
    (hcomm : ∀ p q, φ p * φ q = φ q * φ p) (a : ℕ) :
    ∀ {k : ℕ} (ps : Fin k → ℕ) (e : Fin k → ℤ),
      φ a * foldFrob ps φ e = foldFrob ps φ e * φ a
  | 0, _, _ => by simp [foldFrob]
  | _ + 1, ps, e => by
    dsimp only [foldFrob]
    have h1 : φ a * (φ (ps 0)) ^ (e 0) = (φ (ps 0)) ^ (e 0) * φ a :=
      (commute_perm_zpow (hcomm (ps 0) a) (e 0)).symm
    have h2 := commute_foldFrob φ hcomm a (fun i => ps i.succ) (fun i => e i.succ)
    calc φ a * ((φ (ps 0)) ^ (e 0) * foldFrob (fun i => ps i.succ) φ (fun i => e i.succ))
        = (φ a * (φ (ps 0)) ^ (e 0)) *
            foldFrob (fun i => ps i.succ) φ (fun i => e i.succ) := (mul_assoc _ _ _).symm
      _ = ((φ (ps 0)) ^ (e 0) * φ a) *
            foldFrob (fun i => ps i.succ) φ (fun i => e i.succ) := by rw [h1]
      _ = (φ (ps 0)) ^ (e 0) *
            (φ a * foldFrob (fun i => ps i.succ) φ (fun i => e i.succ)) := mul_assoc _ _ _
      _ = (φ (ps 0)) ^ (e 0) *
            (foldFrob (fun i => ps i.succ) φ (fun i => e i.succ) * φ a) := by rw [h2]
      _ = ((φ (ps 0)) ^ (e 0) *
            foldFrob (fun i => ps i.succ) φ (fun i => e i.succ)) * φ a := (mul_assoc _ _ _).symm

theorem foldFrob_add {X : Type*} (φ : ℕ → Equiv.Perm X)
    (hcomm : ∀ p q, φ p * φ q = φ q * φ p) :
    ∀ {k : ℕ} (ps : Fin k → ℕ) (e1 e2 : Fin k → ℤ),
      foldFrob ps φ (e1 + e2) = foldFrob ps φ e1 * foldFrob ps φ e2
  | 0, _, _, _ => by simp [foldFrob]
  | _ + 1, ps, e1, e2 => by
    dsimp only [foldFrob, Pi.add_apply]
    have ih := foldFrob_add φ hcomm (fun i => ps i.succ)
      (fun i => e1 i.succ) (fun i => e2 i.succ)
    have hsw : (φ (ps 0)) ^ (e2 0) * foldFrob (fun i => ps i.succ) φ (fun i => e1 i.succ) =
        foldFrob (fun i => ps i.succ) φ (fun i => e1 i.succ) * (φ (ps 0)) ^ (e2 0) :=
      commute_perm_zpow (commute_foldFrob φ hcomm (ps 0) _ _) (e2 0)
    rw [zpow_add, ih]
    calc ((φ (ps 0)) ^ (e1 0) * (φ (ps 0)) ^ (e2 0)) *
          (foldFrob (fun i => ps i.succ) φ (fun i => e1 i.succ) *
           foldFrob (fun i => ps i.succ) φ (fun i => e2 i.succ))
        = (φ (ps 0)) ^ (e1 0) *
            (((φ (ps 0)) ^ (e2 0) * foldFrob (fun i => ps i.succ) φ (fun i => e1 i.succ)) *
             foldFrob (fun i => ps i.succ) φ (fun i => e2 i.succ)) := by
            simp only [mul_assoc]
      _ = (φ (ps 0)) ^ (e1 0) *
            ((foldFrob (fun i => ps i.succ) φ (fun i => e1 i.succ) * (φ (ps 0)) ^ (e2 0)) *
             foldFrob (fun i => ps i.succ) φ (fun i => e2 i.succ)) := by
            rw [hsw]
      _ = ((φ (ps 0)) ^ (e1 0) * foldFrob (fun i => ps i.succ) φ (fun i => e1 i.succ)) *
            ((φ (ps 0)) ^ (e2 0) * foldFrob (fun i => ps i.succ) φ (fun i => e2 i.succ)) := by
            simp only [mul_assoc]

def basisVec {k : ℕ} (i₀ : Fin k) : Fin k → ℤ :=
  fun i => if i = i₀ then 1 else 0

theorem foldFrob_basisVec {X : Type*} :
    ∀ {k : ℕ} (ps : Fin k → ℕ) (φ : ℕ → Equiv.Perm X) (i₀ : Fin k),
      foldFrob ps φ (basisVec i₀) = φ (ps i₀)
  | 0, _, _, i₀ => Fin.elim0 i₀
  | _ + 1, ps, φ, i₀ => by
    refine Fin.cases ?_ ?_ i₀
    · dsimp only [foldFrob, basisVec]
      rw [if_pos rfl, zpow_one]
      have hzero : (fun i : Fin _ => if i.succ = (0 : Fin (_ + 1)) then (1 : ℤ) else 0) =
          fun _ => 0 := by
        funext i
        have hne : i.succ ≠ 0 := by
          intro h0; have := congrArg Fin.val h0; dsimp at this; omega
        rw [if_neg hne]
      rw [hzero, foldFrob_zero, mul_one]
    · intro j
      dsimp only [foldFrob, basisVec]
      have hne0 : (0 : Fin (_ + 1)) ≠ j.succ := by
        intro h0; have := congrArg Fin.val h0; dsimp at this; omega
      rw [if_neg hne0, zpow_zero, one_mul]
      have htail : (fun i : Fin _ => if i.succ = j.succ then (1 : ℤ) else 0) = basisVec j := by
        funext i
        by_cases h : i = j
        · subst h; simp [basisVec]
        · have hne : i.succ ≠ j.succ := fun hs =>
            h (Fin.ext (by have := congrArg Fin.val hs; dsimp at this; omega))
          simp [basisVec, h, hne]
      rw [htail]
      exact foldFrob_basisVec (fun i => ps i.succ) φ j

noncomputable def scaleProd {k : ℕ} (ps : Fin k → ℕ) (e : Fin k → ℤ) : ℝ :=
  ∏ i : Fin k, (ps i : ℝ) ^ (e i)

theorem scaleProd_pos {k : ℕ} (ps : Fin k → ℕ) (hps : ∀ i, 0 < ps i) (e : Fin k → ℤ) :
    0 < scaleProd ps e :=
  Finset.prod_pos (fun i _ => zpow_pos (Nat.cast_pos.mpr (hps i)) _)

theorem scaleProd_zero {k : ℕ} (ps : Fin k → ℕ) :
    scaleProd ps (fun _ => 0) = 1 := by
  simp [scaleProd]

theorem scaleProd_add {k : ℕ} (ps : Fin k → ℕ) (hps : ∀ i, 0 < ps i) (e1 e2 : Fin k → ℤ) :
    scaleProd ps (e1 + e2) = scaleProd ps e1 * scaleProd ps e2 := by
  unfold scaleProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl ?_
  intro i _
  have hne : (ps i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hps i; omega)
  exact zpow_add₀ hne (e1 i) (e2 i)

theorem scaleProd_neg {k : ℕ} (ps : Fin k → ℕ) (hps : ∀ i, 0 < ps i) (e : Fin k → ℤ) :
    scaleProd ps (-e) = (scaleProd ps e)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← scaleProd_add ps hps (-e) e, neg_add_cancel]
  exact scaleProd_zero ps

theorem scaleProd_basisVec {k : ℕ} (ps : Fin k → ℕ) (i₀ : Fin k) :
    scaleProd ps (basisVec i₀) = (ps i₀ : ℝ) := by
  unfold scaleProd basisVec
  rw [Finset.prod_eq_single i₀]
  · rw [if_pos rfl, zpow_one]
  · intro i _ hi
    rw [if_neg hi, zpow_zero]
  · intro hmem
    exact absurd (Finset.mem_univ i₀) hmem

/-- Multi-prime adelic `ℤ^k`-action on `X × ℝ_{>0}`. -/
noncomputable def adelicFlowStep {X : Type*} {k : ℕ} (ps : Fin k → ℕ) (hps : ∀ i, 0 < ps i)
    (φ : ℕ → Equiv.Perm X) (e : Fin k → ℤ) (z : X × PosReal) : X × PosReal :=
  (foldFrob ps φ e z.1,
   ⟨(scaleProd ps e)⁻¹ * z.2.1, mul_pos (inv_pos.mpr (scaleProd_pos ps hps e)) z.2.2⟩)

theorem adelicFlowStep_zero {X : Type*} {k : ℕ} (ps : Fin k → ℕ) (hps : ∀ i, 0 < ps i)
    (φ : ℕ → Equiv.Perm X) (z : X × PosReal) :
    adelicFlowStep ps hps φ (fun _ => 0) z = z := by
  apply Prod.ext
  · dsimp only [adelicFlowStep]; rw [foldFrob_zero]; rfl
  · apply Subtype.ext
    dsimp only [adelicFlowStep]
    rw [scaleProd_zero, inv_one, one_mul]

theorem adelicFlowStep_add {X : Type*} {k : ℕ} (ps : Fin k → ℕ) (hps : ∀ i, 0 < ps i)
    (φ : ℕ → Equiv.Perm X) (hcomm : ∀ p q, φ p * φ q = φ q * φ p)
    (e1 e2 : Fin k → ℤ) (z : X × PosReal) :
    adelicFlowStep ps hps φ (e1 + e2) z =
      adelicFlowStep ps hps φ e1 (adelicFlowStep ps hps φ e2 z) := by
  apply Prod.ext
  · dsimp only [adelicFlowStep]
    rw [foldFrob_add φ hcomm ps e1 e2]
    rfl
  · apply Subtype.ext
    dsimp only [adelicFlowStep]
    have ha : scaleProd ps e1 ≠ 0 := ne_of_gt (scaleProd_pos ps hps e1)
    have hb : scaleProd ps e2 ≠ 0 := ne_of_gt (scaleProd_pos ps hps e2)
    rw [scaleProd_add ps hps e1 e2]
    field_simp

def adelicFlowRel {X : Type*} {k : ℕ} (ps : Fin k → ℕ) (hps : ∀ i, 0 < ps i)
    (φ : ℕ → Equiv.Perm X) (a b : X × PosReal) : Prop :=
  ∃ e : Fin k → ℤ, adelicFlowStep ps hps φ e a = b

def adelicFlowSetoid {X : Type*} {k : ℕ} (ps : Fin k → ℕ) (hps : ∀ i, 0 < ps i)
    (φ : ℕ → Equiv.Perm X) (hcomm : ∀ p q, φ p * φ q = φ q * φ p) :
    Setoid (X × PosReal) where
  r := adelicFlowRel ps hps φ
  iseqv :=
    { refl := fun a => ⟨fun _ => 0, adelicFlowStep_zero ps hps φ a⟩
      symm := by
        rintro a b ⟨e, rfl⟩
        refine ⟨-e, ?_⟩
        rw [← adelicFlowStep_add ps hps φ hcomm (-e) e a, neg_add_cancel]
        exact adelicFlowStep_zero ps hps φ a
      trans := by
        rintro a b c ⟨e1, rfl⟩ ⟨e2, rfl⟩
        exact ⟨e2 + e1, adelicFlowStep_add ps hps φ hcomm e2 e1 a⟩ }

/-- Global Adelic Flow Curve `(X × ℝ_{>0}) / ℤ^k` over multi-prime leg tuple `ps`. -/
def AdelicFlowCurve {X : Type*} {k : ℕ} (ps : Fin k → ℕ) (hps : ∀ i, 0 < ps i)
    (φ : ℕ → Equiv.Perm X) (hcomm : ∀ p q, φ p * φ q = φ q * φ p) : Type _ :=
  Quotient (adelicFlowSetoid ps hps φ hcomm)

/-- **Global Adelic Norm–Frobenius Reciprocity**: scaling the radial coordinate by
    `∏_i (ps i)^{e i}` identifies identically with the composite Frobenius `foldFrob ps φ e`. -/
theorem adelicFlow_global_reciprocity {X : Type*} {k : ℕ}
    (ps : Fin k → ℕ) (hps : ∀ i, 0 < ps i)
    (φ : ℕ → Equiv.Perm X) (hcomm : ∀ p q, φ p * φ q = φ q * φ p)
    (e : Fin k → ℤ) (x : X) (r : PosReal) :
    Quotient.mk (adelicFlowSetoid ps hps φ hcomm)
      (x, ⟨scaleProd ps e * r.1, mul_pos (scaleProd_pos ps hps e) r.2⟩) =
    Quotient.mk (adelicFlowSetoid ps hps φ hcomm) (foldFrob ps φ e x, r) := by
  refine Quotient.sound ⟨e, ?_⟩
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    dsimp only [adelicFlowStep]
    have hne : scaleProd ps e ≠ 0 := ne_of_gt (scaleProd_pos ps hps e)
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

theorem adelicFlow_prime_reciprocity {X : Type*} {k : ℕ}
    (ps : Fin k → ℕ) (hps : ∀ i, 0 < ps i)
    (φ : ℕ → Equiv.Perm X) (hcomm : ∀ p q, φ p * φ q = φ q * φ p)
    (i₀ : Fin k) (x : X) (r : PosReal) :
    Quotient.mk (adelicFlowSetoid ps hps φ hcomm)
      (x, ⟨(ps i₀ : ℝ) * r.1, mul_pos (Nat.cast_pos.mpr (hps i₀)) r.2⟩) =
    Quotient.mk (adelicFlowSetoid ps hps φ hcomm) (φ (ps i₀) x, r) := by
  have h := adelicFlow_global_reciprocity ps hps φ hcomm (basisVec i₀) x r
  rw [scaleProd_basisVec, foldFrob_basisVec] at h
  exact h

theorem adelicFlow_nat_product_reciprocity {X : Type*} {k : ℕ}
    (ps : Fin k → ℕ) (hps : ∀ i, 0 < ps i)
    (φ : ℕ → Equiv.Perm X) (hcomm : ∀ p q, φ p * φ q = φ q * φ p)
    (m : Fin k → ℕ) (x : X) (r : PosReal) :
    Quotient.mk (adelicFlowSetoid ps hps φ hcomm)
      (x, ⟨((∏ i : Fin k, ps i ^ m i : ℕ) : ℝ) * r.1,
           mul_pos (Nat.cast_pos.mpr (Finset.prod_pos (fun i _ => pow_pos (hps i) _))) r.2⟩) =
    Quotient.mk (adelicFlowSetoid ps hps φ hcomm)
      (foldFrob ps φ (fun i => (m i : ℤ)) x, r) := by
  have hcast : ((∏ i : Fin k, ps i ^ m i : ℕ) : ℝ) =
      scaleProd ps (fun i => (m i : ℤ)) := by
    unfold scaleProd
    push_cast
    refine Finset.prod_congr rfl ?_
    intro i _
    simp
  have h := adelicFlow_global_reciprocity ps hps φ hcomm (fun i => (m i : ℤ)) x r
  have hsub :
      (⟨((∏ i : Fin k, ps i ^ m i : ℕ) : ℝ) * r.1,
        mul_pos (Nat.cast_pos.mpr (Finset.prod_pos (fun i _ => pow_pos (hps i) _))) r.2⟩ :
        PosReal) =
      ⟨scaleProd ps (fun i => (m i : ℤ)) * r.1,
        mul_pos (scaleProd_pos ps hps (fun i => (m i : ℤ))) r.2⟩ :=
    Subtype.ext (by rw [hcast])
  rw [hsub]
  exact h

/-- Filtered arithmetic vector bundle over `Spec ℤ` with rank, finite index, and
    Archimedean norms, supporting Harder–Narasimhan slope and direct-sum additivity. -/
structure ArithBundle where
  rk : ℕ
  rk_pos : 0 < rk
  finIndex : ℝ
  finIndex_pos : 0 < finIndex
  archNorms : Fin rk → ℝ
  archNorms_pos : ∀ i, 0 < archNorms i

noncomputable def arithDegree (E : ArithBundle) : ℝ :=
  detDegree Finset.univ E.finIndex E.archNorms

noncomputable def arithSlope (E : ArithBundle) : ℝ :=
  arithDegree E / (E.rk : ℝ)

def appendFin {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) (i : Fin (m + n)) : ℝ :=
  if h : i.1 < m then u ⟨i.1, h⟩ else v ⟨i.1 - m, by have := i.isLt; omega⟩

theorem appendFin_castAdd {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) (i : Fin m) :
    appendFin u v (Fin.castAdd n i) = u i := by
  unfold appendFin
  rw [dif_pos i.isLt]

theorem appendFin_natAdd {m n : ℕ} (u : Fin m → ℝ) (v : Fin n → ℝ) (j : Fin n) :
    appendFin u v (Fin.natAdd m j) = v j := by
  unfold appendFin
  have hnot : ¬ (m + j.1 < m) := by omega
  rw [dif_neg hnot]
  congr 1
  apply Fin.ext
  dsimp
  omega

noncomputable def directSumBundle (E₁ E₂ : ArithBundle) : ArithBundle where
  rk := E₁.rk + E₂.rk
  rk_pos := Nat.add_pos_left E₁.rk_pos E₂.rk
  finIndex := E₁.finIndex * E₂.finIndex
  finIndex_pos := mul_pos E₁.finIndex_pos E₂.finIndex_pos
  archNorms := appendFin E₁.archNorms E₂.archNorms
  archNorms_pos := by
    intro i
    unfold appendFin
    split_ifs
    · exact E₁.archNorms_pos _
    · exact E₂.archNorms_pos _

theorem directSum_arithDegree (E₁ E₂ : ArithBundle) :
    arithDegree (directSumBundle E₁ E₂) = arithDegree E₁ + arithDegree E₂ := by
  unfold arithDegree detDegree directSumBundle
  dsimp only
  rw [Real.log_mul (ne_of_gt E₁.finIndex_pos) (ne_of_gt E₂.finIndex_pos)]
  rw [Fin.sum_univ_add]
  have h1 :
      (∑ i : Fin E₁.rk,
        Real.log (appendFin E₁.archNorms E₂.archNorms (Fin.castAdd E₂.rk i))) =
      ∑ i : Fin E₁.rk, Real.log (E₁.archNorms i) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [appendFin_castAdd]
  have h2 :
      (∑ j : Fin E₂.rk,
        Real.log (appendFin E₁.archNorms E₂.archNorms (Fin.natAdd E₁.rk j))) =
      ∑ j : Fin E₂.rk, Real.log (E₂.archNorms j) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [appendFin_natAdd]
  rw [h1, h2]
  ring

/-- Harder–Narasimhan Seesaw Slope Identity for split / filtered bundles `E₁ ⊕ E₂`. -/
theorem hn_slope_seesaw (E₁ E₂ : ArithBundle) :
    arithSlope E₁ ≤ arithSlope (directSumBundle E₁ E₂) ↔ arithSlope E₁ ≤ arithSlope E₂ := by
  unfold arithSlope
  rw [directSum_arithDegree]
  have hr1 : (0 : ℝ) < (E₁.rk : ℝ) := Nat.cast_pos.mpr E₁.rk_pos
  have hr2 : (0 : ℝ) < (E₂.rk : ℝ) := Nat.cast_pos.mpr E₂.rk_pos
  have hcast : ((directSumBundle E₁ E₂).rk : ℝ) = (E₁.rk : ℝ) + (E₂.rk : ℝ) := by
    dsimp [directSumBundle]; push_cast; rfl
  rw [hcast, div_le_div_iff₀ hr1 (by linarith), div_le_div_iff₀ hr1 hr2]
  constructor <;> intro h <;> nlinarith

/-- Rank-1 Stark unit line bundles `L₊` (norm `ε_d`) and `L₋` (norm `ε'_d`),
    and the semistable rank-2 Stark unit bundle `L₊ ⊕ L₋` of degree `0`. -/
noncomputable def starkUnitLinePos (d : ℕ) (hd : 4 ≤ d) : ArithBundle where
  rk := 1
  rk_pos := Nat.one_pos
  finIndex := 1
  finIndex_pos := one_pos
  archNorms := fun _ => epsilonReal d
  archNorms_pos := fun _ => by
    have := (epsilonReal_bounds d hd).1
    have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
    linarith

noncomputable def starkUnitLineNeg (d : ℕ) (hd : 4 ≤ d) : ArithBundle where
  rk := 1
  rk_pos := Nat.one_pos
  finIndex := 1
  finIndex_pos := one_pos
  archNorms := fun _ => epsilonConjReal d
  archNorms_pos := fun _ => SpecZShtukaBridge.epsilonConjReal_pos d hd

theorem starkUnitBundle_degree_zero (d : ℕ) (hd : 4 ≤ d) :
    arithDegree (directSumBundle (starkUnitLinePos d hd) (starkUnitLineNeg d hd)) = 0 ∧
    arithSlope (directSumBundle (starkUnitLinePos d hd) (starkUnitLineNeg d hd)) = 0 := by
  have hdeg : arithDegree (starkUnitLinePos d hd) + arithDegree (starkUnitLineNeg d hd) = 0 := by
    unfold arithDegree detDegree starkUnitLinePos starkUnitLineNeg
    simp
    have hbal := (SpecZShtukaBridge.archimedean_unit_product_formula d hd).1
    linarith
  have hdsum :
      arithDegree (directSumBundle (starkUnitLinePos d hd) (starkUnitLineNeg d hd)) = 0 := by
    rw [directSum_arithDegree, hdeg]
  refine ⟨hdsum, ?_⟩
  unfold arithSlope
  rw [hdsum, zero_div]

/-- **Kodaira–Spencer Harder–Narasimhan Slope Gap**:
    `μ(L₋) - μ(L₊) = 2 log ε_d > log Δ(d) > 0` for every `d ≥ 4`. -/
theorem kodairaSpencer_hn_gap_gt_log_disc (d : ℕ) (hd : 4 ≤ d) :
    arithSlope (starkUnitLineNeg d hd) - arithSlope (starkUnitLinePos d hd) =
      2 * Real.log (epsilonReal d) ∧
    Real.log (sicDiscriminant d) <
      arithSlope (starkUnitLineNeg d hd) - arithSlope (starkUnitLinePos d hd) := by
  have hsp : arithSlope (starkUnitLinePos d hd) = -Real.log (epsilonReal d) := by
    unfold arithSlope arithDegree detDegree starkUnitLinePos
    simp
  have hsn : arithSlope (starkUnitLineNeg d hd) = Real.log (epsilonReal d) := by
    unfold arithSlope arithDegree detDegree starkUnitLineNeg
    simp
    have hbal := (SpecZShtukaBridge.archimedean_unit_product_formula d hd).2
    linarith
  have hgap : arithSlope (starkUnitLineNeg d hd) - arithSlope (starkUnitLinePos d hd) =
      2 * Real.log (epsilonReal d) := by
    rw [hsn, hsp]; ring
  have hs_pos : 0 ≤ (sicDiscriminant d : ℝ) :=
    le_of_lt (sicDiscriminant_real_pos d hd)
  have hlogD : Real.log (sicDiscriminant d) = 2 * Real.log (Real.sqrt (sicDiscriminant d)) := by
    have hsq : (Real.sqrt (sicDiscriminant d)) ^ 2 = (sicDiscriminant d : ℝ) :=
      Real.sq_sqrt hs_pos
    rw [← hsq, Real.log_pow]
    norm_num
  have hsand := (SpecZShtukaBridge.regulator_half_disc_sandwich d hd).1
  refine ⟨hgap, ?_⟩
  rw [hgap, hlogD]
  linarith

/-- Left multiplication permutation on `WalkPolarity` realizing `SIXTEEN_3` / `V₄` Frobenii. -/
def polarityMulPerm (w : WalkPolarity) : Equiv.Perm WalkPolarity where
  toFun x := w * x
  invFun x := w * x
  left_inv x := by
    rcases w with ⟨t, f⟩; rcases x with ⟨tx, fx⟩
    cases t <;> cases f <;> cases tx <;> cases fx <;> rfl
  right_inv x := by
    rcases w with ⟨t, f⟩; rcases x with ⟨tx, fx⟩
    cases t <;> cases f <;> cases tx <;> cases fx <;> rfl

theorem polarityMulPerm_one : polarityMulPerm 1 = 1 := by
  ext x
  rcases x with ⟨tx, fx⟩
  cases tx <;> cases fx <;> rfl

theorem polarityMulPerm_mul (w1 w2 : WalkPolarity) :
    polarityMulPerm (w1 * w2) = polarityMulPerm w1 * polarityMulPerm w2 := by
  ext x
  rcases w1 with ⟨t1, f1⟩; rcases w2 with ⟨t2, f2⟩; rcases x with ⟨tx, fx⟩
  cases t1 <;> cases f1 <;> cases t2 <;> cases f2 <;> cases tx <;> cases fx <;> rfl

theorem polarityMulPerm_comm (w1 w2 : WalkPolarity) :
    polarityMulPerm w1 * polarityMulPerm w2 = polarityMulPerm w2 * polarityMulPerm w1 := by
  ext x
  rcases w1 with ⟨t1, f1⟩; rcases w2 with ⟨t2, f2⟩; rcases x with ⟨tx, fx⟩
  cases t1 <;> cases f1 <;> cases t2 <;> cases f2 <;> cases tx <;> cases fx <;> rfl

/-- Local plectic Frobenius polarity assigned to prime `p` at dimension `d`:
    `negShiftLegs` (`p ∣ d - 3`) → `σ_T`, `posShiftLegs` (`p ∣ d + 1`) → `σ_F`, else `1`. -/
def starkLegPolarity (d p : ℕ) : WalkPolarity :=
  if p ≠ 2 ∧ p ∣ d - 3 then ⟨true, false⟩
  else if p ≠ 2 ∧ p ∣ d + 1 then ⟨false, true⟩
  else 1

def starkLegFrob (d p : ℕ) : Equiv.Perm WalkPolarity :=
  polarityMulPerm (starkLegPolarity d p)

theorem starkLegFrob_comm (d p q : ℕ) :
    starkLegFrob d p * starkLegFrob d q = starkLegFrob d q * starkLegFrob d p :=
  polarityMulPerm_comm _ _

/-- **Branch Separation**: `negShiftLegs d` primes induce pure `T`-polarity and
    `posShiftLegs d` primes induce pure `F`-polarity (disjoint via `neg_pos_legs_disjoint`). -/
theorem starkLegPolarity_neg {d p : ℕ} (hp : p ∈ negShiftLegs d) :
    starkLegPolarity d p = ⟨true, false⟩ := by
  unfold negShiftLegs at hp
  rw [List.mem_filter] at hp
  have hne2 : p ≠ 2 := of_decide_eq_true hp.2
  have hdvd : p ∣ d - 3 := Nat.dvd_of_mem_primeFactorsList hp.1
  unfold starkLegPolarity
  exact if_pos ⟨hne2, hdvd⟩

theorem starkLegPolarity_pos {d p : ℕ} (hd : 4 ≤ d) (hp : p ∈ posShiftLegs d) :
    starkLegPolarity d p = ⟨false, true⟩ := by
  have hdisj := neg_pos_legs_disjoint d hd
  have hnot_neg : p ∉ negShiftLegs d := fun hn => hdisj hn hp
  unfold negShiftLegs posShiftLegs at hnot_neg hp
  rw [List.mem_filter] at hp
  have hne2 : p ≠ 2 := of_decide_eq_true hp.2
  have hdvd_pos : p ∣ d + 1 := Nat.dvd_of_mem_primeFactorsList hp.1
  have hnot_neg_dvd : ¬ (p ≠ 2 ∧ p ∣ d - 3) := by
    intro ⟨_, hdvd_neg⟩
    apply hnot_neg
    rw [List.mem_filter]
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hp.1
    have hnz : d - 3 ≠ 0 := by omega
    exact ⟨(Nat.mem_primeFactorsList hnz).mpr ⟨hprime, hdvd_neg⟩, decide_eq_true hne2⟩
  unfold starkLegPolarity
  rw [if_neg hnot_neg_dvd, if_pos ⟨hne2, hdvd_pos⟩]

/-- Ramified prime tuple `[5, 409, 3, 683]` at `d = 2048` and induced Galois homomorphism. -/
def ps2048 : Fin 4 → ℕ := fun i => match i with
  | 0 => 5
  | 1 => 409
  | 2 => 3
  | 3 => 683

theorem ps2048_pos : ∀ i : Fin 4, 0 < ps2048 i := by
  intro i
  rcases i with ⟨n, hn⟩
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

theorem starkLeg2048_eval :
    starkLegPolarity 2048 5 = ⟨true, false⟩ ∧
    starkLegPolarity 2048 409 = ⟨true, false⟩ ∧
    starkLegPolarity 2048 3 = ⟨false, true⟩ ∧
    starkLegPolarity 2048 683 = ⟨false, true⟩ ∧
    starkLegPolarity 2048 2 = 1 := by
  decide

theorem foldFrob_2048_conductor :
    foldFrob ps2048 (starkLegFrob 2048) (fun _ => 1) = 1 := by
  have h5 : starkLegPolarity 2048 5 = ⟨true, false⟩ := by decide
  have h409 : starkLegPolarity 2048 409 = ⟨true, false⟩ := by decide
  have h3 : starkLegPolarity 2048 3 = ⟨false, true⟩ := by decide
  have h683 : starkLegPolarity 2048 683 = ⟨false, true⟩ := by decide
  ext x
  dsimp [foldFrob, ps2048, starkLegFrob]
  rw [h5, h409, h3, h683]
  simp only [zpow_one]
  dsimp [polarityMulPerm]
  rcases x with ⟨t, f⟩
  cases t <;> cases f <;> rfl

theorem foldFrob_2048_mixed_pair :
    foldFrob ps2048 (starkLegFrob 2048) (basisVec 0 + basisVec 2) =
      polarityMulPerm ⟨true, true⟩ := by
  rw [foldFrob_add (starkLegFrob 2048) (starkLegFrob_comm 2048),
      foldFrob_basisVec, foldFrob_basisVec]
  have h5 : starkLegPolarity 2048 5 = ⟨true, false⟩ := by decide
  have h3 : starkLegPolarity 2048 3 = ⟨false, true⟩ := by decide
  dsimp [ps2048, starkLegFrob]
  rw [h5, h3, ← polarityMulPerm_mul]
  rfl

/-- **Global Class-Field / Artin Reciprocity on `AdelicFlowCurve` (`d = 2048`)**:
    (1) Scaling by `4190205 = 5 · 409 · 3 · 683` acts trivially on `WalkPolarity`,
    (2) Scaling by the mixed leg pair `15 = 5 · 3` induces `⟨true, true⟩`,
    (3) Scaling by `5` induces `σ_T`, and scaling by `3` induces `σ_F`. -/
theorem adelic_2048_reciprocity_law (w : WalkPolarity) (r : PosReal) :
    (Quotient.mk (adelicFlowSetoid ps2048 ps2048_pos (starkLegFrob 2048) (starkLegFrob_comm 2048))
      (w, ⟨(4190205 : ℝ) * r.1, mul_pos (by norm_num) r.2⟩) =
     Quotient.mk (adelicFlowSetoid ps2048 ps2048_pos (starkLegFrob 2048) (starkLegFrob_comm 2048))
      (w, r)) ∧
    (Quotient.mk (adelicFlowSetoid ps2048 ps2048_pos (starkLegFrob 2048) (starkLegFrob_comm 2048))
      (w, ⟨(15 : ℝ) * r.1, mul_pos (by norm_num) r.2⟩) =
     Quotient.mk (adelicFlowSetoid ps2048 ps2048_pos (starkLegFrob 2048) (starkLegFrob_comm 2048))
      (⟨true, true⟩ * w, r)) ∧
    (Quotient.mk (adelicFlowSetoid ps2048 ps2048_pos (starkLegFrob 2048) (starkLegFrob_comm 2048))
      (w, ⟨(5 : ℝ) * r.1, mul_pos (by norm_num) r.2⟩) =
     Quotient.mk (adelicFlowSetoid ps2048 ps2048_pos (starkLegFrob 2048) (starkLegFrob_comm 2048))
      (⟨true, false⟩ * w, r)) ∧
    (Quotient.mk (adelicFlowSetoid ps2048 ps2048_pos (starkLegFrob 2048) (starkLegFrob_comm 2048))
      (w, ⟨(3 : ℝ) * r.1, mul_pos (by norm_num) r.2⟩) =
     Quotient.mk (adelicFlowSetoid ps2048 ps2048_pos (starkLegFrob 2048) (starkLegFrob_comm 2048))
      (⟨false, true⟩ * w, r)) := by
  have hcond := adelicFlow_nat_product_reciprocity ps2048 ps2048_pos
    (starkLegFrob 2048) (starkLegFrob_comm 2048) (fun _ => 1) w r
  have hprod_eq : (∏ i : Fin 4, ps2048 i ^ (1 : ℕ)) = 4190205 := by decide
  have hone : (fun i : Fin 4 => ((1 : ℕ) : ℤ)) = fun _ => 1 := rfl
  have hsub419 :
      (⟨((∏ i : Fin 4, ps2048 i ^ (1 : ℕ) : ℕ) : ℝ) * r.1,
        mul_pos (Nat.cast_pos.mpr
          (Finset.prod_pos (fun i _ => pow_pos (ps2048_pos i) _))) r.2⟩ : PosReal) =
      ⟨(4190205 : ℝ) * r.1, mul_pos (by norm_num) r.2⟩ :=
    Subtype.ext (by dsimp only; rw [hprod_eq]; norm_num)
  rw [hsub419, hone, foldFrob_2048_conductor] at hcond
  have hmix := adelicFlow_global_reciprocity ps2048 ps2048_pos
    (starkLegFrob 2048) (starkLegFrob_comm 2048) (basisVec 0 + basisVec 2) w r
  have hmix_s : scaleProd ps2048 (basisVec 0 + basisVec 2) = 15 := by
    rw [scaleProd_add ps2048 ps2048_pos, scaleProd_basisVec, scaleProd_basisVec]
    dsimp [ps2048]
    norm_num
  have hsub15 :
      (⟨scaleProd ps2048 (basisVec 0 + basisVec 2) * r.1,
        mul_pos (scaleProd_pos ps2048 ps2048_pos (basisVec 0 + basisVec 2)) r.2⟩ : PosReal) =
      ⟨(15 : ℝ) * r.1, mul_pos (by norm_num) r.2⟩ :=
    Subtype.ext (by dsimp only; rw [hmix_s])
  rw [hsub15, foldFrob_2048_mixed_pair] at hmix
  dsimp [polarityMulPerm] at hmix
  have h5 := adelicFlow_prime_reciprocity ps2048 ps2048_pos
    (starkLegFrob 2048) (starkLegFrob_comm 2048) 0 w r
  have h5p : starkLegPolarity 2048 5 = ⟨true, false⟩ := by decide
  have hsub5 :
      (⟨(ps2048 0 : ℝ) * r.1, mul_pos (Nat.cast_pos.mpr (ps2048_pos 0)) r.2⟩ : PosReal) =
      ⟨(5 : ℝ) * r.1, mul_pos (by norm_num) r.2⟩ :=
    Subtype.ext (by dsimp [ps2048]; norm_num)
  rw [hsub5] at h5
  dsimp [ps2048, starkLegFrob, polarityMulPerm] at h5
  rw [h5p] at h5
  have h3 := adelicFlow_prime_reciprocity ps2048 ps2048_pos
    (starkLegFrob 2048) (starkLegFrob_comm 2048) 2 w r
  have h3p : starkLegPolarity 2048 3 = ⟨false, true⟩ := by decide
  have hsub3 :
      (⟨(ps2048 2 : ℝ) * r.1, mul_pos (Nat.cast_pos.mpr (ps2048_pos 2)) r.2⟩ : PosReal) =
      ⟨(3 : ℝ) * r.1, mul_pos (by norm_num) r.2⟩ :=
    Subtype.ext (by dsimp [ps2048]; norm_num)
  rw [hsub3] at h3
  dsimp [ps2048, starkLegFrob, polarityMulPerm] at h3
  rw [h3p] at h3
  exact ⟨hcond, hmix, h5, h3⟩

/-- Adelic-to-Galois map lifting `ℤ⁴` conductor-leg flows directly into `Gal(E_2048 / ℚ)`. -/
noncomputable def adelicGalois2048 (e : Fin 4 → ℤ) :
    AdjoinRoot (generalStarkPoly 2048) ≃ₐ[ℚ] AdjoinRoot (generalStarkPoly 2048) :=
  clinkToStark2048 (foldFrob ps2048 (starkLegFrob 2048) e 1)

theorem adelicGalois2048_laws :
    adelicGalois2048 (fun _ => 1) = AlgEquiv.refl ∧
    adelicGalois2048 (basisVec 0) = starkTower2048.sigmaT ∧
    adelicGalois2048 (basisVec 2) = starkTower2048.sigmaF ∧
    adelicGalois2048 (basisVec 0 + basisVec 2) =
      starkTower2048.sigmaT.trans starkTower2048.sigmaF := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold adelicGalois2048
    rw [foldFrob_2048_conductor]
    apply algEquiv_ext_alpha starkTower2048
    change (clinkToStarkGalois starkTower2048 1) starkTower2048.alpha =
      AlgEquiv.refl starkTower2048.alpha
    simp [clinkToStarkGalois]
  · unfold adelicGalois2048
    rw [foldFrob_basisVec]
    have h5 : starkLegPolarity 2048 5 = ⟨true, false⟩ := by decide
    dsimp [ps2048, starkLegFrob, polarityMulPerm]
    rw [h5, mul_one]
    apply algEquiv_ext_alpha starkTower2048
    change (clinkToStarkGalois starkTower2048 ⟨true, false⟩) starkTower2048.alpha =
      starkTower2048.sigmaT starkTower2048.alpha
    simp [clinkToStarkGalois]
  · unfold adelicGalois2048
    rw [foldFrob_basisVec]
    have h3 : starkLegPolarity 2048 3 = ⟨false, true⟩ := by decide
    dsimp [ps2048, starkLegFrob, polarityMulPerm]
    rw [h3, mul_one]
    apply algEquiv_ext_alpha starkTower2048
    change (clinkToStarkGalois starkTower2048 ⟨false, true⟩) starkTower2048.alpha =
      starkTower2048.sigmaF starkTower2048.alpha
    simp [clinkToStarkGalois]
  · unfold adelicGalois2048
    rw [foldFrob_2048_mixed_pair]
    dsimp [polarityMulPerm]
    rw [mul_one]
    apply algEquiv_ext_alpha starkTower2048
    change (clinkToStarkGalois starkTower2048 ⟨true, true⟩) starkTower2048.alpha =
      (starkTower2048.sigmaT.trans starkTower2048.sigmaF) starkTower2048.alpha
    simp [clinkToStarkGalois]

end AdelicSpecZFlow

#print axioms AdelicSpecZFlow.foldFrob_zero
#print axioms AdelicSpecZFlow.foldFrob_add
#print axioms AdelicSpecZFlow.adelicFlow_global_reciprocity
#print axioms AdelicSpecZFlow.adelicFlow_prime_reciprocity
#print axioms AdelicSpecZFlow.adelicFlow_nat_product_reciprocity
#print axioms AdelicSpecZFlow.directSum_arithDegree
#print axioms AdelicSpecZFlow.hn_slope_seesaw
#print axioms AdelicSpecZFlow.starkUnitBundle_degree_zero
#print axioms AdelicSpecZFlow.kodairaSpencer_hn_gap_gt_log_disc
#print axioms AdelicSpecZFlow.starkLegPolarity_neg
#print axioms AdelicSpecZFlow.starkLegPolarity_pos
#print axioms AdelicSpecZFlow.adelic_2048_reciprocity_law
#print axioms AdelicSpecZFlow.adelicGalois2048_laws
'''

p = Path("Imscribing/AbsoluteShtukaTower.lean")
s = p.read_text(encoding="utf-8")

if "/-! ## 21. `AdelicSpecZFlow`" in s:
    pat = re.compile(
        r"^/-! ## 21\.[^\n]*\n.*?(?=^end\s+Imscribing\.Millennium\.AbsoluteShtukaTower)",
        flags=re.MULTILINE | re.DOTALL,
    )
    s = pat.sub(SECTION_21_CLEAN + "\n\n", s, count=1)
else:
    idx = s.rfind("end Imscribing.Millennium.AbsoluteShtukaTower")
    assert idx != -1, "end namespace line not found"
    s = s[:idx].rstrip("\n") + "\n\n" + SECTION_21_CLEAN + "\n\n" + s[idx:]

p.write_text(s, encoding="utf-8")
print("Section 21 patched cleanly.")
