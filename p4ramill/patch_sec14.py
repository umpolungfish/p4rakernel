import re
from pathlib import Path

REQUIRED_IMPORT_14 = "import Mathlib.CategoryTheory.Monoidal.Types.Basic"

SECTION_14_CODE = r'''/-! ## 14. Archimedean Regulator, Abelianity, `TrilatticeShtuka` & Master Closure -/

private theorem type_hom_ext {X Y : Type} {f g : X ⟶ Y}
    (h : ∀ x : X, (ConcreteCategory.hom f) x = (ConcreteCategory.hom g) x) : f = g := by
  rw [← TypeCat.ofHom_eq f, ← TypeCat.ofHom_eq g]
  congr 1
  exact TypeCat.Fun.ext (funext h)

/-- Concrete `TrilatticeShtuka Type` instantiation on `BelnapVal`
    (`BelnapVal ⊗ BelnapVal = Sixteen3`). -/
def belnapShtuka : TrilatticeShtuka Type where
  carrier := BelnapVal
  mul := TypeCat.ofHom (fun p : BelnapVal ⊗ BelnapVal => sixteen3Mu (p.1, p.2))
  comul := TypeCat.ofHom (fun x : BelnapVal => ((sixteen3Delta x).1, (sixteen3Delta x).2))
  lossless := by
    apply type_hom_ext
    intro x
    simp only [CategoryTheory.types_comp_apply, TypeCat.ofHom_apply,
               CategoryTheory.types_id_apply]
    exact sixteen3_lossless x
  leg_asymmetry := by
    intro h
    have h_val := CategoryTheory.types_congr_hom h
      ((BelnapVal.t, BelnapVal.t) : BelnapVal ⊗ BelnapVal)
    have h_snd := congrArg (fun p : BelnapVal ⊗ BelnapVal => p.2) h_val
    simp only [CategoryTheory.types_comp_apply, TypeCat.ofHom_apply,
               CategoryTheory.types_id_apply, sixteen3Delta, sixteen3Mu,
               BelnapVal.parityRev] at h_snd
    exact BelnapVal.noConfusion h_snd

namespace BelnapVal

theorem leT_refl (a : BelnapVal) : a.leT a = true := by cases a <;> rfl
theorem leF_refl (a : BelnapVal) : a.leF a = true := by cases a <;> rfl
theorem leI_refl (a : BelnapVal) : a.leI a = true := by cases a <;> rfl

theorem leT_antisymm {a b : BelnapVal} (h1 : a.leT b = true) (h2 : b.leT a = true) :
    a = b := by
  cases a <;> cases b <;> revert h1 h2 <;> decide

theorem leF_antisymm {a b : BelnapVal} (h1 : a.leF b = true) (h2 : b.leF a = true) :
    a = b := by
  cases a <;> cases b <;> revert h1 h2 <;> decide

theorem leI_antisymm {a b : BelnapVal} (h1 : a.leI b = true) (h2 : b.leI a = true) :
    a = b := by
  cases a <;> cases b <;> revert h1 h2 <;> decide

theorem leT_trans {a b c : BelnapVal} (h1 : a.leT b = true) (h2 : b.leT c = true) :
    a.leT c = true := by
  cases a <;> cases b <;> cases c <;> revert h1 h2 <;> decide

theorem leF_trans {a b c : BelnapVal} (h1 : a.leF b = true) (h2 : b.leF c = true) :
    a.leF c = true := by
  cases a <;> cases b <;> cases c <;> revert h1 h2 <;> decide

theorem leI_trans {a b c : BelnapVal} (h1 : a.leI b = true) (h2 : b.leI c = true) :
    a.leI c = true := by
  cases a <;> cases b <;> cases c <;> revert h1 h2 <;> decide

end BelnapVal

namespace Sixteen3

theorem leT_refl (p : Sixteen3) : leT p p = true := by
  simp [leT, BelnapVal.leT_refl]

theorem leF_refl (p : Sixteen3) : leF p p = true := by
  simp [leF, BelnapVal.leF_refl]

theorem leI_refl (p : Sixteen3) : leI p p = true := by
  simp [leI, BelnapVal.leI_refl]

theorem leT_antisymm {p q : Sixteen3} (h1 : leT p q = true) (h2 : leT q p = true) :
    p = q := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  simp only [leT, Bool.and_eq_true] at h1 h2
  exact Prod.ext (BelnapVal.leT_antisymm h1.1 h2.1) (BelnapVal.leT_antisymm h1.2 h2.2)

theorem leF_antisymm {p q : Sixteen3} (h1 : leF p q = true) (h2 : leF q p = true) :
    p = q := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  simp only [leF, Bool.and_eq_true] at h1 h2
  exact Prod.ext (BelnapVal.leF_antisymm h1.1 h2.1) (BelnapVal.leF_antisymm h1.2 h2.2)

theorem leI_antisymm {p q : Sixteen3} (h1 : leI p q = true) (h2 : leI q p = true) :
    p = q := by
  rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
  simp only [leI, Bool.and_eq_true] at h1 h2
  exact Prod.ext (BelnapVal.leI_antisymm h1.1 h2.1) (BelnapVal.leI_antisymm h1.2 h2.2)

theorem leT_trans {p q r : Sixteen3} (h1 : leT p q = true) (h2 : leT q r = true) :
    leT p r = true := by
  simp only [leT, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨BelnapVal.leT_trans h1.1 h2.1, BelnapVal.leT_trans h1.2 h2.2⟩

theorem leF_trans {p q r : Sixteen3} (h1 : leF p q = true) (h2 : leF q r = true) :
    leF p r = true := by
  simp only [leF, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨BelnapVal.leF_trans h1.1 h2.1, BelnapVal.leF_trans h1.2 h2.2⟩

theorem leI_trans {p q r : Sixteen3} (h1 : leI p q = true) (h2 : leI q r = true) :
    leI p r = true := by
  simp only [leI, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨BelnapVal.leI_trans h1.1 h2.1, BelnapVal.leI_trans h1.2 h2.2⟩

theorem leI_void_bottom (p : Sixteen3) : leI void p = true := by
  rcases p with ⟨v1, v2⟩
  cases v1 <;> cases v2 <;> rfl

theorem leI_total_top (p : Sixteen3) : leI p total = true := by
  rcases p with ⟨v1, v2⟩
  cases v1 <;> cases v2 <;> rfl

end Sixteen3

/-- Transcendental Totality: `sixteen3Mu` is surjective onto `BelnapVal` and non-injective. -/
theorem sixteen3Mu_surjective_noninjective :
    (∀ x : BelnapVal, ∃ p : Sixteen3, sixteen3Mu p = x) ∧
    (∃ p q : Sixteen3, sixteen3Mu p = sixteen3Mu q ∧ p ≠ q) :=
  ⟨fun x => ⟨sixteen3Delta x, sixteen3_lossless x⟩,
   ⟨(.t, .neither), (.t, .f), rfl, by decide⟩⟩

/-- Direct bijection between `BelnapVal` and `Gal(E_2048/ℚ)`. -/
noncomputable def belnapEquivGalois2048 :
    BelnapVal ≃
      ((AdjoinRoot (generalStarkPoly 2048)) ≃ₐ[ℚ] (AdjoinRoot (generalStarkPoly 2048))) :=
  BelnapVal.equivWalkPolarity.trans clinkToStark2048.toEquiv

/-- Galois Abelianity across the entire tower `ConcreteStarkTowerField d E`. -/
theorem stark_galois_abelian {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) (g h : E ≃ₐ[ℚ] E) :
    g.trans h = h.trans g := by
  obtain ⟨a, rfl⟩ := clinkToStarkGalois_surjective S g
  obtain ⟨b, rfl⟩ := clinkToStarkGalois_surjective S h
  apply algEquiv_ext_alpha S
  rcases a with ⟨t1, f1⟩; rcases b with ⟨t2, f2⟩
  cases t1 <;> cases f1 <;> cases t2 <;> cases f2 <;>
  simp [clinkToStarkGalois, AlgEquiv.trans_apply, S.sigmaT_alpha, S.sigmaF_alpha, inv_neg]

theorem stark_galois_abelian_2048 :
    ∀ g h : AdjoinRoot (generalStarkPoly 2048) ≃ₐ[ℚ] AdjoinRoot (generalStarkPoly 2048),
      g.trans h = h.trans g :=
  stark_galois_abelian starkTower2048

theorem dual_galois_abelian {d a : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (Q : QuadraticDualFrame d a E) (g h : E ≃ₐ[ℚ] E) :
    g.trans h = h.trans g := by
  obtain ⟨p, rfl⟩ := dualDiagonalToGalois_surjective Q g
  obtain ⟨q, rfl⟩ := dualDiagonalToGalois_surjective Q h
  apply dualAlgEquiv_ext_alpha Q
  rcases p with ⟨⟨t1, f1⟩, _⟩; rcases q with ⟨⟨t2, f2⟩, _⟩
  cases t1 <;> cases t2 <;>
  simp [dualDiagonalToGalois, AlgEquiv.trans_apply, Q.sigmaTF_alpha, inv_neg]

/-- Algebraic Pell trace and minimal quadratic laws for `starkUnit S = α_d²`. -/
theorem starkUnit_add_inv {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    starkUnit S + (starkUnit S)⁻¹ = (d : E) - 1 := by
  unfold starkUnit
  rw [← inv_pow]
  exact StarkSubfieldTower.hsum S

theorem starkUnit_minpoly {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    starkUnit S ^ 2 - ((d : E) - 1) * starkUnit S + 1 = 0 := by
  unfold starkUnit
  linear_combination S.alpha_minpoly

theorem two_mul_starkUnit {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    2 * starkUnit S = ((d : E) - 1) + StarkSubfieldTower.delta S := by
  have h1 := StarkSubfieldTower.hsum S
  unfold starkUnit StarkSubfieldTower.delta
  linear_combination h1

theorem two_mul_sigmaT_starkUnit {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    2 * S.sigmaT (starkUnit S) = ((d : E) - 1) - StarkSubfieldTower.delta S := by
  have h1 := StarkSubfieldTower.hsum S
  unfold starkUnit StarkSubfieldTower.delta
  rw [map_pow, S.sigmaT_alpha]
  linear_combination h1

/-- Archimedean real embeddings `ε_d`, `ε'_d`, and `α_d = √ε_d` for all `d ≥ 4`. -/
noncomputable def epsilonReal (d : ℕ) : ℝ :=
  ((d : ℝ) - 1 + Real.sqrt (sicDiscriminant d)) / 2

noncomputable def epsilonConjReal (d : ℕ) : ℝ :=
  ((d : ℝ) - 1 - Real.sqrt (sicDiscriminant d)) / 2

noncomputable def alphaReal (d : ℕ) : ℝ :=
  Real.sqrt (epsilonReal d)

theorem sicDiscriminant_real_eq (d : ℕ) (hd : 4 ≤ d) :
    (sicDiscriminant d : ℝ) = ((d : ℝ) - 1) ^ 2 - 4 := by
  unfold sicDiscriminant
  have hsub : ((d - 3 : ℕ) : ℝ) = (d : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  push_cast
  rw [hsub]
  ring

theorem sicDiscriminant_real_pos (d : ℕ) (hd : 4 ≤ d) :
    (0 : ℝ) < (sicDiscriminant d : ℝ) := by
  rw [sicDiscriminant_real_eq d hd]
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

theorem sqrt_sicDiscriminant_bounds (d : ℕ) (hd : 4 ≤ d) :
    (d : ℝ) - 3 < Real.sqrt (sicDiscriminant d) ∧
    Real.sqrt (sicDiscriminant d) < (d : ℝ) - 1 := by
  have hpos : (0 : ℝ) ≤ (sicDiscriminant d : ℝ) := le_of_lt (sicDiscriminant_real_pos d hd)
  have hsq : (Real.sqrt (sicDiscriminant d)) ^ 2 = ((d : ℝ) - 1) ^ 2 - 4 := by
    rw [Real.sq_sqrt hpos, sicDiscriminant_real_eq d hd]
  have hnn : 0 ≤ Real.sqrt (sicDiscriminant d) := Real.sqrt_nonneg _
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨?_, ?_⟩
  · by_contra hle
    have h1 : Real.sqrt (sicDiscriminant d) ≤ (d : ℝ) - 3 := le_of_not_gt hle
    nlinarith
  · by_contra hle
    have h1 : (d : ℝ) - 1 ≤ Real.sqrt (sicDiscriminant d) := le_of_not_gt hle
    nlinarith

theorem epsilonReal_mul_conj (d : ℕ) (hd : 4 ≤ d) :
    epsilonReal d * epsilonConjReal d = 1 := by
  have hpos : (0 : ℝ) ≤ (sicDiscriminant d : ℝ) := le_of_lt (sicDiscriminant_real_pos d hd)
  have hsq : (Real.sqrt (sicDiscriminant d)) ^ 2 = ((d : ℝ) - 1) ^ 2 - 4 := by
    rw [Real.sq_sqrt hpos, sicDiscriminant_real_eq d hd]
  unfold epsilonReal epsilonConjReal
  calc (((d : ℝ) - 1 + Real.sqrt (sicDiscriminant d)) / 2) *
       (((d : ℝ) - 1 - Real.sqrt (sicDiscriminant d)) / 2)
      = (((d : ℝ) - 1) ^ 2 - (Real.sqrt (sicDiscriminant d)) ^ 2) / 4 := by ring
    _ = (((d : ℝ) - 1) ^ 2 - (((d : ℝ) - 1) ^ 2 - 4)) / 4 := by rw [hsq]
    _ = 1 := by ring

theorem epsilonReal_add_conj (d : ℕ) :
    epsilonReal d + epsilonConjReal d = (d : ℝ) - 1 := by
  unfold epsilonReal epsilonConjReal
  ring

theorem epsilonReal_bounds (d : ℕ) (hd : 4 ≤ d) :
    (d : ℝ) - 2 < epsilonReal d ∧ epsilonReal d < (d : ℝ) - 1 := by
  rcases sqrt_sicDiscriminant_bounds d hd with ⟨hlo, hhi⟩
  unfold epsilonReal
  constructor <;> linarith

theorem epsilonConjReal_bounds (d : ℕ) (hd : 4 ≤ d) :
    1 / ((d : ℝ) - 1) < epsilonConjReal d ∧ epsilonConjReal d < 1 / ((d : ℝ) - 2) := by
  have hm : epsilonReal d * epsilonConjReal d = 1 := epsilonReal_mul_conj d hd
  rcases epsilonReal_bounds d hd with ⟨he1, he2⟩
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd2 : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have he_pos : 0 < epsilonReal d := by linarith
  have hc_pos : 0 < epsilonConjReal d := by nlinarith
  have hmul1 : ((d : ℝ) - 1) * (1 / ((d : ℝ) - 1)) = 1 := by
    rw [one_div, mul_inv_cancel₀ (ne_of_gt hd1)]
  have hmul2 : ((d : ℝ) - 2) * (1 / ((d : ℝ) - 2)) = 1 := by
    rw [one_div, mul_inv_cancel₀ (ne_of_gt hd2)]
  refine ⟨?_, ?_⟩
  · by_contra hle
    have : epsilonConjReal d ≤ 1 / ((d : ℝ) - 1) := le_of_not_gt hle
    nlinarith
  · by_contra hle
    have : 1 / ((d : ℝ) - 2) ≤ epsilonConjReal d := le_of_not_gt hle
    nlinarith

theorem epsilonReal_log_pos (d : ℕ) (hd : 4 ≤ d) :
    0 < Real.log (epsilonReal d) := by
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have he := (epsilonReal_bounds d hd).1
  exact Real.log_pos (by linarith)

theorem alphaReal_sq (d : ℕ) (hd : 4 ≤ d) :
    alphaReal d ^ 2 = epsilonReal d := by
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have he : 0 ≤ epsilonReal d := by
    have := (epsilonReal_bounds d hd).1
    linarith
  exact Real.sq_sqrt he

theorem alphaReal_minpoly (d : ℕ) (hd : 4 ≤ d) :
    alphaReal d ^ 4 - ((d : ℝ) - 1) * alphaReal d ^ 2 + 1 = 0 := by
  have hsq : alphaReal d ^ 2 = epsilonReal d := alphaReal_sq d hd
  have hquad : epsilonReal d ^ 2 - ((d : ℝ) - 1) * epsilonReal d + 1 = 0 := by
    have hm := epsilonReal_mul_conj d hd
    have ha := epsilonReal_add_conj d
    linear_combination -hm + epsilonReal d * ha
  calc alphaReal d ^ 4 - ((d : ℝ) - 1) * alphaReal d ^ 2 + 1
      = (alphaReal d ^ 2) ^ 2 - ((d : ℝ) - 1) * (alphaReal d ^ 2) + 1 := by ring
    _ = epsilonReal d ^ 2 - ((d : ℝ) - 1) * epsilonReal d + 1 := by rw [hsq]
    _ = 0 := hquad

theorem log_alphaReal (d : ℕ) (hd : 4 ≤ d) :
    Real.log (alphaReal d) = Real.log (epsilonReal d) / 2 := by
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have he : 0 ≤ epsilonReal d := by
    have := (epsilonReal_bounds d hd).1
    linarith
  exact Real.log_sqrt he

private theorem eval_alphaReal_2048 :
    eval₂ (↑(Algebra.ofId ℚ ℝ)) (alphaReal 2048) (generalStarkPoly 2048) = 0 := by
  have h_ofId : (↑(Algebra.ofId ℚ ℝ) : ℚ →+* ℝ) = algebraMap ℚ ℝ := by ext r; rfl
  rw [h_ofId, ← Polynomial.aeval_def, aeval_generalStarkPoly]
  exact alphaReal_minpoly 2048 (by decide)

/-- Explicit archimedean `ℚ`-algebra embedding `E_2048 = ℚ(√ε_2048) →ₐ[ℚ] ℝ`. -/
noncomputable def realEmbedding2048 : AdjoinRoot (generalStarkPoly 2048) →ₐ[ℚ] ℝ :=
  AdjoinRoot.liftAlgHom (generalStarkPoly 2048)
    (Algebra.ofId ℚ ℝ) (alphaReal 2048) eval_alphaReal_2048

theorem realEmbedding2048_alpha :
    realEmbedding2048 starkTower2048.alpha = alphaReal 2048 :=
  AdjoinRoot.liftAlgHom_root (generalStarkPoly 2048) _ (alphaReal 2048) eval_alphaReal_2048

theorem realEmbedding2048_starkUnit :
    realEmbedding2048 (starkUnit starkTower2048) = epsilonReal 2048 := by
  unfold starkUnit
  rw [map_pow, realEmbedding2048_alpha]
  exact alphaReal_sq 2048 (by decide)

/-- Top-level odd prime leg lists at `d = 4` and `d = 2048`. -/
theorem shtukaOddLegs_4_eq : shtukaOddLegs 4 = [5] := by
  unfold shtukaOddLegs negShiftLegs posShiftLegs
  rw [show 4 - 3 = 1 from rfl, show 4 + 1 = 5 from rfl,
      Nat.primeFactorsList_one, Nat.primeFactorsList_prime Nat.prime_five]
  decide

theorem shtukaOddLegs_2048_eq : shtukaOddLegs 2048 = [5, 409, 3, 683] := by
  unfold shtukaOddLegs negShiftLegs posShiftLegs
  rw [show 2048 - 3 = 5 * 409 from rfl, show 2048 + 1 = 3 * 683 from rfl,
      primeFactorsList_mul_of_primes Nat.prime_five (by norm_num) (by norm_num),
      primeFactorsList_mul_of_primes Nat.prime_three (by norm_num) (by norm_num)]
  decide

/-- Unconditional Gauss 2-torsion genus bound `8 ∣ |Cl⁺(F_2048)|` at `d = 2048`. -/
theorem genus_bound_2048 {ClPlus : Type} [CommGroup ClPlus] [Fintype ClPlus]
    (G : NarrowClassGroupData 2048 ClPlus) :
    8 ∣ Fintype.card ClPlus ∧ 8 ≤ Fintype.card ClPlus := by
  have h_sq_list : shtukaSquarefreeCore 2048 = [5, 409, 3, 683] := by
    unfold shtukaSquarefreeCore
    rw [shtukaOddLegs_2048_eq]
    simp
  have h_sqfree : ∀ p ∈ shtukaSquarefreeCore 2048, (shtukaOddLegs 2048).count p = 1 := by
    rw [h_sq_list, shtukaOddLegs_2048_eq]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  have h_base := squarefree_core_genus_bound (by decide) ⟨1024, rfl⟩ h_sqfree G
  have h_len : 2 ^ ((shtukaSquarefreeCore 2048).length - 1) = 8 := by
    rw [h_sq_list]
    simp
  rwa [h_len] at h_base

theorem genus_bound_4 {ClPlus : Type} [CommGroup ClPlus] [Fintype ClPlus]
    (G : NarrowClassGroupData 4 ClPlus) :
    1 ∣ Fintype.card ClPlus ∧ 1 ≤ Fintype.card ClPlus := by
  have h_sq_list : shtukaSquarefreeCore 4 = [5] := by
    unfold shtukaSquarefreeCore
    rw [shtukaOddLegs_4_eq]
    simp
  have h_sqfree : ∀ p ∈ shtukaSquarefreeCore 4, (shtukaOddLegs 4).count p = 1 := by
    rw [h_sq_list, shtukaOddLegs_4_eq]
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    decide
  have h_base := squarefree_core_genus_bound (by decide) ⟨2, rfl⟩ h_sqfree G
  have h_len : 2 ^ ((shtukaSquarefreeCore 4).length - 1) = 1 := by
    rw [h_sq_list]
    simp
  rwa [h_len] at h_base

/-- **Master Closure at `d = 2048`**: unifies Algebraic, Galois, Arithmetic, Analytic,
    and Geometric + `SIXTEEN_3` invariants in a single kernel-checked theorem. -/
theorem absolute_shtuka_master_closure_2048
    (L_deriv_zero : ℝ) (chi : ℕ → ℝ)
    (h_kronecker_limit : kroneckerLogSineSum 4190205 chi = 2 * L_deriv_zero)
    (h_log_sine_eval :
      kroneckerLogSineSum 4190205 chi = 2 * 64 * Real.log (epsilonReal 2048)) :
    (epsilonReal 2048 * epsilonConjReal 2048 = 1 ∧
     epsilonReal 2048 + epsilonConjReal 2048 = (2047 : ℝ) ∧
     (2046 : ℝ) < epsilonReal 2048 ∧ epsilonReal 2048 < (2047 : ℝ) ∧
     (1 / 2047 : ℝ) < epsilonConjReal 2048 ∧ epsilonConjReal 2048 < (1 / 2046 : ℝ) ∧
     realEmbedding2048 (starkUnit starkTower2048) = epsilonReal 2048) ∧
    ((∀ g h : AdjoinRoot (generalStarkPoly 2048) ≃ₐ[ℚ]
               AdjoinRoot (generalStarkPoly 2048), g.trans h = h.trans g) ∧
     Nat.card (AdjoinRoot (generalStarkPoly 2048) ≃ₐ[ℚ]
               AdjoinRoot (generalStarkPoly 2048)) = 4 ∧
     Nat.card (starkDiagonalRange starkTower2048) = 2) ∧
    (sicDiscriminant 2048 = 4190205 ∧ sicDiscriminant 2048 % 4 = 1 ∧
     shtukaOddLegs 2048 = [5, 409, 3, 683] ∧
     (∀ {ClPlus : Type} [CommGroup ClPlus] [Fintype ClPlus],
        NarrowClassGroupData 2048 ClPlus →
        8 ∣ Fintype.card ClPlus ∧ 8 ≤ Fintype.card ClPlus) ∧
     64 = 16 * 4) ∧
    (sicResidueFactor 2048 = 0 ∧
     L_deriv_zero = 64 * Real.log (epsilonReal 2048) ∧
     L_deriv_zero = 128 * Real.log (alphaReal 2048) ∧
     0 < Real.log (epsilonReal 2048)) ∧
    ((4 : ℕ) ^ 11 = 2048 ^ 2 ∧
     belnapShtuka.comul ≫ belnapShtuka.mul = 𝟙 belnapShtuka.carrier ∧
     belnapShtuka.mul ≫ belnapShtuka.comul ≠
       𝟙 (belnapShtuka.carrier ⊗ belnapShtuka.carrier)) := by
  have hm := epsilonReal_mul_conj 2048 (by decide)
  have ha := epsilonReal_add_conj 2048
  norm_num at ha
  rcases epsilonReal_bounds 2048 (by decide) with ⟨he1, he2⟩
  norm_num at he1 he2
  rcases epsilonConjReal_bounds 2048 (by decide) with ⟨hc1, hc2⟩
  norm_num at hc1 hc2
  have hper := shtuka_period_closure L_deriv_zero (epsilonReal 2048) chi
    h_kronecker_limit h_log_sine_eval
  have hlog_eq := log_alphaReal 2048 (by decide)
  have hlog_alpha : L_deriv_zero = 128 * Real.log (alphaReal 2048) := by linarith
  have hpar := (discriminant_parity_split 2048 (by decide)).1 ⟨1024, rfl⟩
  refine ⟨⟨hm, ha, he1, he2, hc1, hc2, realEmbedding2048_starkUnit⟩,
          ⟨stark_galois_abelian_2048, galois_card_2048, starkDiagonalRange_card_2048⟩,
          ⟨by decide, hpar, shtukaOddLegs_2048_eq, fun G => genus_bound_2048 G, by decide⟩,
          ⟨sic_residue_cancellation 2048, hper, hlog_alpha, epsilonReal_log_pos 2048 (by decide)⟩,
          ⟨by decide, belnapShtuka.lossless, belnapShtuka.leg_asymmetry⟩⟩

#print axioms belnapShtuka
#print axioms Sixteen3.leT_trans
#print axioms Sixteen3.leF_trans
#print axioms Sixteen3.leI_trans
#print axioms sixteen3Mu_surjective_noninjective
#print axioms stark_galois_abelian
#print axioms dual_galois_abelian
#print axioms starkUnit_minpoly
#print axioms epsilonReal_mul_conj
#print axioms epsilonReal_bounds
#print axioms epsilonConjReal_bounds
#print axioms realEmbedding2048_starkUnit
#print axioms genus_bound_2048
#print axioms absolute_shtuka_master_closure_2048
'''

p = Path("Imscribing/AbsoluteShtukaTower.lean")
s = p.read_text(encoding="utf-8")

if REQUIRED_IMPORT_14 not in s:
    ms = list(re.finditer(r"^import\s+[^\n]+$", s, flags=re.M))
    assert ms, "No import lines found"
    pos = ms[-1].end()
    s = s[:pos] + "\n" + REQUIRED_IMPORT_14 + s[pos:]

if "/-! ## 14. Archimedean Regulator" in s:
    pat = re.compile(
        r"^/-! ## 14\.[^\n]*\n.*?(?=^end\s+Imscribing\.Millennium\.AbsoluteShtukaTower)",
        flags=re.MULTILINE | re.DOTALL,
    )
    s = pat.sub(SECTION_14_CODE + "\n\n", s, count=1)
else:
    idx = s.rfind("end Imscribing.Millennium.AbsoluteShtukaTower")
    assert idx != -1, "end namespace line not found"
    s = s[:idx].rstrip("\n") + "\n\n" + SECTION_14_CODE + "\n\n" + s[idx:]

p.write_text(s, encoding="utf-8")
print("Section 14 patched successfully.")
