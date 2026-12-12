import re
from pathlib import Path

SECTION_20_CLEAN = r'''/-! ## 20. `SpecZFlowShtuka`: Fargues–Scholze Flow Quotient, Moving Legs & `detDegree` -/

namespace SpecZFlowShtuka

/-- Strict positive reals `ℝ_{>0}` supporting the multiplicative `Spec ℤ` scaling flow. -/
abbrev PosReal := { r : ℝ // 0 < r }

/-- Discrete `ℤ`-action of `(φ_p × p⁻¹)^n` on `X × ℝ_{>0}`. -/
def zFlowStep {X : Type*} (φ : Equiv.Perm X) (p : ℕ) (hp : 0 < p) (n : ℤ)
    (z : X × PosReal) : X × PosReal :=
  ((φ ^ n) z.1,
   ⟨(p : ℝ) ^ (-n) * z.2.1, mul_pos (zpow_pos (Nat.cast_pos.mpr hp) _) z.2.2⟩)

theorem zFlowStep_zero {X : Type*} (φ : Equiv.Perm X) (p : ℕ) (hp : 0 < p)
    (z : X × PosReal) : zFlowStep φ p hp 0 z = z := by
  apply Prod.ext
  · simp [zFlowStep]
  · apply Subtype.ext
    simp [zFlowStep]

theorem zFlowStep_add {X : Type*} (φ : Equiv.Perm X) (p : ℕ) (hp : 0 < p)
    (m n : ℤ) (z : X × PosReal) :
    zFlowStep φ p hp (m + n) z = zFlowStep φ p hp m (zFlowStep φ p hp n z) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply Prod.ext
  · dsimp only [zFlowStep]
    rw [zpow_add]
    rfl
  · apply Subtype.ext
    dsimp only [zFlowStep]
    rw [neg_add, zpow_add₀ hp_ne, mul_assoc]

def ffFlowRel (X : Type*) (φ : Equiv.Perm X) (p : ℕ) (hp : 0 < p)
    (a b : X × PosReal) : Prop :=
  ∃ n : ℤ, zFlowStep φ p hp n a = b

def ffFlowSetoid (X : Type*) (φ : Equiv.Perm X) (p : ℕ) (hp : 0 < p) :
    Setoid (X × PosReal) where
  r := ffFlowRel X φ p hp
  iseqv :=
    { refl := fun a => ⟨0, zFlowStep_zero φ p hp a⟩
      symm := by
        rintro a b ⟨n, rfl⟩
        refine ⟨-n, ?_⟩
        rw [← zFlowStep_add, neg_add_cancel, zFlowStep_zero]
      trans := by
        rintro a b c ⟨m, rfl⟩ ⟨n, rfl⟩
        exact ⟨n + m, zFlowStep_add φ p hp n m a⟩ }

/-- Scholze–Fargues–Fontaine local flow curve `(X × ℝ_{>0}) / (φ_p × p⁻¹)^ℤ`. -/
def FFFlowCurve (X : Type*) (φ : Equiv.Perm X) (p : ℕ) (hp : 0 < p) : Type _ :=
  Quotient (ffFlowSetoid X φ p hp)

/-- **Frobenius–Scaling Identification**: in `FFFlowCurve X φ p`, rescaling the norm coordinate
    by `p` identifies identically with applying Frobenius `φ` on `X`. -/
theorem ffFlow_frob_eq_scale (X : Type*) (φ : Equiv.Perm X) (p : ℕ) (hp : 0 < p)
    (x : X) (r : PosReal) :
    (Quotient.mk (ffFlowSetoid X φ p hp)
      (x, ⟨(p : ℝ) * r.1, mul_pos (Nat.cast_pos.mpr hp) r.2⟩)) =
    Quotient.mk (ffFlowSetoid X φ p hp) (φ x, r) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine Quotient.sound ⟨1, ?_⟩
  apply Prod.ext
  · dsimp only [zFlowStep]; rw [zpow_one]
  · apply Subtype.ext
    dsimp only [zFlowStep]
    rw [zpow_neg, zpow_one, ← mul_assoc, inv_mul_cancel₀ hp_ne, one_mul]

theorem ffFlow_frob_zpow (X : Type*) (φ : Equiv.Perm X) (p : ℕ) (hp : 0 < p)
    (n : ℤ) (x : X) (r : PosReal) :
    (Quotient.mk (ffFlowSetoid X φ p hp)
      (x, ⟨(p : ℝ) ^ n * r.1, mul_pos (zpow_pos (Nat.cast_pos.mpr hp) n) r.2⟩)) =
    Quotient.mk (ffFlowSetoid X φ p hp) ((φ ^ n) x, r) := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine Quotient.sound ⟨n, ?_⟩
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    dsimp only [zFlowStep]
    rw [← mul_assoc, ← zpow_add₀ hp_ne, neg_add_cancel, zpow_zero, one_mul]

/-- **Moving-Leg Obstruction (`Scholze / Ulam`)**: any nonempty subset `L ⊆ ℝ_{>0}` fixed
    by the multiplicative `ℝ_{>0}`-flow equals `Set.univ`; hence every nontrivial proper
    modification leg must move with the flow. -/
theorem posReal_invariant_leg_eq_univ (L : Set PosReal) (hne : L.Nonempty)
    (hinv : ∀ t r : PosReal, r ∈ L → (⟨t.1 * r.1, mul_pos t.2 r.2⟩ : PosReal) ∈ L) :
    L = Set.univ := by
  rcases hne with ⟨r₀, hr₀⟩
  ext r
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  let t : PosReal := ⟨r.1 / r₀.1, div_pos r.2 r₀.2⟩
  have heq : (⟨t.1 * r₀.1, mul_pos t.2 r₀.2⟩ : PosReal) = r := by
    apply Subtype.ext
    exact div_mul_cancel₀ r.1 (ne_of_gt r₀.2)
  rw [← heq]
  exact hinv t r₀ hr₀

theorem moving_leg_necessity (L : Set PosReal) (hne : L.Nonempty) (hprop : L ≠ Set.univ) :
    ∃ t r : PosReal, r ∈ L ∧ (⟨t.1 * r.1, mul_pos t.2 r.2⟩ : PosReal) ∉ L := by
  by_contra h
  push_neg at h
  exact hprop (posReal_invariant_leg_eq_univ L hne h)

/-- Monotonicity of the Stark flow parameter `d ↦ ε_d` across `d ≥ 4`:
    moving the level parameter strictly increases the regulator and shifts the disjoint legs. -/
theorem epsilonReal_strictMono {d₁ d₂ : ℕ} (hd₁ : 4 ≤ d₁) (hlt : d₁ < d₂) :
    epsilonReal d₁ < epsilonReal d₂ := by
  have hd₂ : 4 ≤ d₂ := by omega
  have h1 := (epsilonReal_bounds d₁ hd₁).2
  have h2 := (epsilonReal_bounds d₂ hd₂).1
  have hstep : (d₁ : ℝ) + 1 ≤ (d₂ : ℝ) := by exact_mod_cast hlt
  linarith

theorem log_epsilonReal_strictMono {d₁ d₂ : ℕ} (hd₁ : 4 ≤ d₁) (hlt : d₁ < d₂) :
    Real.log (epsilonReal d₁) < Real.log (epsilonReal d₂) := by
  have h1_pos : 0 < epsilonReal d₁ := by
    have := (epsilonReal_bounds d₁ hd₁).1
    have hd1R : (4 : ℝ) ≤ d₁ := by exact_mod_cast hd₁
    linarith
  exact Real.log_lt_log h1_pos (epsilonReal_strictMono hd₁ hlt)

/-- Adelic determinant degree `detDegree(I, W) = log I - ∑ σ, log W_σ`. -/
noncomputable def detDegree {ι : Type*} (s : Finset ι) (I : ℝ) (W : ι → ℝ) : ℝ :=
  Real.log I - ∑ σ ∈ s, Real.log (W σ)

/-- **Product-Formula Gauge Invariance (`detDegree`)**:
    scaling generators by `c` multiplies the finite index by `∏ σ, c σ` and each local
    Archimedean norm by `c σ`, leaving `detDegree` invariant. -/
theorem detDegree_product_formula_invariant {ι : Type*} (s : Finset ι)
    (I : ℝ) (hI : 0 < I) (W c : ι → ℝ)
    (hW : ∀ σ ∈ s, 0 < W σ) (hc : ∀ σ ∈ s, 0 < c σ) :
    detDegree s ((∏ σ ∈ s, c σ) * I) (fun σ => c σ * W σ) = detDegree s I W := by
  unfold detDegree
  have hprod_pos : 0 < ∏ σ ∈ s, c σ := Finset.prod_pos hc
  rw [Real.log_mul (ne_of_gt hprod_pos) (ne_of_gt hI)]
  rw [Real.log_prod]
  · have hsum : (∑ σ ∈ s, Real.log (c σ * W σ)) =
        (∑ σ ∈ s, Real.log (c σ)) + ∑ σ ∈ s, Real.log (W σ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro σ hσ
      exact Real.log_mul (ne_of_gt (hc σ hσ)) (ne_of_gt (hW σ hσ))
    rw [hsum]
    ring
  · exact fun σ hσ => ne_of_gt (hc σ hσ)

/-- Specializing `detDegree` invariance to the Stark unit `ε_d` on `Bool` (`{id, σ_T}`):
    since `ε_d · ε'_d = 1`, multiplying by `ε_d` leaves finite index `I` and `detDegree` fixed. -/
theorem detDegree_starkUnit_invariant (d : ℕ) (hd : 4 ≤ d)
    (I : ℝ) (hI : 0 < I) (W : Bool → ℝ) (hW : ∀ b ∈ (Finset.univ : Finset Bool), 0 < W b) :
    let c : Bool → ℝ := fun b => if b then epsilonReal d else epsilonConjReal d
    detDegree Finset.univ I (fun b => c b * W b) = detDegree Finset.univ I W := by
  intro c
  have hc : ∀ b ∈ (Finset.univ : Finset Bool), 0 < c b := by
    intro b _
    cases b
    · dsimp only [c]; rw [if_neg Bool.false_ne_true]
      exact SpecZShtukaBridge.epsilonConjReal_pos d hd
    · have := (epsilonReal_bounds d hd).1
      have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
      dsimp only [c]; rw [if_pos rfl]; linarith
  have hprod : (∏ b ∈ (Finset.univ : Finset Bool), c b) = 1 := by
    have huniv : (Finset.univ : Finset Bool) = insert true {false} := by decide
    rw [huniv, Finset.prod_insert (by decide), Finset.prod_singleton]
    dsimp only [c]
    rw [if_pos rfl, if_neg Bool.false_ne_true]
    exact epsilonReal_mul_conj d hd
  have hmul : (∏ b ∈ (Finset.univ : Finset Bool), c b) * I = I := by
    rw [hprod, one_mul]
  have hinv := detDegree_product_formula_invariant Finset.univ I hI W c hW hc
  rwa [hmul] at hinv

/-- **Mumford–Noether `κ = λ₂ - λ₁ = ω²` Identity** (`λ₂ = 13λ₁ - δ`, `12λ₁ = ω² + δ`). -/
theorem mumford_noether_kappa {A : Type*} [AddCommGroup A]
    (lambda1 lambda2 deltaNode omegaSq : A)
    (hmum : lambda2 = (13 : ℕ) • lambda1 - deltaNode)
    (hnoe : (12 : ℕ) • lambda1 = omegaSq + deltaNode) :
    lambda2 - lambda1 = omegaSq := by
  have h13 : (13 : ℕ) • lambda1 = (12 : ℕ) • lambda1 + lambda1 := by
    rw [show (13 : ℕ) = 12 + 1 from rfl, add_nsmul, one_nsmul]
  rw [hmum, h13, hnoe]
  abel

theorem noether_twelve_residue (d : ℝ) :
    (12 : ℝ) * (-1 / 12 : ℝ) * (d / (d + 1)) + (d / (d + 1)) = 0 := by
  linear_combination sic_residue_cancellation d

/-- Belnap parity permutation `t ↔ f` underlying `sixteen3Delta` and `FFFlowCurve`. -/
def belnapParityPerm : Equiv.Perm BelnapVal where
  toFun := BelnapVal.parityRev
  invFun := BelnapVal.parityRev
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

/-- Unified `Spec ℤ`-Shtuka Flow Bundle integrating Fargues–Scholze flow quotients,
    moving-leg obstruction, `TrilatticeShtuka`, `SpecZShtukaData`, `detDegree`, and `κ = ω²`. -/
structure SpecZFlowShtukaBundle (d : ℕ) (E : Type*) [Field E] [Algebra ℚ E] where
  plectic : SpecZShtukaBridge.SpecZShtukaData d E
  frobScale2 : ∀ x : BelnapVal, ∀ r : PosReal,
    Quotient.mk (ffFlowSetoid BelnapVal belnapParityPerm 2 (by decide))
      (x, ⟨(2 : ℝ) * r.1, mul_pos (by norm_num) r.2⟩) =
    Quotient.mk (ffFlowSetoid BelnapVal belnapParityPerm 2 (by decide))
      (belnapParityPerm x, r)
  movingLeg : ∀ L : Set PosReal, L.Nonempty → L ≠ Set.univ →
    ∃ t r : PosReal, r ∈ L ∧ (⟨t.1 * r.1, mul_pos t.2 r.2⟩ : PosReal) ∉ L
  detDegInvariant : ∀ (I : ℝ) (_ : 0 < I) (W : Bool → ℝ),
    (∀ b ∈ (Finset.univ : Finset Bool), 0 < W b) →
    detDegree Finset.univ I
      (fun b => (if b then epsilonReal d else epsilonConjReal d) * W b) =
    detDegree Finset.univ I W
  kappaEqOmegaSq : ∀ {A : Type} [AddCommGroup A] (λ₁ λ₂ δ ω₂ : A),
    λ₂ = (13 : ℕ) • λ₁ - δ → (12 : ℕ) • λ₁ = ω₂ + δ → λ₂ - λ₁ = ω₂

/-- Concrete `SpecZFlowShtukaBundle` realization at `d = 2048` (`E_2048 = ℚ(√ε_2048)`). -/
noncomputable def specZFlowShtuka2048 :
    SpecZFlowShtukaBundle 2048 (AdjoinRoot (generalStarkPoly 2048)) where
  plectic := SpecZShtukaBridge.shtukaPlectic2048
  frobScale2 := ffFlow_frob_eq_scale BelnapVal belnapParityPerm 2 (by decide)
  movingLeg := moving_leg_necessity
  detDegInvariant := fun I hI W hW => detDegree_starkUnit_invariant 2048 (by decide) I hI W hW
  kappaEqOmegaSq := fun λ₁ λ₂ δ ω₂ hm hn => mumford_noether_kappa λ₁ λ₂ δ ω₂ hm hn

theorem specZ_shtuka_tower_verified_2048 :
    specZFlowShtuka2048.plectic.shtuka.comul ≫ specZFlowShtuka2048.plectic.shtuka.mul =
      𝟙 specZFlowShtuka2048.plectic.shtuka.carrier ∧
    specZFlowShtuka2048.plectic.negLegs.prod * specZFlowShtuka2048.plectic.posLegs.prod =
      4190205 ∧
    (specZFlowShtuka2048.plectic.ksGen) ^ 2 = 4190205 ∧
    Real.log (epsilonReal 2048) + Real.log (epsilonConjReal 2048) = 0 ∧
    epsilonReal 4 < epsilonReal 2048 := by
  have hprod := specZFlowShtuka2048.plectic.legsProd
  have hks := specZFlowShtuka2048.plectic.ks_sq
  have hdisc : sicDiscriminant 2048 = 4190205 := by decide
  rw [hdisc] at hprod hks
  norm_num at hks
  exact ⟨specZFlowShtuka2048.plectic.shtuka.lossless,
         hprod, hks, specZFlowShtuka2048.plectic.productBalance,
         epsilonReal_strictMono (by decide) (by decide)⟩

end SpecZFlowShtuka

#print axioms SpecZFlowShtuka.ffFlow_frob_eq_scale
#print axioms SpecZFlowShtuka.ffFlow_frob_zpow
#print axioms SpecZFlowShtuka.posReal_invariant_leg_eq_univ
#print axioms SpecZFlowShtuka.moving_leg_necessity
#print axioms SpecZFlowShtuka.epsilonReal_strictMono
#print axioms SpecZFlowShtuka.detDegree_product_formula_invariant
#print axioms SpecZFlowShtuka.detDegree_starkUnit_invariant
#print axioms SpecZFlowShtuka.mumford_noether_kappa
#print axioms SpecZFlowShtuka.specZFlowShtuka2048
#print axioms SpecZFlowShtuka.specZ_shtuka_tower_verified_2048
'''

p = Path("Imscribing/AbsoluteShtukaTower.lean")
s = p.read_text(encoding="utf-8")

# 1. Fix lines 3856 & 3867 in Section 19 (`linarith` -> `linear_combination h`)
old_u = """theorem unitPolyDeriv_starkUnit {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    unitPolyDeriv d (starkUnit S) = StarkSubfieldTower.delta S := by
  unfold unitPolyDeriv
  have h := two_mul_starkUnit S
  linarith"""
new_u = """theorem unitPolyDeriv_starkUnit {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    unitPolyDeriv d (starkUnit S) = StarkSubfieldTower.delta S := by
  unfold unitPolyDeriv
  have h := two_mul_starkUnit S
  linear_combination h"""
assert s.count(old_u) == 1, f"old_u count={s.count(old_u)}"
s = s.replace(old_u, new_u, 1)

old_b = "have hks : 2 * S.alpha ^ 2 - ((d : E) - 1) = StarkSubfieldTower.delta S := by linarith"
new_b = "have hks : 2 * S.alpha ^ 2 - ((d : E) - 1) = StarkSubfieldTower.delta S := by\n    linear_combination h"
assert s.count(old_b) == 1, f"old_b count={s.count(old_b)}"
s = s.replace(old_b, new_b, 1)

# 2. Insert/replace Section 20
if "/-! ## 20. `SpecZFlowShtuka`" in s:
    pat = re.compile(
        r"^/-! ## 20\.[^\n]*\n.*?(?=^end\s+Imscribing\.Millennium\.AbsoluteShtukaTower)",
        flags=re.MULTILINE | re.DOTALL,
    )
    s = pat.sub(SECTION_20_CLEAN + "\n\n", s, count=1)
else:
    idx = s.rfind("end Imscribing.Millennium.AbsoluteShtukaTower")
    assert idx != -1, "end namespace line not found"
    s = s[:idx].rstrip("\n") + "\n\n" + SECTION_20_CLEAN + "\n\n" + s[idx:]

p.write_text(s, encoding="utf-8")
print("Section 19 fixed + Section 20 patched cleanly.")
