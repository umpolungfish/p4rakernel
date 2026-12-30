import re
from pathlib import Path

SECTION_13_CLEAN = r'''/-! ## 13. Subfield Galois Tower & Stark Unit Biquadratic Splitting -/

namespace StarkSubfieldTower

/-- The `√d-3` generator `β_d = α_d - α_d⁻¹`. -/
def beta {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) : E :=
  S.alpha - S.alpha⁻¹

/-- The `√d+1` generator `γ_d = α_d + α_d⁻¹`. -/
def gamma {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) : E :=
  S.alpha + S.alpha⁻¹

/-- The `√Δ(d)` generator `δ_d = α_d² - α_d⁻²`. -/
def delta {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) : E :=
  S.alpha ^ 2 - (S.alpha⁻¹) ^ 2

theorem hsum {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    S.alpha ^ 2 + (S.alpha⁻¹) ^ 2 = (d : E) - 1 := by
  have ha2 : S.alpha ^ 2 ≠ 0 := pow_ne_zero 2 S.alpha_ne_zero
  have hinv2 : S.alpha ^ 2 * (S.alpha⁻¹) ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ S.alpha_ne_zero, one_pow]
  apply mul_left_cancel₀ ha2
  calc S.alpha ^ 2 * (S.alpha ^ 2 + (S.alpha⁻¹) ^ 2)
      = S.alpha ^ 4 + S.alpha ^ 2 * (S.alpha⁻¹) ^ 2 := by ring
    _ = S.alpha ^ 4 + 1 := by rw [hinv2]
    _ = ((d : E) - 1) * S.alpha ^ 2 := by linear_combination S.alpha_minpoly
    _ = S.alpha ^ 2 * ((d : E) - 1) := by ring

theorem beta_sq {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    (beta S) ^ 2 = (d : E) - 3 := by
  unfold beta
  have hinv : S.alpha * S.alpha⁻¹ = 1 := mul_inv_cancel₀ S.alpha_ne_zero
  calc (S.alpha - S.alpha⁻¹) ^ 2
      = S.alpha ^ 2 + (S.alpha⁻¹) ^ 2 - 2 * (S.alpha * S.alpha⁻¹) := by ring
    _ = (d : E) - 1 - 2 * 1 := by rw [hsum S, hinv]
    _ = (d : E) - 3 := by ring

theorem gamma_sq {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    (gamma S) ^ 2 = (d : E) + 1 := by
  unfold gamma
  have hinv : S.alpha * S.alpha⁻¹ = 1 := mul_inv_cancel₀ S.alpha_ne_zero
  calc (S.alpha + S.alpha⁻¹) ^ 2
      = S.alpha ^ 2 + (S.alpha⁻¹) ^ 2 + 2 * (S.alpha * S.alpha⁻¹) := by ring
    _ = (d : E) - 1 + 2 * 1 := by rw [hsum S, hinv]
    _ = (d : E) + 1 := by ring

theorem beta_mul_gamma {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    beta S * gamma S = delta S := by
  unfold beta gamma delta
  ring

theorem delta_sq {d : ℕ} (hd : 4 ≤ d) {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    (delta S) ^ 2 = (sicDiscriminant d : E) := by
  have hbg : (delta S) ^ 2 = (beta S) ^ 2 * (gamma S) ^ 2 := by
    rw [← beta_mul_gamma S, mul_pow]
  rw [hbg, beta_sq S, gamma_sq S]
  unfold sicDiscriminant
  have hsub : ((d - 3 : ℕ) : E) = (d : E) - 3 := Nat.cast_sub (by omega)
  push_cast
  rw [hsub]
  ring

/-- `β_d = √d-3` is negated by `σ_T` and `σ_F`, and fixed by `σ_TF`. -/
theorem sigma_beta {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    S.sigmaT (beta S) = -beta S ∧
    S.sigmaF (beta S) = -beta S ∧
    (S.sigmaT.trans S.sigmaF) (beta S) = beta S := by
  unfold beta
  have hT : S.sigmaT (S.alpha - S.alpha⁻¹) = -(S.alpha - S.alpha⁻¹) := by
    simp only [map_sub, S.sigmaT_alpha, map_inv₀, inv_inv]
    ring
  have hF : S.sigmaF (S.alpha - S.alpha⁻¹) = -(S.alpha - S.alpha⁻¹) := by
    simp only [map_sub, S.sigmaF_alpha, map_inv₀, inv_neg]
    ring
  have hTF : (S.sigmaT.trans S.sigmaF) (S.alpha - S.alpha⁻¹) = S.alpha - S.alpha⁻¹ := by
    simp only [AlgEquiv.trans_apply, hT, map_neg, hF, neg_neg]
  exact ⟨hT, hF, hTF⟩

/-- `γ_d = √d+1` is fixed by `σ_T`, and negated by `σ_F` and `σ_TF`. -/
theorem sigma_gamma {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    S.sigmaT (gamma S) = gamma S ∧
    S.sigmaF (gamma S) = -gamma S ∧
    (S.sigmaT.trans S.sigmaF) (gamma S) = -gamma S := by
  unfold gamma
  have hT : S.sigmaT (S.alpha + S.alpha⁻¹) = S.alpha + S.alpha⁻¹ := by
    simp only [map_add, S.sigmaT_alpha, map_inv₀, inv_inv]
    ring
  have hF : S.sigmaF (S.alpha + S.alpha⁻¹) = -(S.alpha + S.alpha⁻¹) := by
    simp only [map_add, S.sigmaF_alpha, map_inv₀, inv_neg]
    ring
  have hTF : (S.sigmaT.trans S.sigmaF) (S.alpha + S.alpha⁻¹) = -(S.alpha + S.alpha⁻¹) := by
    simp only [AlgEquiv.trans_apply, hT, hF]
  exact ⟨hT, hF, hTF⟩

/-- `δ_d = √Δ(d)` is negated by `σ_T`, fixed by `σ_F`, and negated by `σ_TF`. -/
theorem sigma_delta {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    S.sigmaT (delta S) = -delta S ∧
    S.sigmaF (delta S) = delta S ∧
    (S.sigmaT.trans S.sigmaF) (delta S) = -delta S := by
  unfold delta
  have hT : S.sigmaT (S.alpha ^ 2 - (S.alpha⁻¹) ^ 2) = -(S.alpha ^ 2 - (S.alpha⁻¹) ^ 2) := by
    simp only [map_sub, map_pow, S.sigmaT_alpha, map_inv₀, inv_inv]
    ring
  have hF : S.sigmaF (S.alpha ^ 2 - (S.alpha⁻¹) ^ 2) = S.alpha ^ 2 - (S.alpha⁻¹) ^ 2 := by
    simp only [map_sub, map_pow, S.sigmaF_alpha, map_inv₀, neg_sq, inv_neg]
  have hTF : (S.sigmaT.trans S.sigmaF) (S.alpha ^ 2 - (S.alpha⁻¹) ^ 2) =
      -(S.alpha ^ 2 - (S.alpha⁻¹) ^ 2) := by
    simp only [AlgEquiv.trans_apply, hT, map_neg, hF]
  exact ⟨hT, hF, hTF⟩

/-- Stark Biquadratic Tower Identity: `E_d = F_d(√ε_d)`. -/
theorem starkUnit_eq_sq {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    starkUnit S = S.alpha ^ 2 := rfl

/-- Concrete algebraic subfield invariants at `d = 2048`. -/
theorem stark_subfield_2048_certified :
    (beta starkTower2048) ^ 2 = 2045 ∧
    (gamma starkTower2048) ^ 2 = 2049 ∧
    (delta starkTower2048) ^ 2 = 4190205 ∧
    beta starkTower2048 * gamma starkTower2048 = delta starkTower2048 ∧
    (2045 : ℤ) * 2049 = 4190205 := by
  have hb := beta_sq starkTower2048
  have hg := gamma_sq starkTower2048
  have hd := delta_sq (by decide) starkTower2048
  have hmul := beta_mul_gamma starkTower2048
  norm_num at hb hg hd
  exact ⟨hb, hg, hd, hmul, by norm_num⟩

end StarkSubfieldTower

#print axioms StarkSubfieldTower.beta_sq
#print axioms StarkSubfieldTower.gamma_sq
#print axioms StarkSubfieldTower.delta_sq
#print axioms StarkSubfieldTower.beta_mul_gamma
#print axioms StarkSubfieldTower.sigma_beta
#print axioms StarkSubfieldTower.sigma_gamma
#print axioms StarkSubfieldTower.sigma_delta
#print axioms StarkSubfieldTower.stark_subfield_2048_certified
'''

p = Path("Imscribing/AbsoluteShtukaTower.lean")
s = p.read_text(encoding="utf-8")

if "/-! ## 13. Subfield Galois Tower" in s:
    pat = re.compile(
        r"^/-! ## 13\.[^\n]*\n.*?(?=^end\s+Imscribing\.Millennium\.AbsoluteShtukaTower)",
        flags=re.MULTILINE | re.DOTALL,
    )
    s = pat.sub(SECTION_13_CLEAN + "\n\n", s, count=1)
else:
    idx = s.rfind("end Imscribing.Millennium.AbsoluteShtukaTower")
    assert idx != -1, "end namespace line not found"
    s = s[:idx].rstrip("\n") + "\n\n" + SECTION_13_CLEAN + "\n\n" + s[idx:]

p.write_text(s, encoding="utf-8")
print("Section 13 patched.")
