import re
from pathlib import Path

SECTION_19_CODE = r'''/-! ## 19. `SpecZShtukaData`: Plectic Frobenius, Kodaira–Spencer Differential & Szpiro Boundary -/

namespace SpecZShtukaBridge

theorem epsilonConjReal_pos (d : ℕ) (hd : 4 ≤ d) : 0 < epsilonConjReal d := by
  have hm := epsilonReal_mul_conj d hd
  have he := (epsilonReal_bounds d hd).1
  have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
  have he_pos : 0 < epsilonReal d := by linarith
  nlinarith

/-- Archimedean product-formula cancellation `log ε_d + log ε'_d = 0` for all `d ≥ 4`. -/
theorem archimedean_unit_product_formula (d : ℕ) (hd : 4 ≤ d) :
    Real.log (epsilonReal d) + Real.log (epsilonConjReal d) = 0 ∧
    Real.log (epsilonConjReal d) = -Real.log (epsilonReal d) := by
  have he_pos : 0 < epsilonReal d := by
    have := (epsilonReal_bounds d hd).1
    have hdR : (4 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hc_pos : 0 < epsilonConjReal d := epsilonConjReal_pos d hd
  have hm := epsilonReal_mul_conj d hd
  have hsum : Real.log (epsilonReal d) + Real.log (epsilonConjReal d) = 0 := by
    rw [← Real.log_mul (ne_of_gt he_pos) (ne_of_gt hc_pos), hm, Real.log_one]
  exact ⟨hsum, by linarith⟩

/-- Derivative of the monic Pell quadratic `T² - (d - 1)T + 1`. -/
def unitPolyDeriv (d : ℕ) {E : Type*} [CommRing E] (T : E) : E :=
  2 * T - ((d : E) - 1)

/-- Logarithmic differential `P_d'(x) / (2x)` of the biquadratic `P_d(X) = X⁴ - (d - 1)X² + 1`. -/
def biquadLogDeriv (d : ℕ) {E : Type*} [Field E] (x : E) : E :=
  (4 * x ^ 3 - 2 * ((d : E) - 1) * x) / (2 * x)

/-- Arithmetic Kodaira–Spencer identity: both `unitPolyDeriv d (starkUnit S)` and
    `biquadLogDeriv d S.alpha` equal the different generator `δ_d = √Δ(d)`. -/
theorem unitPolyDeriv_starkUnit {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    unitPolyDeriv d (starkUnit S) = StarkSubfieldTower.delta S := by
  unfold unitPolyDeriv
  have h := two_mul_starkUnit S
  linarith

theorem biquadLogDeriv_alpha {d : ℕ} {E : Type*} [Field E] [CharZero E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    biquadLogDeriv d S.alpha = StarkSubfieldTower.delta S := by
  unfold biquadLogDeriv
  have h2 : (2 : E) ≠ 0 := by norm_num
  have h2a : 2 * S.alpha ≠ 0 := mul_ne_zero h2 S.alpha_ne_zero
  rw [div_eq_iff h2a]
  have h := two_mul_starkUnit S
  unfold starkUnit at h
  have hks : 2 * S.alpha ^ 2 - ((d : E) - 1) = StarkSubfieldTower.delta S := by linarith
  calc 4 * S.alpha ^ 3 - 2 * ((d : E) - 1) * S.alpha
      = (2 * S.alpha ^ 2 - ((d : E) - 1)) * (2 * S.alpha) := by ring
    _ = StarkSubfieldTower.delta S * (2 * S.alpha) := by rw [hks]

theorem unitPolyDeriv_sq {d : ℕ} (hd : 4 ≤ d) {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    (unitPolyDeriv d (starkUnit S)) ^ 2 = (sicDiscriminant d : E) := by
  rw [unitPolyDeriv_starkUnit S]
  exact StarkSubfieldTower.delta_sq hd S

theorem unitPolyDeriv_galois_equivariance {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    S.sigmaT (unitPolyDeriv d (starkUnit S)) = -unitPolyDeriv d (starkUnit S) ∧
    S.sigmaF (unitPolyDeriv d (starkUnit S)) = unitPolyDeriv d (starkUnit S) ∧
    (S.sigmaT.trans S.sigmaF) (unitPolyDeriv d (starkUnit S)) =
      -unitPolyDeriv d (starkUnit S) := by
  rw [unitPolyDeriv_starkUnit S]
  exact StarkSubfieldTower.sigma_delta S

theorem real_sqrt_disc_eq_ks (d : ℕ) :
    Real.sqrt (sicDiscriminant d) = epsilonReal d - epsilonConjReal d := by
  unfold epsilonReal epsilonConjReal
  ring

theorem real_sqrt_disc_lt_epsilon (d : ℕ) (hd : 4 ≤ d) :
    Real.sqrt (sicDiscriminant d) < epsilonReal d := by
  rw [real_sqrt_disc_eq_ks]
  have hc := epsilonConjReal_pos d hd
  linarith

/-- Archimedean regulator–conductor sandwich `(1/2) log Δ(d) < log ε_d < log(d - 1)`. -/
theorem regulator_half_disc_sandwich (d : ℕ) (hd : 4 ≤ d) :
    Real.log (Real.sqrt (sicDiscriminant d)) < Real.log (epsilonReal d) ∧
    Real.log (epsilonReal d) < Real.log ((d : ℝ) - 1) := by
  have hpos_s : 0 < Real.sqrt (sicDiscriminant d) :=
    Real.sqrt_pos.mpr (sicDiscriminant_real_pos d hd)
  have he_lt : Real.sqrt (sicDiscriminant d) < epsilonReal d :=
    real_sqrt_disc_lt_epsilon d hd
  have he_hi : epsilonReal d < (d : ℝ) - 1 := (epsilonReal_bounds d hd).2
  have he_pos : 0 < epsilonReal d := lt_trans hpos_s he_lt
  exact ⟨Real.log_lt_log hpos_s he_lt, Real.log_lt_log he_pos he_hi⟩

/-- Axiomatic 2-legged plectic `Spec ℤ`-Shtuka interface bundling Frobenius-dual modification,
    `V₄`-plectic Galois realization, disjoint prime legs, product-formula balance, and the
    arithmetic Kodaira–Spencer generator. -/
structure SpecZShtukaData (d : ℕ) (E : Type*) [Field E] [Algebra ℚ E] where
  shtuka : TrilatticeShtuka Type
  tower : ConcreteStarkTowerField d E
  galoisIso : WalkPolarity ≃* (E ≃ₐ[ℚ] E)
  galoisAbelian : ∀ g h : E ≃ₐ[ℚ] E, g.trans h = h.trans g
  negLegs : List ℕ
  posLegs : List ℕ
  legsDisjoint : List.Disjoint negLegs posLegs
  legsProd : negLegs.prod * posLegs.prod = sicDiscriminant d
  ksGen : E
  ks_eq_deriv : ksGen = unitPolyDeriv d (starkUnit tower)
  ks_sq : ksGen ^ 2 = (sicDiscriminant d : E)
  ks_galois :
    tower.sigmaT ksGen = -ksGen ∧
    tower.sigmaF ksGen = ksGen ∧
    (tower.sigmaT.trans tower.sigmaF) ksGen = -ksGen
  epsReal : ℝ
  epsConj : ℝ
  productBalance : Real.log epsReal + Real.log epsConj = 0
  regulatorSandwich :
    Real.log (Real.sqrt (sicDiscriminant d)) < Real.log epsReal ∧
    Real.log epsReal < Real.log ((d : ℝ) - 1)

/-- Generic plectic realization for any even `d ≥ 4` admitting `ConcreteStarkTowerField d E`. -/
noncomputable def buildSpecZShtuka {d : ℕ} (hd : 4 ≤ d) (heven : Even d)
    {E : Type*} [Field E] [CharZero E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    SpecZShtukaData d E where
  shtuka := sixteen3Shtuka
  tower := S
  galoisIso := clinkToStarkMulEquiv hd S
  galoisAbelian := stark_galois_abelian S
  negLegs := negShiftLegs d
  posLegs := posShiftLegs d
  legsDisjoint := neg_pos_legs_disjoint d hd
  legsProd := by
    have h := prod_shtukaOddLegs_even d hd heven
    unfold shtukaOddLegs at h
    rwa [List.prod_append] at h
  ksGen := unitPolyDeriv d (starkUnit S)
  ks_eq_deriv := rfl
  ks_sq := unitPolyDeriv_sq hd S
  ks_galois := unitPolyDeriv_galois_equivariance S
  epsReal := epsilonReal d
  epsConj := epsilonConjReal d
  productBalance := (archimedean_unit_product_formula d hd).1
  regulatorSandwich := regulator_half_disc_sandwich d hd

/-- Unconditional concrete `SpecZShtukaData` realization at `d = 2048` (`E_2048 = ℚ(√ε_2048)`). -/
noncomputable def shtukaPlectic2048 :
    SpecZShtukaData 2048 (AdjoinRoot (generalStarkPoly 2048)) :=
  buildSpecZShtuka (by decide) ⟨1024, rfl⟩ starkTower2048

/-- Every level `d ≥ 4` sits on the Szpiro/abc equation `4 + Δ(d) = (d - 1)²`. -/
theorem szpiro_conductor_triple_identity (d : ℕ) (hd : 4 ≤ d) :
    4 + sicDiscriminant d = (d - 1) ^ 2 := by
  have hZ := sicDiscriminant_eq_sq_sub_four d hd
  have hZ' : (4 : ℤ) + (sicDiscriminant d : ℤ) = ((d - 1 : ℕ) : ℤ) ^ 2 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    linarith
  exact Int.ofNat.inj (by push_cast; exact hZ')

theorem szpiro_conductor_triple_2048 :
    4 + sicDiscriminant 2048 = 2047 ^ 2 ∧
    2047 = 23 * 89 ∧
    Nat.Prime 23 ∧ Nat.Prime 89 ∧
    4 + 3 * 5 * 409 * 683 = (23 * 89) ^ 2 := by
  refine ⟨by decide, by decide, by norm_num, by norm_num, by decide⟩

end SpecZShtukaBridge

#print axioms SpecZShtukaBridge.archimedean_unit_product_formula
#print axioms SpecZShtukaBridge.unitPolyDeriv_starkUnit
#print axioms SpecZShtukaBridge.biquadLogDeriv_alpha
#print axioms SpecZShtukaBridge.unitPolyDeriv_sq
#print axioms SpecZShtukaBridge.unitPolyDeriv_galois_equivariance
#print axioms SpecZShtukaBridge.regulator_half_disc_sandwich
#print axioms SpecZShtukaBridge.buildSpecZShtuka
#print axioms SpecZShtukaBridge.shtukaPlectic2048
#print axioms SpecZShtukaBridge.szpiro_conductor_triple_identity
#print axioms SpecZShtukaBridge.szpiro_conductor_triple_2048
'''

p = Path("Imscribing/AbsoluteShtukaTower.lean")
s = p.read_text(encoding="utf-8")

if "/-! ## 19. `SpecZShtukaData`" in s:
    pat = re.compile(
        r"^/-! ## 19\.[^\n]*\n.*?(?=^end\s+Imscribing\.Millennium\.AbsoluteShtukaTower)",
        flags=re.MULTILINE | re.DOTALL,
    )
    s = pat.sub(SECTION_19_CODE + "\n\n", s, count=1)
else:
    idx = s.rfind("end Imscribing.Millennium.AbsoluteShtukaTower")
    assert idx != -1, "end namespace line not found"
    s = s[:idx].rstrip("\n") + "\n\n" + SECTION_19_CODE + "\n\n" + s[idx:]

p.write_text(s, encoding="utf-8")
print("Section 19 patched cleanly.")
