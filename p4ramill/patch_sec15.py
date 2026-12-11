import re
from pathlib import Path

SECTION_15_CODE = r'''/-! ## 15. `ReEntrantTrilatticeModel` Bundle, Pell Minimality & Kronecker Reflection -/

/-- Certified operational tuple `M = ⟨S, ≤_t, ≤_f, ≤_i, Inc, μ, δ, W⟩` over `Sixteen3`. -/
structure ReEntrantTrilatticeModel where
  leT_refl : ∀ p : Sixteen3, Sixteen3.leT p p = true
  leT_antisymm : ∀ {p q : Sixteen3},
    Sixteen3.leT p q = true → Sixteen3.leT q p = true → p = q
  leT_trans : ∀ {p q r : Sixteen3},
    Sixteen3.leT p q = true → Sixteen3.leT q r = true → Sixteen3.leT p r = true
  leF_refl : ∀ p : Sixteen3, Sixteen3.leF p p = true
  leF_antisymm : ∀ {p q : Sixteen3},
    Sixteen3.leF p q = true → Sixteen3.leF q p = true → p = q
  leF_trans : ∀ {p q r : Sixteen3},
    Sixteen3.leF p q = true → Sixteen3.leF q r = true → Sixteen3.leF p r = true
  leI_refl : ∀ p : Sixteen3, Sixteen3.leI p p = true
  leI_antisymm : ∀ {p q : Sixteen3},
    Sixteen3.leI p q = true → Sixteen3.leI q p = true → p = q
  leI_trans : ∀ {p q r : Sixteen3},
    Sixteen3.leI p q = true → Sixteen3.leI q r = true → Sixteen3.leI p r = true
  leI_bottom : ∀ p : Sixteen3, Sixteen3.leI Sixteen3.void p = true
  leI_top : ∀ p : Sixteen3, Sixteen3.leI p Sixteen3.total = true
  order_indep :
    (∃ p q : Sixteen3, Sixteen3.leI p q = true ∧ Sixteen3.leT p q = false) ∧
    (∃ p q : Sixteen3, Sixteen3.leT p q = true ∧ Sixteen3.leI p q = false) ∧
    (∃ p q : Sixteen3, Sixteen3.leF p q = true ∧ Sixteen3.leT p q = false)
  inc_self_ne_void : Sixteen3.inc (Sixteen3.inc Sixteen3.void) ≠ Sixteen3.void
  inc_noncomm : Sixteen3.incStep (.t, .neither) (.neither, .t) ≠
    Sixteen3.incStep (.neither, .t) (.t, .neither)
  inc_fixed : Sixteen3.inc Sixteen3.total = Sixteen3.total
  reentry_idemp : ∀ p : Sixteen3,
    Sixteen3.reentryR (Sixteen3.reentryR p) = Sixteen3.reentryR p
  walk_mono : ∀ p : Sixteen3, Sixteen3.leI p (Sixteen3.walk p) = true
  walk_progress : ∀ p : Sixteen3, p ≠ Sixteen3.total → Sixteen3.walk p ≠ p
  walk_converges : ∀ p : Sixteen3, Sixteen3.walk (Sixteen3.walk p) = Sixteen3.total
  walk_fixed : Sixteen3.walk Sixteen3.total = Sixteen3.total
  paraconsistent :
    (BelnapVal.both, BelnapVal.neither) ≠ (.neither, .neither) ∧
    (BelnapVal.both, BelnapVal.neither) ≠ (.t, .neither) ∧
    (BelnapVal.both, BelnapVal.neither) ≠ (.f, .neither)
  delta_mu_lossless : ∀ x : BelnapVal, sixteen3Mu (sixteen3Delta x) = x
  delta_mu_asymmetric : ∃ p : Sixteen3, sixteen3Delta (sixteen3Mu p) ≠ p
  surj_noninj :
    (∀ x : BelnapVal, ∃ p : Sixteen3, sixteen3Mu p = x) ∧
    (∃ p q : Sixteen3, sixteen3Mu p = sixteen3Mu q ∧ p ≠ q)

/-- Kernel-certified instance of the full `ReEntrantTrilatticeModel` on `Sixteen3`. -/
def sixteen3Model : ReEntrantTrilatticeModel where
  leT_refl := Sixteen3.leT_refl
  leT_antisymm := Sixteen3.leT_antisymm
  leT_trans := Sixteen3.leT_trans
  leF_refl := Sixteen3.leF_refl
  leF_antisymm := Sixteen3.leF_antisymm
  leF_trans := Sixteen3.leF_trans
  leI_refl := Sixteen3.leI_refl
  leI_antisymm := Sixteen3.leI_antisymm
  leI_trans := Sixteen3.leI_trans
  leI_bottom := Sixteen3.leI_void_bottom
  leI_top := Sixteen3.leI_total_top
  order_indep := Sixteen3.order_independence
  inc_self_ne_void := Sixteen3.inc_self_ne_void
  inc_noncomm := Sixteen3.incStep_noncommutative
  inc_fixed := Sixteen3.inc_total_fixed
  reentry_idemp := Sixteen3.reentryR_idempotent
  walk_mono := Sixteen3.walk_monotone
  walk_progress := Sixteen3.walk_strict_progress
  walk_converges := Sixteen3.walk_converges_to_total
  walk_fixed := Sixteen3.walk_total_fixed
  paraconsistent := Sixteen3.paraconsistent_both_distinct
  delta_mu_lossless := sixteen3_lossless
  delta_mu_asymmetric := sixteen3_leg_asymmetry
  surj_noninj := sixteen3Mu_surjective_noninjective

/-- Concrete `TrilatticeShtuka Type` directly on the 16-state space `Sixteen3`
    (`Sixteen3 → Sixteen3 ⊗ Sixteen3 → Sixteen3`). -/
def sixteen3Shtuka : TrilatticeShtuka Type where
  carrier := Sixteen3
  mul := ↾(fun q : Sixteen3 ⊗ Sixteen3 => q.1)
  comul := ↾(fun p : Sixteen3 => (p, (BelnapVal.parityRev p.1, BelnapVal.parityRev p.2)))
  lossless := by
    first
    | (ext x
       try simp only [CategoryTheory.types_comp_apply, CategoryTheory.types_id_apply]
       rfl)
    | (apply TypeCat.Hom.ext
       apply TypeCat.Fun.ext
       funext x
       rfl)
  leg_asymmetry := by
    intro h
    have h_val := congrArg
      (fun k : Sixteen3 ⊗ Sixteen3 ⟶ Sixteen3 ⊗ Sixteen3 =>
        (ConcreteCategory.hom k ((Sixteen3.void, Sixteen3.total) : Sixteen3 ⊗ Sixteen3)).2.1) h
    simp only [CategoryTheory.types_comp_apply, CategoryTheory.types_id_apply] at h_val
    change BelnapVal.neither = BelnapVal.both at h_val
    exact BelnapVal.noConfusion h_val

/-- **Fundamental Pell Unit Minimality (`d ≥ 4`)**:
    Every positive norm-`+1` solution `(x, y)` (`1 ≤ y`) to `x² - Δ(d) y² = 4` satisfies
    `d - 1 ≤ x` and `ε_d ≤ (x + y √Δ(d)) / 2`. -/
theorem pell_unit_minimal {d x y : ℕ} (hd : 4 ≤ d) (hy : 1 ≤ y)
    (hpell : (x : ℤ) ^ 2 - (sicDiscriminant d : ℤ) * (y : ℤ) ^ 2 = 4) :
    d - 1 ≤ x ∧
    epsilonReal d ≤ ((x : ℝ) + (y : ℝ) * Real.sqrt (sicDiscriminant d)) / 2 := by
  have hD : (sicDiscriminant d : ℤ) = ((d : ℤ) - 1) ^ 2 - 4 :=
    sicDiscriminant_eq_sq_sub_four d hd
  have hD_pos : 0 < (sicDiscriminant d : ℤ) := by
    have : (4 : ℤ) ≤ d := by exact_mod_cast hd
    nlinarith
  have hy_sq : (1 : ℤ) ≤ (y : ℤ) ^ 2 := by
    have : (1 : ℤ) ≤ y := by exact_mod_cast hy
    nlinarith
  have hx_sq : ((d : ℤ) - 1) ^ 2 ≤ (x : ℤ) ^ 2 := by
    have hmul : (sicDiscriminant d : ℤ) ≤ (sicDiscriminant d : ℤ) * (y : ℤ) ^ 2 := by nlinarith
    linarith
  have hd1 : (0 : ℤ) ≤ (d : ℤ) - 1 := by
    have : (4 : ℤ) ≤ d := by exact_mod_cast hd
    linarith
  have hx0 : (0 : ℤ) ≤ x := Int.natCast_nonneg x
  have hx_ge : (d : ℤ) - 1 ≤ x := by
    by_contra hlt
    have : (x : ℤ) ≤ (d : ℤ) - 2 := by omega
    nlinarith
  have hdx : d - 1 ≤ x := by omega
  have hsqrt_nn : 0 ≤ Real.sqrt (sicDiscriminant d) := Real.sqrt_nonneg _
  have hyR : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hxR : (d : ℝ) - 1 ≤ x := by
    have : ((d - 1 : ℕ) : ℝ) ≤ x := by exact_mod_cast hdx
    have hsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    linarith
  refine ⟨hdx, ?_⟩
  unfold epsilonReal
  have hysqrt : Real.sqrt (sicDiscriminant d) ≤ (y : ℝ) * Real.sqrt (sicDiscriminant d) := by
    nlinarith
  linarith

/-- Uniqueness of `(d - 1, 1)` as the fundamental Pell pair for `x² - Δ(d) y² = 4` (`y = 1`). -/
theorem pell_unit_unique_y_one {d x : ℕ} (hd : 4 ≤ d)
    (hpell : (x : ℤ) ^ 2 - (sicDiscriminant d : ℤ) * (1 : ℤ) ^ 2 = 4) :
    x = d - 1 := by
  have hD := sicDiscriminant_eq_sq_sub_four d hd
  have hsq : (x : ℤ) ^ 2 = ((d : ℤ) - 1) ^ 2 := by linarith
  have hx0 : (0 : ℤ) ≤ x := Int.natCast_nonneg x
  have hd1 : (0 : ℤ) ≤ (d : ℤ) - 1 := by
    have : (4 : ℤ) ≤ d := by exact_mod_cast hd
    linarith
  rcases lt_trichotomy (x : ℤ) ((d : ℤ) - 1) with hlt | heq | hgt
  · have : (x : ℤ) ^ 2 < ((d : ℤ) - 1) ^ 2 := by nlinarith
    linarith
  · omega
  · have : ((d : ℤ) - 1) ^ 2 < (x : ℤ) ^ 2 := by nlinarith
    linarith

/-- Certified prime decomposition of `D = 4190205 = 3 · 5 · 409 · 683` and `d = 12` genus bound. -/
theorem primes_2048_certified :
    Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 409 ∧ Nat.Prime 683 ∧
    3 * 5 * 409 * 683 = 4190205 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem prod_squarefreeCore_2048 : (shtukaSquarefreeCore 2048).prod = 4190205 := by
  unfold shtukaSquarefreeCore
  rw [shtukaOddLegs_2048_eq]
  decide

theorem genus_bound_12 {ClPlus : Type} [CommGroup ClPlus] [Fintype ClPlus]
    (G : NarrowClassGroupData 12 ClPlus) :
    1 ∣ Fintype.card ClPlus ∧ 1 ≤ Fintype.card ClPlus := by
  have h_legs : shtukaOddLegs 12 = [3, 3, 13] := by
    unfold shtukaOddLegs negShiftLegs posShiftLegs
    rw [show 12 - 3 = 3 ^ 2 from rfl, show 12 + 1 = 13 from rfl,
        Nat.Prime.primeFactorsList_pow Nat.prime_three 2,
        Nat.primeFactorsList_prime (by norm_num : Nat.Prime 13)]
    decide
  have h_sq_list : shtukaSquarefreeCore 12 = [3, 13] := by
    unfold shtukaSquarefreeCore
    rw [h_legs]
    simp
  have h_fund : shtukaFundCore 12 = [13] := by
    unfold shtukaFundCore
    rw [h_sq_list, h_legs]
    decide
  have h_len : 2 ^ ((shtukaFundCore 12).length - 1) = 1 := by
    rw [h_fund]
    decide
  have h_base := narrow_class_group_genus_bound (by decide) ⟨6, rfl⟩ G
  rwa [h_len] at h_base

/-- Kronecker log-sine term and exact reflection symmetry `sin(π (D - j) / D) = sin(π j / D)`. -/
noncomputable def kroneckerTerm (D : ℕ) (chi : ℕ → ℝ) (j : ℕ) : ℝ :=
  chi j * (-Real.log (2 * Real.sin (Real.pi * j / D)))

theorem sin_pi_div_reflect {D j : ℕ} (hD : 0 < D) (hj : j ≤ D) :
    Real.sin (Real.pi * ((D - j : ℕ) : ℝ) / D) = Real.sin (Real.pi * (j : ℝ) / D) := by
  have hsub : ((D - j : ℕ) : ℝ) = (D : ℝ) - (j : ℝ) := Nat.cast_sub hj
  have hD0 : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : Real.pi * ((D - j : ℕ) : ℝ) / D = Real.pi - Real.pi * (j : ℝ) / D := by
    rw [hsub]
    field_simp
    ring
  rw [harg, Real.sin_pi_sub]

theorem kroneckerTerm_reflect {D j : ℕ} (hD : 0 < D) (hj : j ≤ D) (chi : ℕ → ℝ)
    (h_chi : chi (D - j) = chi j) :
    kroneckerTerm D chi (D - j) = kroneckerTerm D chi j := by
  unfold kroneckerTerm
  rw [h_chi, sin_pi_div_reflect hD hj]

theorem kroneckerTerm_reflect_neg {D j : ℕ} (hD : 0 < D) (hj : j ≤ D) (chi : ℕ → ℝ)
    (h_chi : chi (D - j) = -chi j) :
    kroneckerTerm D chi (D - j) = -kroneckerTerm D chi j := by
  unfold kroneckerTerm
  rw [h_chi, sin_pi_div_reflect hD hj]
  ring

private theorem sum_range_drop_zero (n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (n + 1), if j = 0 then 0 else f j) =
      ∑ i ∈ Finset.range n, f (i + 1) := by
  rw [Finset.sum_range_succ']
  simp only [if_pos rfl, add_zero]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact if_neg (Nat.succ_ne_zero i)

/-- Odd-character cancellation: `kroneckerLogSineSum D chi = 0` for any odd character `chi`. -/
theorem kroneckerLogSineSum_odd_eq_zero {D : ℕ} (hD : 0 < D) (chi : ℕ → ℝ)
    (h_odd : ∀ j, 0 < j → j < D → chi (D - j) = -chi j) :
    kroneckerLogSineSum D chi = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, D = n + 1 := ⟨D - 1, by omega⟩
  unfold kroneckerLogSineSum
  change (∑ j ∈ Finset.range (n + 1), if j = 0 then 0 else kroneckerTerm (n + 1) chi j) = 0
  rw [sum_range_drop_zero]
  have h_refl :
      (∑ i ∈ Finset.range n, kroneckerTerm (n + 1) chi (i + 1)) =
      -(∑ i ∈ Finset.range n, kroneckerTerm (n + 1) chi (i + 1)) := by
    conv_lhs =>
      rw [← Finset.sum_range_reflect (fun i => kroneckerTerm (n + 1) chi (i + 1)) n]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [Finset.mem_range] at hi
    have hid : (n - 1 - i) + 1 = (n + 1) - (i + 1) := by omega
    rw [hid]
    exact kroneckerTerm_reflect_neg (by omega) (by omega) chi (h_odd (i + 1) (by omega) (by omega))
  linarith

/-- Even-character half-sum doubling: for any odd conductor `2 * m + 1` and even `chi`,
    `kroneckerLogSineSum (2 * m + 1) chi =
      2 * ∑ i ∈ Finset.range m, kroneckerTerm (2 * m + 1) chi (i + 1)`. -/
theorem kroneckerLogSineSum_even_half (m : ℕ) (chi : ℕ → ℝ)
    (h_even : ∀ j, 0 < j → j < 2 * m + 1 → chi (2 * m + 1 - j) = chi j) :
    kroneckerLogSineSum (2 * m + 1) chi =
      2 * ∑ i ∈ Finset.range m, kroneckerTerm (2 * m + 1) chi (i + 1) := by
  unfold kroneckerLogSineSum
  change (∑ j ∈ Finset.range (2 * m + 1),
    if j = 0 then 0 else kroneckerTerm (2 * m + 1) chi j) = _
  rw [sum_range_drop_zero]
  have h_split :
      (∑ i ∈ Finset.range (2 * m), kroneckerTerm (2 * m + 1) chi (i + 1)) =
      (∑ i ∈ Finset.range m, kroneckerTerm (2 * m + 1) chi (i + 1)) +
      (∑ x ∈ Finset.range m, kroneckerTerm (2 * m + 1) chi (m + x + 1)) := by
    have h2m : 2 * m = m + m := by omega
    conv_lhs => rw [h2m, Finset.sum_range_add]
  rw [h_split]
  have h_refl :
      (∑ x ∈ Finset.range m, kroneckerTerm (2 * m + 1) chi (m + x + 1)) =
      ∑ i ∈ Finset.range m, kroneckerTerm (2 * m + 1) chi (i + 1) := by
    rw [← Finset.sum_range_reflect (fun x => kroneckerTerm (2 * m + 1) chi (m + x + 1)) m]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [Finset.mem_range] at hi
    have hid : m + (m - 1 - i) + 1 = 2 * m + 1 - (i + 1) := by omega
    rw [hid]
    exact kroneckerTerm_reflect (by omega) (by omega) chi (h_even (i + 1) (by omega) (by omega))
  rw [h_refl]
  ring

/-- Half-sum Stark specialization at `D = 4190205 = 2 * 2095102 + 1`. -/
theorem shtuka_half_period_closure_2048
    (L_deriv_zero : ℝ) (chi : ℕ → ℝ)
    (h_even : ∀ j, 0 < j → j < 4190205 → chi (4190205 - j) = chi j)
    (h_kronecker_limit : kroneckerLogSineSum 4190205 chi = 2 * L_deriv_zero)
    (h_half_eval :
      (∑ i ∈ Finset.range 2095102, kroneckerTerm 4190205 chi (i + 1)) =
        64 * Real.log (epsilonReal 2048)) :
    L_deriv_zero = 64 * Real.log (epsilonReal 2048) ∧
    L_deriv_zero = 128 * Real.log (alphaReal 2048) := by
  have h_double := kroneckerLogSineSum_even_half 2095102 chi h_even
  norm_num at h_double
  rw [h_half_eval] at h_double
  have h_full : kroneckerLogSineSum 4190205 chi = 2 * 64 * Real.log (epsilonReal 2048) := by
    linarith
  have h1 := shtuka_period_closure L_deriv_zero (epsilonReal 2048) chi
    h_kronecker_limit h_full
  have hlog := log_alphaReal 2048 (by decide)
  exact ⟨h1, by linarith⟩

#print axioms sixteen3Model
#print axioms sixteen3Shtuka
#print axioms pell_unit_minimal
#print axioms pell_unit_unique_y_one
#print axioms primes_2048_certified
#print axioms prod_squarefreeCore_2048
#print axioms genus_bound_12
#print axioms kroneckerLogSineSum_odd_eq_zero
#print axioms kroneckerLogSineSum_even_half
#print axioms shtuka_half_period_closure_2048
'''

p = Path("Imscribing/AbsoluteShtukaTower.lean")
s = p.read_text(encoding="utf-8")

if "/-! ## 15. `ReEntrantTrilatticeModel`" in s:
    pat = re.compile(
        r"^/-! ## 15\.[^\n]*\n.*?(?=^end\s+Imscribing\.Millennium\.AbsoluteShtukaTower)",
        flags=re.MULTILINE | re.DOTALL,
    )
    s = pat.sub(SECTION_15_CODE + "\n\n", s, count=1)
else:
    idx = s.rfind("end Imscribing.Millennium.AbsoluteShtukaTower")
    assert idx != -1, "end namespace line not found"
    s = s[:idx].rstrip("\n") + "\n\n" + SECTION_15_CODE + "\n\n" + s[idx:]

p.write_text(s, encoding="utf-8")
print("Section 15 patched successfully.")
