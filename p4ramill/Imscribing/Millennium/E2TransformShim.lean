/-
Shim: E2 slash-action lemmas and the eta log-derivative lemma, ported from Mathlib
master to the pinned Mathlib toolchain. Sources: Mathlib master
`NumberTheory/ModularForms/EisensteinSeries/E2/Summable.lean` (Auxiliary section),
`E2/Transform.lean`, `DedekindEta.lean` (C. Birkbeck, D. Loeffler, Apache 2.0).
-/

import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Defs
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Summable
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.Complex.IntegerCompl
import Mathlib.NumberTheory.TsumDivisorsAntidiagonal
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn

open UpperHalfPlane hiding I

open ModularForm ModularGroup Filter Complex SummationFilter Function

open scoped MatrixGroups Real Topology

noncomputable section

namespace EisensteinSeries

/-! ## Helpers -/

private lemma vecTwo_ne_zero {R : Type*} [Zero R] {a b : R} (hab : a ≠ 0 ∨ b ≠ 0) :
    (![a, b] : Fin 2 → R) ≠ 0 := by
  intro hc
  have h0 : a = 0 := by simpa using congrFun hc 0
  have h1 : b = 0 := by simpa using congrFun hc 1
  rcases hab with h | h
  · exact h h0
  · exact h h1

/-- Difference of functions distributes over the slash action (the pinned Mathlib only has
`add_slash`). -/
private lemma sub_slash (k : ℤ) (f g : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (f - g) ∣[k] γ = f ∣[k] γ - g ∣[k] γ := by
  funext τ
  simp only [Pi.sub_apply, SL_slash_apply]
  ring

private lemma tendsto_pnat_val_atTop : Tendsto (fun n : ℕ+ ↦ (n : ℕ)) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun b ↦ ⟨⟨b + 1, by omega⟩, fun j hj ↦ ?_⟩
  have hle : b + 1 ≤ (j : ℕ) := (PNat.coe_le_coe _ _).mp hj
  omega

private lemma tendsto_comp_pnat_val {α : Type*} [TopologicalSpace α] {f : ℕ → α} {a : α}
    (h : Tendsto f atTop (𝓝 a)) : Tendsto (fun n : ℕ+ ↦ f (n : ℕ)) atTop (𝓝 a) :=
  h.comp tendsto_pnat_val_atTop

private lemma tendsto_of_tendsto_comp_pnat_val {α : Type*} [TopologicalSpace α] {F : ℕ → α}
    {a : α} (h : Tendsto (fun N : ℕ+ ↦ F (N : ℕ)) atTop (𝓝 a)) : Tendsto F atTop (𝓝 a) := by
  intro s hs
  have h2 : ∀ᶠ N : ℕ+ in atTop, F (N : ℕ) ∈ s := h hs
  rw [Filter.eventually_atTop] at h2
  obtain ⟨N, hN⟩ := h2
  rw [Filter.mem_map]
  refine Filter.eventually_atTop.mpr ⟨(N : ℕ), fun n hn ↦ hN ⟨n, by have := N.pos; omega⟩ ?_⟩
  exact (PNat.coe_le_coe _ _).mpr hn

private lemma telescope_gen (f : ℤ → ℂ) (a : ℤ) :
    ∀ k : ℕ, ∑ n ∈ Finset.Ico a (a + (k : ℤ)), (f n - f (n + 1)) = f a - f (a + (k : ℤ)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (a + (((k + 1 : ℕ) : ℤ))) = (a + (k : ℤ)) + 1 := by push_cast; ring
    have hset : Finset.Ico (a : ℤ) ((a + (k : ℤ)) + 1)
        = Finset.Ico (a : ℤ) (a + (k : ℤ)) ∪ {a + (k : ℤ)} := by
      ext n
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨h1', h2'⟩
        rcases lt_or_eq_of_le (show n ≤ a + (k : ℤ) by omega) with h | h
        · exact Or.inl ⟨h1', h⟩
        · exact Or.inr (by omega)
      · rintro (h | h)
        · omega
        · omega
    rw [h1, hset, Finset.sum_union (Finset.disjoint_singleton_right.mpr
      (by simp : (a + (k : ℤ)) ∉ Finset.Ico (a : ℤ) (a + (k : ℤ))))]
    rw [ih, Finset.sum_singleton (fun x : ℤ ↦ (f x - f (x + 1))) (a + (k : ℤ))]
    push_cast
    ring

/-! ## Auxiliary summability results -/

section Auxiliary

variable (z : ℍ)

lemma summable_left_one_div_linear_sub_one_div_linear (a b : ℤ) :
    Summable fun m : ℤ ↦ 1 / (m * (z : ℂ) + a) - 1 / (m * (z : ℂ) + b) := by
  have h := Summable.mul_left (((b - a : ℤ) : ℂ))
    (summable_linear_left_mul_linear_left (ne_zero z) a b)
  refine h.congr_cofinite ?_
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with m hm0
  have hA : ((m : ℂ) * (z : ℂ) + (a : ℂ)) ≠ 0 := by
    refine linear_ne_zero (cd := ![m, a]) z (vecTwo_ne_zero (Or.inl ?_))
    intro hm0'
    exact hm0 (by simpa using hm0')
  have hB : ((m : ℂ) * (z : ℂ) + (b : ℂ)) ≠ 0 := by
    refine linear_ne_zero (cd := ![m, b]) z (vecTwo_ne_zero (Or.inl ?_))
    intro hm0'
    exact hm0 (by simpa using hm0')
  have hident : 1 / (m * (z : ℂ) + (a : ℂ)) - 1 / (m * (z : ℂ) + (b : ℂ))
      = ((b - a : ℤ) : ℂ) * ((m * (z : ℂ) + (a : ℂ)) * (m * (z : ℂ) + (b : ℂ)))⁻¹ := by
    have key : ((b - a : ℤ) : ℂ) = (b : ℂ) - (a : ℂ) := by push_cast; ring
    rw [key]
    field_simp
    ring
  exact hident.symm

lemma summable_right_one_div_linear_sub_one_div_linear_succ (m : ℤ) :
    Summable fun b : ℤ ↦ 1 / (m * (z : ℂ) + b) - 1 / (m * (z : ℂ) + b + 1) := by
  have h := summable_linear_right_add_one_mul_linear_right (z : ℂ) m m
  refine h.congr_cofinite ?_
  filter_upwards [eventually_cofinite_ne (0 : ℤ), eventually_cofinite_ne (-1 : ℤ)]
    with b hb0 hb1
  have hA : ((m : ℂ) * (z : ℂ) + (b : ℂ)) ≠ 0 := by
    rcases eq_or_ne m 0 with hm | hm
    · subst hm
      intro hc
      simp only [Int.cast_zero, zero_mul, zero_add] at hc
      exact hb0 (by exact_mod_cast hc)
    · refine linear_ne_zero (cd := ![m, b]) z (vecTwo_ne_zero (Or.inl ?_))
      intro hm0'
      exact hm (by simpa using hm0')
  have hB : ((m : ℂ) * (z : ℂ) + (b : ℂ) + 1) ≠ 0 := by
    rcases eq_or_ne m 0 with hm | hm
    · subst hm
      intro hc
      simp only [Int.cast_zero, zero_mul, zero_add] at hc
      have h2 : (b : ℤ) + 1 = 0 := by exact_mod_cast hc
      exact hb1 (by omega)
    · have hB' : (m : ℂ) * (z : ℂ) + ((b : ℝ) + 1 : ℝ) ≠ 0 := by
        refine linear_ne_zero (cd := ![m, b + 1]) z (vecTwo_ne_zero (Or.inl ?_))
        intro hm0'
        exact hm (by simpa using hm0')
      rwa [show (m : ℂ) * (z : ℂ) + ((b : ℝ) + 1 : ℝ)
        = (m : ℂ) * (z : ℂ) + (b : ℂ) + 1 from by push_cast; ring] at hB'
  have hident : 1 / (m * (z : ℂ) + (b : ℂ)) - 1 / (m * (z : ℂ) + (b : ℂ) + 1)
      = ((m * (z : ℂ) + (b : ℂ) + 1) * (m * (z : ℂ) + (b : ℂ)))⁻¹ := by
    field_simp
    push_cast
    ring
  exact hident.symm

/- Acting by `S` (which sends `z` to `-z ⁻¹`) swaps the sums and pulls out a factor of
`(z ^ 2)⁻¹`. -/
private lemma aux_sum_Ico_S_identity (N : ℕ) :
    ((z : ℂ) ^ 2)⁻¹ * (∑ x ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
      ∑' (n : ℤ), (((x : ℂ) * (-(z : ℂ))⁻¹ + n) ^ 2)⁻¹) =
    ∑' (n : ℤ), ∑ x ∈ Finset.Ico (-(N : ℤ)) (N : ℤ), (((n : ℂ) * (z : ℂ) + x) ^ 2)⁻¹ := by
  simp_rw [inv_neg, mul_neg, Finset.mul_sum, pow_two, ← zpow_two]
  rw [Summable.tsum_finsetSum (fun i _ ↦ linear_left_summable (ne_zero z) i le_rfl)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [← tsum_mul_left, ← tsum_comp_neg]
  refine tsum_congr (fun t ↦ ?_)
  grind [zpow_two, ne_zero z]

lemma tendsto_double_sum_S_act :
    Tendsto (fun N : ℕ ↦ (∑' (n : ℤ), ∑ m ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
      (1 / ((n : ℂ) * (z : ℂ) + m) ^ 2))) atTop
    (𝓝 (((z : ℂ) ^ 2)⁻¹ * G2 (ModularGroup.S • z))) := by
  rw [G2_eq_tsum_symmetricIco (ModularGroup.S • z), ← tsum_mul_left]
  have h := ((summable_e2Summand_symmetricIco (ModularGroup.S • z)).mul_left
    ((z : ℂ) ^ 2)⁻¹).hasSum
  simp only [HasSum, symmetricIco, tendsto_map'_iff, modular_S_smul, ← Nat.map_cast_int_atTop]
    at h ⊢
  refine h.congr (fun N ↦ ?_)
  simpa [e2Summand, eisSummand, ← Finset.mul_sum] using aux_sum_Ico_S_identity z N

lemma tsum_symmetricIco_tsum_eq_S_act :
    ∑'[symmetricIco ℤ] n : ℤ, ∑' m : ℤ, 1 / ((m : ℂ) * (z : ℂ) + n) ^ 2 =
    ((z : ℂ) ^ 2)⁻¹ * G2 (ModularGroup.S • z) := by
  apply HasSum.tsum_eq
  rw [hasSum_symmetricIco_int_iff]
  refine (tendsto_double_sum_S_act z).congr (fun x ↦ ?_)
  rw [Summable.tsum_finsetSum]
  exact fun i _ ↦ by simpa using linear_left_summable (ne_zero z) i le_rfl

private lemma telescope_aux (w : ℂ) (m : ℤ) (b : ℕ) :
    ∑ n ∈ Finset.Ico (-(b : ℤ)) (b : ℤ),
      (1 / ((m : ℂ) * w + n) - 1 / (m * w + n + 1)) =
    1 / (m * w - (b : ℂ)) - 1 / (m * w + (b : ℂ)) := by
  have h := telescope_gen (fun n : ℤ ↦ 1 / ((m : ℂ) * w + n)) (-(b : ℤ)) (2 * b)
  rw [show (-(b : ℤ)) + ((2 * b : ℕ) : ℤ) = (b : ℤ) from by push_cast; ring] at h
  simpa [sub_eq_add_neg, ← add_assoc] using h

lemma tsum_symmetricIco_linear_sub_linear_add_one_eq_zero (m : ℤ) :
    ∑'[symmetricIco ℤ] n : ℤ, (1 / ((m : ℂ) * (z : ℂ) + n) - 1 / (m * (z : ℂ) + n + 1)) = 0 := by
  apply HasSum.tsum_eq
  simp_rw [hasSum_symmetricIco_int_iff, telescope_aux (z : ℂ) m]
  have h := (tendsto_zero_inv_linear_sub (z : ℂ) m).sub (tendsto_zero_inv_linear (z : ℂ) m)
  rwa [sub_self] at h

/- We split the sum over `ℤ` into a sum over `ℕ+` of four terms. -/
private lemma aux_tsum_identity_1 (d : ℕ+) :
    ∑' (m : ℤ), (1 / ((m : ℂ) * (z : ℂ) - ((d : ℕ) : ℂ)) -
      1 / (m * (z : ℂ) + ((d : ℕ) : ℂ))) = -(2 / ((d : ℕ) : ℂ)) +
    ∑' m : ℕ+, (1 / ((m : ℂ) * (z : ℂ) - ((d : ℕ) : ℂ)) +
      1 / (-(m : ℂ) * (z : ℂ) + (-((d : ℕ) : ℂ))) -
      1 / (m * (z : ℂ) + ((d : ℕ) : ℂ)) - 1 / (-(m : ℂ) * (z : ℂ) + ((d : ℕ) : ℂ))) := by
  have hsum : Summable fun m : ℤ ↦ 1 / ((m : ℂ) * (z : ℂ) - ((d : ℕ) : ℂ)) -
      1 / (m * (z : ℂ) + ((d : ℕ) : ℂ)) := by
    refine (summable_left_one_div_linear_sub_one_div_linear z (-(d : ℕ)) (d : ℕ)).congr
      fun m ↦ ?_
    simp only [Int.cast_neg, Int.cast_natCast]
    ring
  rw [eq_neg_add_iff_add_eq (b := 2 / ((d : ℕ) : ℂ)), tsum_int_eq_zero_add_tsum_pnat]
  · simp only [Int.cast_zero, zero_mul, zero_sub, one_div, zero_add, Int.cast_natCast,
      Int.cast_neg, neg_mul]
    ring_nf
    rw [← Summable.tsum_add]
    · grind
    · apply (summable_pnat_iff_summable_nat.mpr ((summable_int_iff_summable_nat_and_neg.mp
        (summable_left_one_div_linear_sub_one_div_linear z (-(d : ℕ)) (d : ℕ))).1)).congr
      grind [Int.cast_natCast]
    · apply (summable_pnat_iff_summable_nat.mpr ((summable_int_iff_summable_nat_and_neg.mp
        (summable_left_one_div_linear_sub_one_div_linear z (-(d : ℕ)) (d : ℕ))).2)).congr
      grind [Int.cast_neg, Int.cast_natCast, neg_mul, one_div]
  · exact hsum

/- The sum of four terms can be combined into a sum where `z` has been replaced by
`-1 / z`. -/
private lemma aux_tsum_identity_2 (d : ℕ+) :
    ∑' m : ℕ+, (1 / ((m : ℂ) * (z : ℂ) - ((d : ℕ) : ℂ)) +
      1 / (-(m : ℂ) * (z : ℂ) + (-((d : ℕ) : ℂ))) -
      (1 / (m * (z : ℂ) + ((d : ℕ) : ℂ))) - 1 / (-(m : ℂ) * (z : ℂ) + ((d : ℕ) : ℂ)))
    = 2 / (z : ℂ) * ∑' m : ℕ+, (1 / (-((d : ℕ) : ℂ) / (z : ℂ) - m) +
      1 / (-((d : ℕ) : ℂ) / (z : ℂ) + m)) := by
  rw [← tsum_mul_left]
  apply tsum_congr (by grind [sub_eq_add_neg, ← div_neg, ne_zero z])

private lemma aux_tendsto_tsum_cexp_pnat :
    Tendsto (fun N : ℕ+ ↦ ∑' (n : ℕ+),
      cexp (2 * π * Complex.I * (-((N : ℕ) : ℂ) / (z : ℂ))) ^ (n : ℕ)) atTop (𝓝 0) := by
  have hb : ‖cexp (2 * π * Complex.I * (-((1 : ℕ) : ℂ) / (z : ℂ)))‖ < 1 :=
    norm_exp_two_pi_I_lt_one
      (⟨(-((1 : ℕ) : ℂ) / (z : ℂ)), im_pnat_div_pos 1 z⟩ : ℍ)
  have h1 := tendsto_zero_geometric_tsum_pnat hb
  simp only [← exp_nsmul, nsmul_eq_mul, Nat.cast_mul] at h1 ⊢
  refine h1.congr fun x => ?_
  exact tsum_congr fun n => by ring

/- Now this sum of terms with `-1 / z` tends to `-2 * π * I / z` which is exactly `D2_S`.
The key is to use the cotangent series to write this as a sum of exponentials. -/
private lemma aux_tendsto_tsum :
    Tendsto (fun N : ℕ+ ↦ 2 / (z : ℂ) *
      ∑' (m : ℕ+), (1 / (-((N : ℕ) : ℂ) / (z : ℂ) - m) +
        1 / (-((N : ℕ) : ℂ) / (z : ℂ) + m))) atTop
    (𝓝 (-2 * π * Complex.I / (z : ℂ))) := by
  have H0 : (fun N : ℕ+ ↦ (2 / (z : ℂ) * ∑' (m : ℕ+),
      (1 / (-((N : ℕ) : ℂ) / (z : ℂ) - m) + 1 / (-((N : ℕ) : ℂ) / (z : ℂ) + m)))) =
      (fun N : ℕ+ ↦ (-2 * π * Complex.I / (z : ℂ)) - (2 / (z : ℂ) * (2 * π * Complex.I)) *
      (∑' m : ℕ+, cexp (2 * π * Complex.I * (-((N : ℕ) : ℂ) / (z : ℂ))) ^ (m : ℕ)) +
      2 * (((N : ℕ) : ℂ))⁻¹) := by
    funext N
    have hmem : (-((N : ℕ) : ℂ) / (z : ℂ)) ∈ Complex.integerComplement := by
      have h := UpperHalfPlane.int_div_mem_integerComplement (z := z)
        (n := -((N : ℕ) : ℤ)) (by have := N.pos; omega)
      rwa [show (((-((N : ℕ) : ℤ)) : ℤ) : ℂ) = -((N : ℕ) : ℂ) from by push_cast; ring] at h
    have himN : 0 < (-((N : ℕ) : ℂ) / (z : ℂ)).im := im_pnat_div_pos N.val z
    have hq : ‖cexp (2 * π * Complex.I * (-((N : ℕ) : ℂ) / (z : ℂ)))‖ < 1 :=
      norm_exp_two_pi_I_lt_one (⟨(-((N : ℕ) : ℂ) / (z : ℂ)), himN⟩ : ℍ)
    have h2 := cot_series_rep hmem
    have h3 : π * cot (π * (-((N : ℕ) : ℂ) / (z : ℂ)))
        = π * Complex.I - 2 * π * Complex.I *
          ∑' n : ℕ, cexp (2 * π * Complex.I * (-((N : ℕ) : ℂ) / (z : ℂ))) ^ n :=
      pi_mul_cot_pi_q_exp (⟨(-((N : ℕ) : ℂ) / (z : ℂ)), himN⟩ : ℍ)
    have hgeo : ∑' (j : ℕ), cexp (2 * π * Complex.I * (-((N : ℕ) : ℂ) / (z : ℂ))) ^ j
        = 1 + ∑' (m : ℕ+), cexp (2 * π * Complex.I * (-((N : ℕ) : ℂ) / (z : ℂ))) ^ (m : ℕ) := by
      have h5 := tsum_zero_pnat_eq_tsum_nat
        (f := fun j : ℕ ↦ cexp (2 * π * Complex.I * (-((N : ℕ) : ℂ) / (z : ℂ))) ^ j)
        (summable_geometric_of_norm_lt_one hq)
      simpa using h5.symm
    rw [hgeo] at h3
    have hS : ∑' (m : ℕ+), (1 / (-((N : ℕ) : ℂ) / (z : ℂ) - m) +
        1 / (-((N : ℕ) : ℂ) / (z : ℂ) + m))
        = π * cot (π * (-((N : ℕ) : ℂ) / (z : ℂ))) - 1 / (-((N : ℕ) : ℂ) / (z : ℂ)) :=
      eq_sub_of_add_eq' h2.symm
    have hx0 : (-((N : ℕ) : ℂ) / (z : ℂ)) ≠ 0 := Complex.integerComplement.ne_zero hmem
    have hz0 : (z : ℂ) ≠ 0 := ne_zero z
    have hN0 : (((N : ℕ) : ℂ)) ≠ 0 := by
      have := N.pos
      simpa using this
    calc 2 / (z : ℂ) * ∑' (m : ℕ+),
          (1 / (-((N : ℕ) : ℂ) / (z : ℂ) - m) + 1 / (-((N : ℕ) : ℂ) / (z : ℂ) + m))
        = 2 / (z : ℂ) *
            (π * cot (π * (-((N : ℕ) : ℂ) / (z : ℂ))) - 1 / (-((N : ℕ) : ℂ) / (z : ℂ))) := by
          rw [hS]
      _ = (-2 * π * Complex.I / (z : ℂ)) - (2 / (z : ℂ) * (2 * π * Complex.I)) *
            (∑' m : ℕ+, cexp (2 * π * Complex.I * (-((N : ℕ) : ℂ) / (z : ℂ))) ^ (m : ℕ)) +
          2 * (((N : ℕ) : ℂ))⁻¹ := by
          rw [h3]
          field_simp
          ring
  rw [H0]
  nth_rw 2 [show -2 * π * Complex.I / (z : ℂ)
      = (-2 * π * Complex.I / (z : ℂ)) - (2 / (z : ℂ) * (2 * π * Complex.I)) * 0 + 2 * 0
      from by ring]
  refine Tendsto.add (Tendsto.sub tendsto_const_nhds
    ((aux_tendsto_tsum_cexp_pnat z).const_mul (2 / (z : ℂ) * (2 * π * Complex.I)))) ?_
  exact Tendsto.const_mul (2 : ℂ) (tendsto_comp_pnat_val tendsto_inv_atTop_nhds_zero_nat)

lemma tendsto_tsum_one_div_linear_sub_succ_eq :
    Tendsto (fun N : ℕ+ ↦ ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
    ∑' m : ℤ, (1 / ((m : ℂ) * (z : ℂ) + n) - 1 / (m * (z : ℂ) + n + 1))) atTop
    (𝓝 (-2 * π * Complex.I / (z : ℂ))) := by
  have key : ∀ N : ℕ+, ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
      ∑' m : ℤ, (1 / ((m : ℂ) * (z : ℂ) + n) - 1 / (m * (z : ℂ) + n + 1))
      = ∑' m : ℤ, ∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
        (1 / ((m : ℂ) * (z : ℂ) + n) - 1 / (m * (z : ℂ) + n + 1)) := by
    intro N
    rw [Summable.tsum_finsetSum (fun i _ ↦
      (summable_left_one_div_linear_sub_one_div_linear z i (i + 1)).congr
        (fun m ↦ by simp only [Int.cast_add]; ring))]
  simp only [telescope_aux, aux_tsum_identity_1] at key
  rw [funext key, show -2 * π * Complex.I / (z : ℂ)
      = 0 + -2 * π * Complex.I / (z : ℂ) from by ring]
  refine Tendsto.add ?_ ?_
  · have h2 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).const_mul (-2 : ℂ)
    rw [mul_zero] at h2
    rw [show (fun N : ℕ+ ↦ -(2 / ((N : ℕ) : ℂ)))
        = fun N : ℕ+ ↦ (-2 : ℂ) * (((N : ℕ) : ℂ))⁻¹ from by funext N; ring]
    exact tendsto_comp_pnat_val h2
  · exact (aux_tendsto_tsum z).congr fun N ↦ (aux_tsum_identity_2 z N).symm

/- These are the two key lemmas: swapping the order of summation gives results differing
by `-2 * π * I / z`. -/
lemma tsum_symmetricIco_tsum_sub_eq :
    ∑'[symmetricIco ℤ] n : ℤ, ∑' m : ℤ, (1 / ((m : ℂ) * (z : ℂ) + n) - 1 / (m * (z : ℂ) + n + 1)) =
    -2 * π * Complex.I / (z : ℂ) := by
  apply HasSum.tsum_eq
  rw [hasSum_symmetricIco_int_iff]
  exact tendsto_of_tendsto_comp_pnat_val (tendsto_tsum_one_div_linear_sub_succ_eq z)

lemma tsum_tsum_symmetricIco_sub_eq :
    ∑' m : ℤ, ∑'[symmetricIco ℤ] n : ℤ, (1 / ((m : ℂ) * (z : ℂ) + n) - 1 / (m * (z : ℂ) + n + 1)) = 0 := by
  rw [tsum_congr (tsum_symmetricIco_linear_sub_linear_add_one_eq_zero z)]
  exact tsum_zero

end Auxiliary

/-! ## The slash action on `G2` and `E2` -/

/-- This is an auxiliary correction term for proving how E2 transforms. It allows us to work with
nicer indexing sets for our infinite sums. The key is the `aux_identity` below. -/
def δ (x : Fin 2 → ℤ) : ℂ := if x = ![0, 0] then 1 else if x = ![0, -1] then 2 else 0

@[simp]
lemma δ_eq : δ ![0, 0] = 1 := by simp [δ]

@[simp]
lemma δ_eq_two : δ ![0, -1] = 2 := by simp [δ]

lemma δ_eventually_cofinite : δ =ᶠ[cofinite] 0 := by
  filter_upwards [eventually_cofinite_ne (![0, 0] : Fin 2 → ℤ),
    eventually_cofinite_ne (![0, -1] : Fin 2 → ℤ)] with x hx hx'
  simp_all [δ]

/-- This term gives an alternative infinite sum for G2 which is absolutely convergent. -/
abbrev G2Term (z : ℍ) (m : Fin 2 → ℤ) : ℂ :=
    (((m 0 : ℂ) * (z : ℂ) + m 1) ^ 2 * ((m 0 : ℂ) * (z : ℂ) + m 1 + 1))⁻¹ + δ m

lemma G2Term_summable (z : ℍ) : Summable (G2Term z) := by
  have H : Summable fun m ↦ G2Term z m - δ m := by
    simp_rw [G2Term, add_sub_cancel_right]
    apply summable_of_isBigO_rpow_norm (a := 3) (by linarith)
    simpa [pow_three, pow_two, ← mul_assoc] using ((isBigO_linear_add_const_vec z 0 1).mul
      (isBigO_linear_add_const_vec z 0 0)).mul (isBigO_linear_add_const_vec z 0 0)
  refine H.congr_cofinite ?_
  filter_upwards [δ_eventually_cofinite] with m hm
  simp [hm]

-- This is the version we use the most.
lemma G2Term_prod_summable (z : ℍ) : Summable (fun p : ℤ × ℤ ↦ G2Term z ![p.1, p.2]) := by
  apply (finTwoArrowEquiv _).symm.summable_iff.mpr (G2Term_summable z)

lemma aux_identity (z : ℍ) (b n : ℤ) : ((b : ℂ) * (z : ℂ) + n + 1)⁻¹ *
    (((b : ℂ) * (z : ℂ) + n) ^ 2)⁻¹ + (δ ![b, n]) +
    (((b : ℂ) * (z : ℂ) + n)⁻¹ - ((b : ℂ) * (z : ℂ) + n + 1)⁻¹) =
    (((b : ℂ) * (z : ℂ) + n) ^ 2)⁻¹ := by
  by_cases h : b = 0 ∧ n = 0
  · simp [h.1, h.2]
  · simp only [not_and] at h
    by_cases hb : b = 0
    · by_cases hn : n = -1
      · simp [hb, hn, δ_eq_two]
        ring
      · have hn0 : (n : ℂ) ≠ 0 := by
          intro hc
          have h2 : (n : ℤ) = 0 := by exact_mod_cast hc
          exact h hb h2
        have hn1 : (n : ℂ) + 1 ≠ 0 := by
          intro hc
          have h2 : (n : ℤ) + 1 = 0 := by exact_mod_cast hc
          exact hn (by omega)
        simp [δ, h, hb, hn]
        grind
    · have h0 : (b : ℂ) * (z : ℂ) + n + 1 ≠ 0 := by
        simpa [add_assoc] using linear_ne_zero (cd := ![b, n + 1]) z
          (vecTwo_ne_zero (Or.inl (Int.cast_ne_zero.mpr hb)))
      have h1 : (b : ℂ) * (z : ℂ) + n ≠ 0 := by
        simpa using linear_ne_zero (cd := ![b, n]) z
          (vecTwo_ne_zero (Or.inl (Int.cast_ne_zero.mpr hb)))
      simp [δ]
      grind

/-- This shows `G2` can be defined as a certain absolutely convergent double sum. -/
lemma G2_eq_tsum_G2Term (z : ℍ) : G2 z = ∑' m, ∑' n, G2Term z ![m, n] := by
  set t := ∑' m, ∑' n, (G2Term z ![m, n])
  rw [G2, show t = t + 0 by ring, ← tsum_tsum_symmetricIco_sub_eq z, ← Summable.tsum_add]
  · rw [← tsum_eq_of_summable_unconditional (L := symmetricIcc ℤ)]
    · congr with a
      rw [e2Summand, tsum_eq_of_summable_unconditional
        (summable_right_one_div_linear_sub_one_div_linear_succ z a), ← Summable.tsum_add
        ((G2Term_prod_summable z).prod_factor _)
        (summable_right_one_div_linear_sub_one_div_linear_succ z a)]
      exact tsum_congr (fun b ↦ by simp [eisSummand, G2Term, aux_identity z a b, zpow_ofNat])
    · simpa only [tsum_symmetricIco_linear_sub_linear_add_one_eq_zero z, add_zero]
        using (G2Term_prod_summable z).prod
  · exact (G2Term_prod_summable z).prod
  · exact summable_zero.congr
      fun b ↦ by simp [← tsum_symmetricIco_linear_sub_linear_add_one_eq_zero z b]

lemma G2_S_action_eq_tsum_G2Term (z : ℍ) : ((z : ℂ) ^ 2)⁻¹ * G2 (ModularGroup.S • z) -
    -2 * π * Complex.I / (z : ℂ) =
    ∑' n : ℤ, ∑' m : ℤ, G2Term z ![m, n] := by
  rw [← tsum_symmetricIco_tsum_sub_eq z, ← tsum_symmetricIco_tsum_eq_S_act z,
    ← tsum_eq_of_summable_unconditional (L := symmetricIco ℤ), ← Summable.tsum_sub]
  · apply tsum_congr (fun N ↦ ?_)
    rw [← Summable.tsum_sub]
    · apply tsum_congr (fun M ↦ ?_)
      simp only [one_div, G2Term, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_inv_rev]
      nth_rw 1 [← aux_identity z M N]
      ring
    · simpa using linear_left_summable (ne_zero z) N le_rfl
    · simpa [add_assoc] using summable_left_one_div_linear_sub_one_div_linear z N (N + 1)
  · apply HasSum.summable (a := ((z : ℂ) ^ 2)⁻¹ * G2 (ModularGroup.S • z))
    rw [hasSum_symmetricIco_int_iff]
    refine (tendsto_double_sum_S_act z).congr (fun x ↦ ?_)
    rw [Summable.tsum_finsetSum (fun i _ ↦ ?_)]
    simpa using linear_left_summable (ne_zero z) i (k := 2) (by simp)
  · apply HasSum.summable (a := -2 * π * Complex.I / (z : ℂ))
    rw [hasSum_symmetricIco_int_iff]
    exact tendsto_of_tendsto_comp_pnat_val (tendsto_tsum_one_div_linear_sub_succ_eq z)
  · have hG := G2Term_summable z
    rw [← ((finTwoArrowEquiv _).trans (Equiv.prodComm _ _)).symm.summable_iff] at hG
    exact hG.prod

lemma tsum_G2Term_eq_tsum (z : ℍ) : ∑' (m : Fin 2 → ℤ), G2Term z m =
    ∑' m : ℤ, ∑' n : ℤ, G2Term z ![m, n] := by
  rw [← (finTwoArrowEquiv _).symm.tsum_eq]
  exact Summable.tsum_prod' (G2Term_prod_summable z) ((G2Term_prod_summable z).prod_factor)

lemma tsum_G2Term_eq_tsum' (z : ℍ) : ∑' (m : Fin 2 → ℤ), G2Term z m =
    ∑' n : ℤ, ∑' m : ℤ, G2Term z ![m, n] := by
  rw [Summable.tsum_comm', tsum_G2Term_eq_tsum]
  · exact G2Term_prod_summable z
  · exact (G2Term_prod_summable z).prod_factor
  · have H := G2Term_summable z
    rw [← ((finTwoArrowEquiv _).trans (Equiv.prodComm _ _)).symm.summable_iff] at H
    exact H.prod_factor

/-! ### The slash action -/

section transform

/-- This is the key identity for how `G2` transforms under the slash action by `S`. -/
lemma G2_S_transform (z : ℍ) : G2 z = ((z : ℂ) ^ 2)⁻¹ * G2 (ModularGroup.S • z) -
    -2 * π * Complex.I / (z : ℂ) := by
  rw [G2_S_action_eq_tsum_G2Term, G2_eq_tsum_G2Term z, ← tsum_G2Term_eq_tsum',
  tsum_G2Term_eq_tsum]

lemma G2_T_transform : G2 ∣[(2 : ℤ)] ModularGroup.T = G2 := by
  ext z
  simp [SL_slash_def, modular_T_smul z, G2_eq_tsum_cexp z, denom_apply,
    ← exp_periodic.nat_mul 1 (2 * π * Complex.I * (z : ℂ))]
  rw [G2_eq_tsum_cexp ((1 : ℝ) +ᵥ z)]
  simp [UpperHalfPlane.coe_vadd, ModularGroup.coe_T, mul_add]
  grind

lemma G2_slash_action (γ : SL(2, ℤ)) : G2 ∣[(2 : ℤ)] γ = G2 - D2 γ := by
  have hgen : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    simp [SpecialLinearGroup.SL2Z_generators]
  induction hgen using Subgroup.closure_induction with
  | one => simp
  | mem g hg =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with (h1 | h2)
      · ext z
        simp only [Pi.sub_apply, h1, D2_S z, SlashInvariantForm.slash_S_apply G2 2 z, mul_comm,
          G2_S_transform z, modular_S_smul]
        ring_nf
        aesop
      · simpa only [h2, D2_T, sub_zero] using G2_T_transform
  | mul g h _ _ ig ih =>
      rw [SlashAction.slash_mul, ig, sub_slash, ih, D2_mul]
      abel
  | inv g _ ig =>
      have H1 : (G2 ∣[(2 : ℤ)] g) ∣[(2 : ℤ)] g⁻¹ = (G2 - D2 g) ∣[(2 : ℤ)] g⁻¹ := by
        rw [ig]
      rwa [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one, sub_slash,
        D2_inv, sub_neg_eq_add, eq_comm, ← eq_sub_iff_add_eq] at H1

lemma E2_slash_action (γ : SL(2, ℤ)) :
    E2 ∣[(2 : ℤ)] γ = E2 - (1 / (2 * riemannZeta 2)) • D2 γ := by
  ext z
  simp [E2, SL_smul_slash, G2_slash_action γ, mul_sub]

/-- `E2` is invariant under the weight-2 slash action of `T`, since the defect `D2 T` vanishes. -/
lemma E2_T_transform : E2 ∣[(2 : ℤ)] ModularGroup.T = E2 := by
  simp [E2_slash_action, D2_T]

end transform

end EisensteinSeries

namespace ModularForm

/-! ## The eta section: log-derivative of the Dedekind eta function -/

private theorem one_sub_eta_logDeriv_eq (z : ℂ) (n : ℕ) :
    logDeriv (1 - eta_q n ·) z = 2 * π * Complex.I * (n + 1) * -eta_q n z / (1 - eta_q n z) := by
  have h2 : (fun x ↦ 1 - cexp (2 * ↑π * Complex.I * (n + 1) * x)) =
      ((fun w ↦ 1 - 1 * cexp w) ∘ fun x ↦ 2 * ↑π * Complex.I * (n + 1) * x) := by aesop
  have h3 : deriv (fun x : ℂ ↦ (2 * π * Complex.I * (n + 1) * x)) =
      fun _ ↦ 2 * π * Complex.I * (n + 1) := by
    funext y
    simpa using deriv_const_mul (2 * π * Complex.I * (n + 1)) (d := fun (x : ℂ) ↦ x) (x := y)
  simp_rw [eta_q_eq_cexp, h2, logDeriv_one_sub_mul_cexp_comp 1
    (g := fun x ↦ (2 * π * Complex.I * (n + 1) * x)) (by fun_prop), h3]
  simp

lemma eta_tprod_ne_zero {z : ℂ} (hz : z ∈ upperHalfPlaneSet) : ∏' n, (1 - eta_q n z) ≠ 0 := by
  refine tprod_one_add_ne_zero_of_summable (f := fun n ↦ -eta_q n z) ?_ ?_
  · exact fun i ↦ by simpa using one_sub_eta_q_ne_zero i hz
  · simpa [eta_q, ← summable_norm_iff] using summable_eta_q ⟨z, hz⟩

lemma differentiableAt_eta_tprod {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    DifferentiableAt ℂ (fun x ↦ ∏' n, (1 - eta_q n x)) z := by
  refine (multipliableLocallyUniformlyOn_eta.hasProdLocallyUniformlyOn.differentiableOn ?_
    isOpen_upperHalfPlaneSet z hz).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)
  filter_upwards with b
  simpa [Finset.prod_fn] using DifferentiableOn.finset_prod (by fun_prop)

lemma logDeriv_qParam (h : ℝ) (z : ℂ) :
    logDeriv (Periodic.qParam h) z = 2 * π * Complex.I / h := by
  have hq : Periodic.qParam h = cexp ∘ ((2 * π * Complex.I / h) * ·) := by
    ext
    grind [Periodic.qParam]
  rw [hq, logDeriv_comp (by fun_prop) (by fun_prop)]
  have h3 : deriv (fun x : ℂ ↦ ((2 * π * Complex.I / h) * x)) =
      fun _ ↦ 2 * π * Complex.I / h := by
    funext y
    simpa using deriv_const_mul (2 * π * Complex.I / h) (d := fun (x : ℂ) ↦ x) (x := y)
  rw [h3]
  simp [logDeriv]

lemma summable_logDeriv_one_sub_eta_q {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    Summable fun i ↦ logDeriv (1 - eta_q i ·) z := by
  have hq : ‖Periodic.qParam 1 z‖ < 1 := by
    simpa [Periodic.qParam] using norm_exp_two_pi_I_lt_one ⟨z, hz⟩
  have h := summable_norm_pow_mul_geometric_div_one_sub 1 hq
  convert ((summable_nat_add_iff 1).mpr h).mul_left (-2 * π * Complex.I) using 1 with n
  grind [one_sub_eta_logDeriv_eq]

open EisensteinSeries in
lemma logDeriv_eta_eq_E2 (z : ℍ) : logDeriv eta z = (π * Complex.I / 12) * E2 z := by
  unfold eta
  rw [logDeriv_mul (z : ℂ) (Periodic.qParam_ne_zero (z : ℂ)) (eta_tprod_ne_zero z.im_pos)
    (by fun_prop) (differentiableAt_eta_tprod z.im_pos)]
  have HG := logDeriv_tprod_eq_tsum (s := upperHalfPlaneSet) isOpen_upperHalfPlaneSet
    (x := ⟨(z : ℂ), z.im_pos⟩) (fun i ↦ one_sub_eta_q_ne_zero i z.im_pos) (fun i ↦ by fun_prop)
    (summable_logDeriv_one_sub_eta_q z.im_pos) multipliableLocallyUniformlyOn_eta
    (eta_tprod_ne_zero z.im_pos)
  simp only [logDeriv_qParam 24 (z : ℂ), HG, tsum_logDeriv_eta_q (z : ℂ), E2, one_div,
    mul_inv_rev, Pi.smul_apply, smul_eq_mul]
  rw [G2_eq_tsum_cexp z, riemannZeta_two, ← tsum_pow_div_one_sub_eq_tsum_sigma
    (norm_exp_two_pi_I_lt_one z) (k := 1), mul_sub, sub_eq_add_neg, mul_add]
  simp [eta_q_eq_pow, ← tsum_mul_left, tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦
    (n : ℂ) * cexp (2 * π * Complex.I * (z : ℂ)) ^ n /
      (1 - cexp (2 * π * Complex.I * (z : ℂ)) ^ n)), ← tsum_neg]
  grind

end ModularForm

end
