import Imscribing.Millennium.SIC_D4_Explicit

namespace SIC.D4.Explicit
open Millennium.SIC_POVM_Stark

/- Shows the definition needed for the norm half. -/
#print Millennium.SIC_POVM_Stark.wh_normSq

private lemma fin4_mk0 {h : (0:ℕ) < 4} : (⟨0, h⟩ : Fin 4) = 0 := rfl
private lemma fin4_mk1 {h : (1:ℕ) < 4} : (⟨1, h⟩ : Fin 4) = 1 := rfl
private lemma fin4_mk2 {h : (2:ℕ) < 4} : (⟨2, h⟩ : Fin 4) = 2 := rfl
private lemma fin4_mk3 {h : (3:ℕ) < 4} : (⟨3, h⟩ : Fin 4) = 3 := rfl

lemma psi_equiangular : ∀ (a b : Fin 4), (a, b) ≠ (0, 0) →
    (((4 : ℕ) : ℝ) + 1) * ‖wh_inner 4 psi (D_ah 4 a b 0 psi)‖ ^ 2 = 1 := by
  intro a b hab
  rw [psi_inner_scale, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    ← Complex.normSq_eq_norm_sq]
  norm_num
  fin_cases a <;> fin_cases b <;> simp only [fin4_mk0, fin4_mk1, fin4_mk2, fin4_mk3]
  · exact absurd rfl hab
  · show 5 * (A1 ^ 2 * _) = 1; linear_combination d4_overlap_0_1
  · show 5 * (A1 ^ 2 * _) = 1; linear_combination d4_overlap_0_2
  · show 5 * (A1 ^ 2 * _) = 1; linear_combination d4_overlap_0_3
  · show 5 * (A1 ^ 2 * _) = 1; linear_combination d4_overlap_1_0
  · show 5 * (A1 ^ 2 * _) = 1; linear_combination d4_overlap_1_1
  · show 5 * (A1 ^ 2 * _) = 1; linear_combination d4_overlap_1_2
  · show 5 * (A1 ^ 2 * _) = 1; linear_combination d4_overlap_1_3
  · show 5 * (A1 ^ 2 * _) = 1; linear_combination d4_overlap_2_0
  · show 5 * (A1 ^ 2 * _) = 1; linear_combination d4_overlap_2_1
  · show 5 * (A1 ^ 2 * _) = 1; linear_combination d4_overlap_2_2
  · show 5 * (A1 ^ 2 * _) = 1; linear_combination d4_overlap_2_3
  · show 5 * (A1 ^ 2 * _) = 1; linear_combination d4_overlap_3_0
  · show 5 * (A1 ^ 2 * _) = 1; linear_combination d4_overlap_3_1
  · show 5 * (A1 ^ 2 * _) = 1; linear_combination d4_overlap_3_2
  · show 5 * (A1 ^ 2 * _) = 1; linear_combination d4_overlap_3_3

#print axioms psi_equiangular

end SIC.D4.Explicit
