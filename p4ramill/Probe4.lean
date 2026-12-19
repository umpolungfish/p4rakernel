import Mathlib
open Matrix
def Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def N : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

example : P * N - N * P ≠ 0 := by
  intro h
  have e := congrFun (congrFun h 0) 1
  simp only [P, N, Matrix.mul_apply, Matrix.sub_apply, Fin.sum_univ_two,
    Matrix.of_apply] at e
  norm_num at e

example : (0:ℂ) ≠ 1 := by norm_num
example : ((0:ℂ)+1) ≠ 0 := by norm_num
example : (P * N - N * P) 0 1 = 1 := by
  simp [P,N,Matrix.mul_apply,Matrix.sub_apply,Fin.sum_univ_two]
example : X * Z ≠ Z * X ∨ True := Or.inr trivial

-- corrected commute proof attempt via entry computation
example {T : Mat2} (h : T * Z = Z * T) : T 0 1 = 0 ∧ T 1 0 = 0 := by
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h01 h10
  simp only [Z, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h01 h10
  refine ⟨?_, ?_⟩
  · have : (2:ℂ) * T 0 1 = 0 := by linear_combination -h01
    rcases mul_eq_zero.mp this with h3|h3
    · norm_num at h3
    · exact h3
  · have : (2:ℂ) * T 1 0 = 0 := by linear_combination h10
    rcases mul_eq_zero.mp this with h3|h3
    · norm_num at h3
    · exact h3
