import Mathlib
open Matrix
def Z2 : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,-1]
def X2 : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;1,0]
def N2 : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;0,0]
def P02 : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,0]

-- Entry proofs over ℂ: ext + fin_cases + simp
example : Z2 * Z2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Z2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
example : X2 * Z2 = -(Z2 * X2) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [X2, Z2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]
example : P02 * N2 - N2 * P02 = N2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [P02, N2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply]
example : Z2 * X2 * Z2 = -X2 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [X2, Z2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]
example : (Z2^2) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Z2, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

-- commute criterion: evaluate entries numerically first via norm_num
example {T : Matrix (Fin 2) (Fin 2) ℂ} (h : T * Z2 = Z2 * T) : T 0 1 = 0 := by
  have h01 := congrFun (congrFun h 0) 1
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h01
  simp only [Z2, Matrix.of_apply] at h01
  norm_num at h01
  have h2 : (2:ℂ) * T 0 1 = 0 := by linear_combination -h01
  rcases mul_eq_zero.mp h2 with h3|h3
  · norm_num at h3
  · exact h3

-- swapInvolutive
def swapOp : ((Fin 2 × Fin 2) → ℂ) →ₗ[ℂ] ((Fin 2 × Fin 2) → ℂ) where
  toFun v p := v p.swap
  map_add' v w := by funext p; simp
  map_smul' c v := by funext p; simp
example : swapOp.comp swapOp = LinearMap.id := by
  apply LinearMap.ext fun v => ?_
  funext p
  simp only [LinearMap.comp_apply, LinearMap.id_apply, swapOp]
  exact congrFun (congrArg v rfl) p.swap |>.trans (by rw [Prod.swap_swap])
example : swapOp.comp swapOp = LinearMap.id := by
  ext v p
  show v (p.swap.swap) = v p
  rw [Prod.swap_swap]

-- rank identity
example : Function.Surjective (Matrix.mulVecLin (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [Matrix.mulVecLin_one]; exact Function.surjective_id
example (n : ℕ) : (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℂ).rank = n+2 := by
  simp
example : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp
example (n : ℕ) : (((n:ℂ) * Complex.I)).im = (n:ℝ) := by simp
example : ((Complex.I).im ≠ 0) := by simp
example : (0:ℂ) * (1:ℂ) = 0 := by norm_num
example : Matrix.det (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by simp
