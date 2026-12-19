import Mathlib
import Imscribing.IUTT

open Matrix

#check @Matrix.rank
#check @Matrix.mulVecLin_one
#check @FiniteDimensional.finrank_fintype_fun_eq_card
#check @Submodule.finrank_top
#check @Prod.swap_swap

example (k : ℕ) : (1 : Matrix (Fin k) (Fin k) ℂ).rank = k := by
  simp [Matrix.rank_one]

example : Function.Surjective (Matrix.mulVecLin (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  simp [Matrix.mulVecLin_one]

example (n : ℕ) : (⟨0, (n : ℝ)⟩ : ℂ).im = (n : ℝ) := rfl

example (a : ℂ) (h : -a = a) : a = 0 := by
  have h2 : (2 : ℂ) * a = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h2 with h3 | h3
  · norm_num at h3
  · exact h3

def Z2 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def X2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def N2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def P02 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

example : X2 * Z2 = -(Z2 * X2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X2, Z2, Matrix.mul_apply, Fin.sum_univ_two]

example : P02 * N2 - N2 * P02 = N2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P02, N2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply]

example (T : Matrix (Fin 2) (Fin 2) ℂ) (h : T * Z2 = Z2 * T) : T 0 1 = 0 := by
  have h01 := congrFun (congrFun h 0) 1
  simp [Z2, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have h2 : (2 : ℂ) * T 0 1 = 0 := by linear_combination h01
  rcases mul_eq_zero.mp h2 with h3 | h3
  · norm_num at h3
  · exact h3

def swapLin : ((Fin 2 × Fin 2) → ℂ) →ₗ[ℂ] ((Fin 2 × Fin 2) → ℂ) where
  toFun v p := v p.swap
  map_add' v w := by funext p; simp
  map_smul' c v := by funext p; simp

example : swapLin.comp swapLin = LinearMap.id := by
  ext v p
  simp [swapLin, Prod.swap_swap]

example : swapLin ≠ LinearMap.id := by
  intro h
  have e := LinearMap.ext_iff.mp h (Pi.single (0, 1) (1 : ℂ))
  have e2 := congrFun e (1, 0)
  simp [swapLin, Pi.single_apply] at e2

example (x : Imscribing.IUTT.State) : x.positive.union x.negative = x :=
  Imscribing.IUTT.binary_recovery x
