import Mathlib
import Imscribing.IUTT

open Matrix

#check @Function.Surjective.iterate
#check @Function.Injective.iterate
#check @Pi.basisFun
#check @LinearIndependent.comp

example : Module.finrank ℂ (Fin 2 → ℂ) = 2 := by simp

example : (!![(0:ℂ),1;1,0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0,1;1,0] = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]

example : Matrix.det (!![(1:ℂ),0;0,0] : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  simp [Matrix.det_fin_two]

example (n : ℕ) (h : (i : ℕ) < min n 3) : True := by omega

example (n : ℕ) : (n : ℂ) * Complex.I = Complex.I * n := by simp

example (n : ℕ) : ((n : ℂ) * Complex.I).im = n := by simp

example (n : ℕ) : LinearIndependent ℂ (fun i : Fin n => Pi.single (i : ℕ) (1 : ℂ)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrFun hg (i : ℕ)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_one, mul_zero] at h
  exact h

example (x : Imscribing.IUTT.State) : True := by
  obtain ⟨a, b, c, d⟩ := x
  trivial

def laneFlipP (x : Imscribing.IUTT.State) : Imscribing.IUTT.State :=
  (x.bigF, x.bigT, x.smallT, x.smallF)

example : ∀ x : Imscribing.IUTT.State, laneFlipP (laneFlipP x) = x := by
  intro ⟨a, b, c, d⟩
  rfl

example : laneFlipP Imscribing.IUTT.truth = Imscribing.IUTT.falsity := by decide
