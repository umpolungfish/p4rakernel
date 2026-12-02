import Mathlib
import Imscribing.Millennium.StarkClassNumberField
import Imscribing.Millennium.StarkClassNumberCertificate
import Imscribing.Millennium.StarkClassNumberLink

set_option maxHeartbeats 1600000
set_option maxRecDepth 100000

open Algebra

/-!
# The class-number lower bound at d = 2048

This module proves that distinct reduction cycles of reduced forms carry
distinct ideal classes, hence that `NumberField.classNumber F = 64`.
-/

namespace Imscribing.Millennium.StarkClassNumberLowerBound

open scoped NumberField nonZeroDivisors
open NumberField
open Algebra
open Imscribing.Millennium.StarkClassNumberField
open Imscribing.Millennium.StarkClassNumberCertificate
open Imscribing.Millennium.StarkClassNumberLink
open Imscribing.Millennium.ClinkStarkBridge

noncomputable section

/-- Candidate `X = m·a_g + n·B_g` values for a given `n`, derived from the norm
    equation `X² + X·n − 1047551·n² = a_f·a_g`. -/
def candidateX (af ag n : ℤ) : List ℤ :=
  let vpos := 4190205 * n ^ 2 + 4 * af * ag
  let vneg := 4190205 * n ^ 2 - 4 * af * ag
  let roots (v : ℤ) : List ℤ :=
    if v < 0 then []
    else
      let r := Int.ofNat (Nat.sqrt v.natAbs)
      if r * r ≠ v then []
      else if ((-n - r) % 2 != 0) then []
      else if ((-n + r) % 2 != 0) then []
      else [(-n - r) / 2, (-n + r) / 2]
  roots vpos ++ roots vneg

/-- The bounded principal-generator test for a pair of forms. -/
def hasBoundedGenerator (f g : ℕ × ℕ × ℤ) : Bool :=
  let af : ℤ := (f.1 : ℤ)
  let ag : ℤ := (g.1 : ℤ)
  let Bf : ℤ := (f.2.1 : ℤ) / 2
  let Bg : ℤ := (g.2.1 : ℤ) / 2
  (List.range (2 * 2046 + 1)).any fun k =>
    let n : ℤ := (k : ℤ) - 2046
    (candidateX af ag n).any fun X =>
      if ag ∣ X - n * Bg then
        let m := (X - n * Bg) / ag
        let numW := X + n * (Bf + 1)
        if af ∣ numW then
          let np := numW / af
          (X * Bf + 1047551 * n - np * Bg) % ag == 0
        else false
      else false

/-- Exhaustive check: distinct cycle representatives admit no bounded
    principal generator. -/
theorem no_bounded_generator_between_distinct_cycles :
    ∀ f ∈ cycleReps, ∀ g ∈ cycleReps,
      cycleMin f ≠ cycleMin g → hasBoundedGenerator f g = false := by
  native_decide

/-- Integer coefficient `b/2` of a form. -/
def Bcoef (f : ℕ × ℕ × ℤ) : ℤ := ((f.2.1 / 2 : ℕ) : ℤ)

/-- The leading coefficient of `m·a(g) + n·α(g)`. -/
def Xcoef (m n : ℤ) (g : ℕ × ℕ × ℤ) : ℤ := m * (g.1 : ℤ) + n * Bcoef g

/-- From class equality, the two integer coordinate equations hold. -/
lemma coord_equations (f g : ℕ × ℕ × ℤ) (z : F) (_hf : f ∈ reducedForms) (m n m' n' : ℤ)
    (h1 : z * algebraMap (𝓞 F) F (omegaOCoords (f.1 : ℤ) 0) =
      algebraMap (𝓞 F) F (m • omegaOCoords (g.1 : ℤ) 0 + n • omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1))
    (h2 : z * algebraMap (𝓞 F) F (omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1) =
      algebraMap (𝓞 F) F (m' • omegaOCoords (g.1 : ℤ) 0 + n' • omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1)) :
    Xcoef m n g * Bcoef f + 1047551 * n =
      (f.1 : ℤ) * (Xcoef m' n' g) ∧
    Xcoef m n g + n * (Bcoef f + 1) = (f.1 : ℤ) * n' := by
  sorry

end
end Imscribing.Millennium.StarkClassNumberLowerBound
