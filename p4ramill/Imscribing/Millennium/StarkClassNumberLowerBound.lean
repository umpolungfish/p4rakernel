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

The finite ingredient is a bounded search for a principal generator relating
two form ideals. For reduced forms `f, g` with `classOfForm f = classOfForm g`
there is `z` with `z · I(f) = I(g)`. Multiplying by a power of the fundamental
unit puts `1 ≤ z < ε`; writing `z = (X + n·ω)/a_f` the embedding bounds force
`|n| ≤ 2046`. The coordinate conditions and the norm relation are then the
integer equations checked exhaustively against the 64 cycle representatives.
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

/-- Membership in a form ideal is an integral combination of its two generators. -/
lemma mem_formIdeal_coeffs (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) (z : 𝓞 F) :
    z ∈ formIdeal f ↔ ∃ p q : ℤ,
      p • omegaOCoords (f.1 : ℤ) 0 + q • omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1 = z := by
  simpa using (mem_x_formIdeal f hf (1 : 𝓞 F) z)

/-- The α generator of a form ideal. -/
abbrev alphaO (f : ℕ × ℕ × ℤ) : 𝓞 F :=
  omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1

/-- The a generator of a form ideal. -/
abbrev aO (f : ℕ × ℕ × ℤ) : 𝓞 F :=
  omegaOCoords (f.1 : ℤ) 0

/-- From class equality, a nonzero field element `z` sends the generator pair
    of `I(f)` to an integral combination of the generator pair of `I(g)`, with
    an inverse integral combination coming back. -/
lemma class_eq_scaled_coeffs (f g : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) (hg : g ∈ reducedForms)
    (hclass : classOfForm f hf = classOfForm g hg) :
    ∃ z : F, z ≠ 0 ∧
      ∃ m n m' n' m₂ n₂ m₃ n₃ : ℤ,
        z * (algebraMap (𝓞 F) F (aO f)) =
          algebraMap (𝓞 F) F (m • aO g + n • alphaO g) ∧
        z * (algebraMap (𝓞 F) F (alphaO f)) =
          algebraMap (𝓞 F) F (m' • aO g + n' • alphaO g) ∧
        z⁻¹ * (algebraMap (𝓞 F) F (aO g)) =
          algebraMap (𝓞 F) F (m₂ • aO f + n₂ • alphaO f) ∧
        z⁻¹ * (algebraMap (𝓞 F) F (alphaO g)) =
          algebraMap (𝓞 F) F (m₃ • aO f + n₃ • alphaO f) := by
  rcases class_eq_exists f g hf hg hclass with ⟨x, y, hx, hy, hxy⟩
  let z : F := (algebraMap (𝓞 F) F x) / (algebraMap (𝓞 F) F y)
  have hyF : (algebraMap (𝓞 F) F y) ≠ 0 := by
    intro h0
    exact hy (IsFractionRing.injective (𝓞 F) F (by simpa using h0))
  have hxmem (w : 𝓞 F) (hw : w ∈ formIdeal f) :
      x * w ∈ Ideal.span ({x} : Set (𝓞 F)) * formIdeal f := by
    rw [Ideal.mem_span_singleton_mul]
    exact ⟨w, hw, rfl⟩
  have hymem (w : 𝓞 F) (hw : w ∈ formIdeal g) :
      y * w ∈ Ideal.span ({y} : Set (𝓞 F)) * formIdeal g := by
    rw [Ideal.mem_span_singleton_mul]
    exact ⟨w, hw, rfl⟩
  have haf : aO f ∈ formIdeal f := (mem_formIdeal_coeffs f hf (aO f)).2 ⟨1, 0, by simp [aO]⟩
  have half : alphaO f ∈ formIdeal f :=
    (mem_formIdeal_coeffs f hf (alphaO f)).2 ⟨0, 1, by simp [alphaO]⟩
  have hag : aO g ∈ formIdeal g := (mem_formIdeal_coeffs g hg (aO g)).2 ⟨1, 0, by simp [aO]⟩
  have halg : alphaO g ∈ formIdeal g :=
    (mem_formIdeal_coeffs g hg (alphaO g)).2 ⟨0, 1, by simp [alphaO]⟩
  have hxaf := hxmem (aO f) haf
  have hxalf := hxmem (alphaO f) half
  rw [hxy] at hxaf hxalf
  rw [Ideal.mem_span_singleton_mul] at hxaf hxalf
  rcases hxaf with ⟨w1, hw1, hw1eq⟩
  rcases hxalf with ⟨w2, hw2, hw2eq⟩
  rcases (mem_formIdeal_coeffs g hg w1).1 hw1 with ⟨m, n, hmn⟩
  rcases (mem_formIdeal_coeffs g hg w2).1 hw2 with ⟨m', n', hm'n'⟩
  have hyag := hymem (aO g) hag
  have hyalg := hymem (alphaO g) halg
  rw [← hxy] at hyag hyalg
  rw [Ideal.mem_span_singleton_mul] at hyag hyalg
  rcases hyag with ⟨w3, hw3, hw3eq⟩
  rcases hyalg with ⟨w4, hw4, hw4eq⟩
  rcases (mem_formIdeal_coeffs f hf w3).1 hw3 with ⟨m₂, n₂, hm₂n₂⟩
  rcases (mem_formIdeal_coeffs f hf w4).1 hw4 with ⟨m₃, n₃, hm₃n₃⟩
  have hxF : (algebraMap (𝓞 F) F x) ≠ 0 := by
    intro h0
    exact hx (IsFractionRing.injective (𝓞 F) F (by simpa using h0))
  refine ⟨z, ?_, m, n, m', n', m₂, n₂, m₃, n₃, ?_, ?_, ?_, ?_⟩
  · exact div_ne_zero hxF hyF
  · dsimp [z]
    field_simp [hyF]
    rw [← map_mul, ← hw1eq, map_mul, hmn]
  · dsimp [z]
    field_simp [hyF]
    rw [← map_mul, ← hw2eq, map_mul, hm'n']
  · dsimp [z]
    field_simp [hyF]
    rw [← map_mul, ← hw3eq, map_mul, ← hm₂n₂]
  · dsimp [z]
    field_simp [hyF]
    rw [← map_mul, ← hw4eq, map_mul, ← hm₃n₃]

/-- Coefficient extraction for a field element scaling one form ideal to another. -/
lemma scaled_coeffs (f g : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) (hg : g ∈ reducedForms)
    (z : F) (hz : z ≠ 0)
    (hforw : ∀ w : 𝓞 F, w ∈ formIdeal f → ∃ v : 𝓞 F, v ∈ formIdeal g ∧
      z * algebraMap (𝓞 F) F w = algebraMap (𝓞 F) F v)
    (hback : ∀ v : 𝓞 F, v ∈ formIdeal g → ∃ w : 𝓞 F, w ∈ formIdeal f ∧
      z⁻¹ * algebraMap (𝓞 F) F v = algebraMap (𝓞 F) F w) :
    ∃ m n m' n' m₂ n₂ m₃ n₃ : ℤ,
      z * (algebraMap (𝓞 F) F (aO f)) =
        algebraMap (𝓞 F) F (m • aO g + n • alphaO g) ∧
      z * (algebraMap (𝓞 F) F (alphaO f)) =
        algebraMap (𝓞 F) F (m' • aO g + n' • alphaO g) ∧
      z⁻¹ * (algebraMap (𝓞 F) F (aO g)) =
        algebraMap (𝓞 F) F (m₂ • aO f + n₂ • alphaO f) ∧
      z⁻¹ * (algebraMap (𝓞 F) F (alphaO g)) =
        algebraMap (𝓞 F) F (m₃ • aO f + n₃ • alphaO f) := by
  have haf : aO f ∈ formIdeal f := (mem_formIdeal_coeffs f hf (aO f)).2 ⟨1, 0, by simp [aO]⟩
  have hhalf : alphaO f ∈ formIdeal f :=
    (mem_formIdeal_coeffs f hf (alphaO f)).2 ⟨0, 1, by simp [alphaO]⟩
  have hag : aO g ∈ formIdeal g := (mem_formIdeal_coeffs g hg (aO g)).2 ⟨1, 0, by simp [aO]⟩
  have halg : alphaO g ∈ formIdeal g :=
    (mem_formIdeal_coeffs g hg (alphaO g)).2 ⟨0, 1, by simp [alphaO]⟩
  rcases hforw (aO f) haf with ⟨w1, hw1, hw1eq⟩
  rcases hforw (alphaO f) hhalf with ⟨w2, hw2, hw2eq⟩
  rcases (mem_formIdeal_coeffs g hg w1).1 hw1 with ⟨m, n, hmn⟩
  rcases (mem_formIdeal_coeffs g hg w2).1 hw2 with ⟨m', n', hm'n'⟩
  rcases hback (aO g) hag with ⟨w3, hw3, hw3eq⟩
  rcases hback (alphaO g) halg with ⟨w4, hw4, hw4eq⟩
  rcases (mem_formIdeal_coeffs f hf w3).1 hw3 with ⟨m₂, n₂, hm₂n₂⟩
  rcases (mem_formIdeal_coeffs f hf w4).1 hw4 with ⟨m₃, n₃, hm₃n₃⟩
  refine ⟨m, n, m', n', m₂, n₂, m₃, n₃, ?_, ?_, ?_, ?_⟩
  · rw [hw1eq, hmn]
  · rw [hw2eq, hm'n']
  · rw [hw3eq, hm₂n₂]
  · rw [hw4eq, hm₃n₃]

/-- A nonzero field element, or its inverse, has a unit multiple whose real
    embedding lies in `[1, ε)`. -/
lemma exists_normalized (z : F) (hz : z ≠ 0) :
    ∃ w : F, w ≠ 0 ∧
      (∃ k : ℤ, w = z * epsilonF ^ k ∨ w = z⁻¹ * epsilonF ^ k) ∧
      1 ≤ |real_embedding_F w| ∧ |real_embedding_F w| < epsilonReal 2048 := by
  have heps_ne : epsilonF ≠ 0 := by
    intro h0
    have hn := norm_epsilonF
    rw [h0] at hn
    norm_num at hn
  have heps_gt : 1 < epsilonReal 2048 := one_lt_epsilonReal 2048 (by norm_num)
  let t : ℝ := |real_embedding_F z|
  have htpos : 0 < t := by
    dsimp [t]
    exact abs_pos.mpr (by
      intro h0
      apply hz
      apply real_embedding_F.injective
      simpa using h0)
  by_cases ht : 1 ≤ t
  · rcases exists_nat_pow_near ht heps_gt with ⟨n, hnlow, hnhigh⟩
    let k : ℤ := -(n : ℤ)
    let w : F := z * epsilonF ^ k
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · exact mul_ne_zero hz (zpow_ne_zero k heps_ne)
    · exact ⟨k, Or.inl rfl⟩
    · dsimp [w, t] at hnlow hnhigh ⊢
      rw [map_mul, map_zpow₀, realEmbedding_epsilonF]
      rw [abs_mul, abs_zpow, abs_of_pos (by positivity : 0 < epsilonReal 2048)]
      rw [zpow_neg, zpow_natCast]
      rw [← div_eq_mul_inv]
      rw [one_le_div (pow_pos (by linarith) n)]
      exact hnlow
    · dsimp [w, t] at hnlow hnhigh ⊢
      rw [map_mul, map_zpow₀, realEmbedding_epsilonF]
      rw [abs_mul, abs_zpow, abs_of_pos (by positivity : 0 < epsilonReal 2048)]
      rw [zpow_neg, zpow_natCast]
      rw [← div_eq_mul_inv]
      rw [div_lt_iff₀ (pow_pos (by linarith) n)]
      simpa [pow_succ, mul_comm] using hnhigh
  · have ht' : 1 ≤ t⁻¹ := by
      rw [one_le_inv₀ htpos]
      exact le_of_not_ge ht
    rcases exists_nat_pow_near ht' heps_gt with ⟨n, hnlow, hnhigh⟩
    let k : ℤ := -(n : ℤ)
    let w : F := z⁻¹ * epsilonF ^ k
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · exact mul_ne_zero (inv_ne_zero hz) (zpow_ne_zero k heps_ne)
    · exact ⟨k, Or.inr rfl⟩
    · dsimp [w, t] at hnlow hnhigh ⊢
      rw [map_mul, map_zpow₀, realEmbedding_epsilonF]
      rw [abs_mul, abs_zpow, abs_of_pos (by positivity : 0 < epsilonReal 2048)]
      rw [zpow_neg, zpow_natCast]
      rw [← div_eq_mul_inv]
      rw [one_le_div (pow_pos (by linarith) n)]
      rw [map_inv₀, abs_inv]
      exact hnlow
    · dsimp [w, t] at hnlow hnhigh ⊢
      rw [map_mul, map_zpow₀, realEmbedding_epsilonF]
      rw [abs_mul, abs_zpow, abs_of_pos (by positivity : 0 < epsilonReal 2048)]
      rw [zpow_neg, zpow_natCast]
      rw [← div_eq_mul_inv]
      rw [div_lt_iff₀ (pow_pos (by linarith) n)]
      simpa [pow_succ, mul_comm] using hnhigh

/-- The transfer matrix between two scaled generator pairs is unimodular. -/
lemma transfer_det (f g : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) (z : F) (hz : z ≠ 0)
    (m n m' n' m₂ n₂ m₃ n₃ : ℤ)
    (h1 : z * algebraMap (𝓞 F) F (aO f) =
      algebraMap (𝓞 F) F (m • aO g + n • alphaO g))
    (h2 : z * algebraMap (𝓞 F) F (alphaO f) =
      algebraMap (𝓞 F) F (m' • aO g + n' • alphaO g))
    (h3 : z⁻¹ * algebraMap (𝓞 F) F (aO g) =
      algebraMap (𝓞 F) F (m₂ • aO f + n₂ • alphaO f))
    (h4 : z⁻¹ * algebraMap (𝓞 F) F (alphaO g) =
      algebraMap (𝓞 F) F (m₃ • aO f + n₃ • alphaO f)) :
    m * n' - n * m' = 1 ∨ m * n' - n * m' = -1 := by
  have h1' : z * algebraMap (𝓞 F) F (aO f) =
      (m : F) * algebraMap (𝓞 F) F (aO g) + (n : F) * algebraMap (𝓞 F) F (alphaO g) := by
    simpa [map_add, map_zsmul] using h1
  have h2' : z * algebraMap (𝓞 F) F (alphaO f) =
      (m' : F) * algebraMap (𝓞 F) F (aO g) + (n' : F) * algebraMap (𝓞 F) F (alphaO g) := by
    simpa [map_add, map_zsmul] using h2
  have hcompa : ((m * m₂ + n * m₃ - 1 : ℤ) : F) * algebraMap (𝓞 F) F (aO f) +
      ((m * n₂ + n * n₃ : ℤ) : F) * algebraMap (𝓞 F) F (alphaO f) = 0 := by
    rw [show ((m * m₂ + n * m₃ - 1 : ℤ) : F) * algebraMap (𝓞 F) F (aO f) +
        ((m * n₂ + n * n₃ : ℤ) : F) * algebraMap (𝓞 F) F (alphaO f) =
        m * (algebraMap (𝓞 F) F (m₂ • aO f + n₂ • alphaO f)) +
        n * (algebraMap (𝓞 F) F (m₃ • aO f + n₃ • alphaO f)) -
        algebraMap (𝓞 F) F (aO f) by push_cast; simp [map_add, map_zsmul]; ring]
    rw [← h3, ← h4]
    rw [show (m : F) * (z⁻¹ * algebraMap (𝓞 F) F (aO g)) +
        (n : F) * (z⁻¹ * algebraMap (𝓞 F) F (alphaO g)) -
        algebraMap (𝓞 F) F (aO f) =
        z⁻¹ * ((m : F) * algebraMap (𝓞 F) F (aO g) +
          (n : F) * algebraMap (𝓞 F) F (alphaO g)) -
        algebraMap (𝓞 F) F (aO f) by ring]
    rw [← h1']
    field_simp [hz]
    ring
  have hlin1 := int_form_li f hf (m * m₂ + n * m₃ - 1) (m * n₂ + n * n₃) (by
    apply IsFractionRing.injective (𝓞 F) F
    simpa [map_add, map_zsmul] using hcompa)
  have hcompb : ((m' * m₂ + n' * m₃ : ℤ) : F) * algebraMap (𝓞 F) F (aO f) +
      ((m' * n₂ + n' * n₃ - 1 : ℤ) : F) * algebraMap (𝓞 F) F (alphaO f) = 0 := by
    rw [show ((m' * m₂ + n' * m₃ : ℤ) : F) * algebraMap (𝓞 F) F (aO f) +
        ((m' * n₂ + n' * n₃ - 1 : ℤ) : F) * algebraMap (𝓞 F) F (alphaO f) =
        m' * (algebraMap (𝓞 F) F (m₂ • aO f + n₂ • alphaO f)) +
        n' * (algebraMap (𝓞 F) F (m₃ • aO f + n₃ • alphaO f)) -
        algebraMap (𝓞 F) F (alphaO f) by push_cast; simp [map_add, map_zsmul]; ring]
    rw [← h3, ← h4]
    rw [show (m' : F) * (z⁻¹ * algebraMap (𝓞 F) F (aO g)) +
        (n' : F) * (z⁻¹ * algebraMap (𝓞 F) F (alphaO g)) -
        algebraMap (𝓞 F) F (alphaO f) =
        z⁻¹ * ((m' : F) * algebraMap (𝓞 F) F (aO g) +
          (n' : F) * algebraMap (𝓞 F) F (alphaO g)) -
        algebraMap (𝓞 F) F (alphaO f) by ring]
    rw [← h2']
    field_simp [hz]
    ring
  have hlin2 := int_form_li f hf (m' * m₂ + n' * m₃) (m' * n₂ + n' * n₃ - 1) (by
    apply IsFractionRing.injective (𝓞 F) F
    simpa [map_add, map_zsmul] using hcompb)
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![m, n; m', n']
  let B : Matrix (Fin 2) (Fin 2) ℤ := !![m₂, n₂; m₃, n₃]
  have hAB : A * B = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.mul_apply]
    · omega
    · omega
    · omega
    · omega
  have hdet : A.det * B.det = 1 := by
    rw [← Matrix.det_mul, hAB, Matrix.det_one]
  have hdet' : (m * n' - n * m') * (m₂ * n₃ - n₂ * m₃) = 1 := by
    simpa [A, B, Matrix.det_fin_two] using hdet
  rcases (Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet') with ⟨h, _⟩ | ⟨h, _⟩
  · exact Or.inl h
  · exact Or.inr h




/-- The integer coefficient `b/2` of a form. -/
def Bcoef (f : ℕ × ℕ × ℤ) : ℤ := ((f.2.1 / 2 : ℕ) : ℤ)

/-- The leading coefficient of `m·a(g) + n·α(g)`. -/
def Xcoef (m n : ℤ) (g : ℕ × ℕ × ℤ) : ℤ := m * (g.1 : ℤ) + n * Bcoef g

lemma coord_equations (f g : ℕ × ℕ × ℤ) (z : F) (_hf : f ∈ reducedForms) (m n m' n' : ℤ)
    (h1 : z * algebraMap (𝓞 F) F (aO f) =
      algebraMap (𝓞 F) F (m • aO g + n • alphaO g))
    (h2 : z * algebraMap (𝓞 F) F (alphaO f) =
      algebraMap (𝓞 F) F (m' • aO g + n' • alphaO g)) :
    Xcoef m n g * Bcoef f + 1047551 * n =
      (f.1 : ℤ) * (Xcoef m' n' g) ∧
    Xcoef m n g + n * (Bcoef f + 1) = (f.1 : ℤ) * n' := by
  have hcrossF :
      algebraMap (𝓞 F) F (aO f * (m' • aO g + n' • alphaO g)) =
      algebraMap (𝓞 F) F (alphaO f * (m • aO g + n • alphaO g)) := by
    rw [map_mul, map_mul, ← h1, ← h2]
    ring
  have hcrossO :
      aO f * (m' • aO g + n' • alphaO g) =
      alphaO f * (m • aO g + n • alphaO g) :=
    IsFractionRing.injective (𝓞 F) F hcrossF
  have hlin (p q : ℤ) :
      p • aO g + q • alphaO g = omegaOCoords (Xcoef p q g) q := by
    apply Subtype.ext
    change algebraMap (𝓞 F) F (p • aO g + q • alphaO g) =
      algebraMap (𝓞 F) F (omegaOCoords (Xcoef p q g) q)
    simp [aO, alphaO, Xcoef, Bcoef, map_add, map_zsmul, zsmul_eq_mul,
      coe_omegaOCoords, omegaCoords]
    ring
  rw [hlin m' n', hlin m n] at hcrossO
  change omegaOCoords (f.1 : ℤ) 0 * omegaOCoords (Xcoef m' n' g) n' =
      omegaOCoords (Bcoef f) 1 * omegaOCoords (Xcoef m n g) n at hcrossO
  rw [omegaOCoords_mul, omegaOCoords_mul] at hcrossO
  have hdiff :
      omegaOCoords
        ((f.1 : ℤ) * Xcoef m' n' g - (Xcoef m n g * Bcoef f + 1047551 * n))
        ((f.1 : ℤ) * n' - (Xcoef m n g + n * (Bcoef f + 1))) = 0 := by
    have hsum :
        omegaOCoords
          ((f.1 : ℤ) * Xcoef m' n' g - (Xcoef m n g * Bcoef f + 1047551 * n))
          ((f.1 : ℤ) * n' - (Xcoef m n g + n * (Bcoef f + 1))) +
        omegaOCoords (Bcoef f * Xcoef m n g + 1047551 * 1 * n)
          (Bcoef f * n + 1 * Xcoef m n g + 1 * n) =
        omegaOCoords (Bcoef f * Xcoef m n g + 1047551 * 1 * n)
          (Bcoef f * n + 1 * Xcoef m n g + 1 * n) := by
      rw [omegaOCoords_add]
      convert hcrossO using 2 <;> ring
    exact add_right_eq_self.mp hsum
  rcases omegaOCoords_eq_zero _ _ hdiff with ⟨h1z, h2z⟩
  exact ⟨by linarith, by linarith⟩

end

end Imscribing.Millennium.StarkClassNumberLowerBound
