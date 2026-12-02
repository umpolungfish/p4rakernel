import Mathlib
import Imscribing.Millennium.StarkClassNumberField
import Imscribing.Millennium.StarkClassNumberCertificate
import Imscribing.Millennium.StarkClassNumberLink

set_option maxHeartbeats 1600000
set_option maxRecDepth 100000

open Algebra

/-!
# The class-number lower bound at d = 2048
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

def hasBoundedGenerator (f g : ℕ × ℕ × ℤ) : Bool :=
  let af : ℤ := (f.1 : ℤ)
  let ag : ℤ := (g.1 : ℤ)
  let Bf : ℤ := ((f.2.1 / 2 : ℕ) : ℤ)
  let Bg : ℤ := ((g.2.1 / 2 : ℕ) : ℤ)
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

theorem no_bounded_generator_between_distinct_cycles :
    ∀ f ∈ cycleReps, ∀ g ∈ cycleReps,
      cycleMin f ≠ cycleMin g → hasBoundedGenerator f g = false := by
  native_decide

def Bcoef (f : ℕ × ℕ × ℤ) : ℤ := ((f.2.1 / 2 : ℕ) : ℤ)

def Xcoef (m n : ℤ) (g : ℕ × ℕ × ℤ) : ℤ := m * (g.1 : ℤ) + n * Bcoef g

lemma algebraMap_smul (m : ℤ) (x : 𝓞 F) :
    algebraMap (𝓞 F) F (m • x) = (m : F) * algebraMap (𝓞 F) F x := by
  calc
    algebraMap (𝓞 F) F (m • x)
      = algebraMap (𝓞 F) F ((algebraMap ℤ (𝓞 F) m : 𝓞 F) * x) := by
        have h : m • x = (algebraMap ℤ (𝓞 F) m : 𝓞 F) * x := by
          calc
            m • x = (m : 𝓞 F) * x := by rw [zsmul_eq_mul]
            _ = (algebraMap ℤ (𝓞 F) m : 𝓞 F) * x := by norm_cast
        rw [h]
      _ = algebraMap (𝓞 F) F (algebraMap ℤ (𝓞 F) m) * algebraMap (𝓞 F) F x := by
        rw [RingHom.map_mul]
      _ = (m : F) * algebraMap (𝓞 F) F x := by
        have h : algebraMap (𝓞 F) F (algebraMap ℤ (𝓞 F) m) = (m : F) := by
          norm_cast
        rw [h]
        <;> ring_nf

lemma h_omega0 : ∀ (a : ℤ), algebraMap (𝓞 F) F (omegaOCoords a 0) = (a : F) := by
  intro a
  rw [coe_omegaOCoords]
  simp [omegaCoords]
  <;> norm_cast
  <;> simp [Complex.ext_iff]
  <;> norm_num

lemma h_omega1 : ∀ (a : ℤ), algebraMap (𝓞 F) F (omegaOCoords a 1) = ((a : ℤ) : F) + omegaF := by
  intro a
  rw [coe_omegaOCoords]
  simp [omegaCoords]
  <;> norm_cast
  <;> simp [Complex.ext_iff]
  <;> norm_num

lemma hw : omegaF * omegaF = omegaF + (1047551 : F) := by
  have h₁ : omegaF ^ 2 - omegaF = (1047551 : F) := by
    have h₂ : omegaF ^ 2 - omegaF = algebraMap ℚ F (1047551 : ℚ) := by
      simp [omegaF_sq_sub_omegaF]
    have h₃ : algebraMap ℚ F (1047551 : ℚ) = (1047551 : F) := by
      norm_cast
    calc
      omegaF ^ 2 - omegaF = algebraMap ℚ F (1047551 : ℚ) := h₂
      _ = (1047551 : F) := by rw [h₃]
  calc
    omegaF * omegaF = omegaF ^ 2 := by ring
    _ = omegaF + (omegaF ^ 2 - omegaF) := by ring
    _ = omegaF + (1047551 : F) := by rw [h₁]

/-- Coefficient extraction: {1, omegaF} is a ℚ-basis of F, so equality in F of
    elements written with integer 1- and omega-coefficients forces the
    coefficients to agree. -/
lemma coef_eq_of_eq {a b c d : ℤ}
    (h : (a : F) + (b : F) * omegaF = (c : F) + (d : F) * omegaF) :
    a = c ∧ b = d := by
  have hb0 : basisOmega 0 = (1 : F) := by
    rw [basisOmega_apply]
    simp [basisOmegaVec]
  have hb1 : basisOmega 1 = omegaF := by
    rw [basisOmega_apply]
    simp [basisOmegaVec]
  have hw1 : omegaF = basisOmega 1 := hb1.symm
  have sm : ∀ (k : ℤ) (x : F), (k : ℚ) • x = ((k : ℤ) : F) * x := by
    intro k x
    simp [Algebra.smul_def]
  have eL : (a : F) + (b : F) * omegaF
      = (a : ℚ) • (basisOmega 0 : F) + (b : ℚ) • omegaF := by
    rw [hb0, sm a (1 : F), sm b omegaF, mul_one]
  have eR : (c : F) + (d : F) * omegaF
      = (c : ℚ) • (basisOmega 0 : F) + (d : ℚ) • omegaF := by
    rw [hb0, sm c (1 : F), sm d omegaF, mul_one]
  rw [eL, eR] at h
  have hrepr : basisOmega.repr ((a : ℚ) • (basisOmega 0 : F) + (b : ℚ) • omegaF)
      = basisOmega.repr ((c : ℚ) • (basisOmega 0 : F) + (d : ℚ) • omegaF) := by
    rw [h]
  simp only [map_add, map_smul, hw1, basisOmega.repr_self] at hrepr
  have h0 : a = c := by
    have h0c := congrArg (fun v => v 0) hrepr
    simp at h0c
    exact h0c
  have h1 : b = d := by
    have h1c := congrArg (fun v => v 1) hrepr
    simp at h1c
    exact h1c
  exact ⟨h0, h1⟩

lemma coord_equations (f g : ℕ × ℕ × ℤ) (z : F) (_hf : f ∈ reducedForms) (m n m' n' : ℤ)
    (h1 : z * algebraMap (𝓞 F) F (omegaOCoords (f.1 : ℤ) 0) =
      algebraMap (𝓞 F) F (m • omegaOCoords (g.1 : ℤ) 0 + n • omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1))
    (h2 : z * algebraMap (𝓞 F) F (omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1) =
      algebraMap (𝓞 F) F (m' • omegaOCoords (g.1 : ℤ) 0 + n' • omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1)) :
    Xcoef m n g * Bcoef f + 1047551 * n =
      (f.1 : ℤ) * (Xcoef m' n' g) ∧
    Xcoef m n g + n * (Bcoef f + 1) = (f.1 : ℤ) * n' := by
  have hcomb : ∀ (a b : ℤ) (x y : 𝓞 F),
      algebraMap (𝓞 F) F (a • x + b • y) =
        (a : F) * algebraMap (𝓞 F) F x + (b : F) * algebraMap (𝓞 F) F y := by
    intro a b x y
    rw [RingHom.map_add, algebraMap_smul, algebraMap_smul]
  -- h1 in basis coordinates: z * f₁ = X + n·ω with X = Xcoef m n g
  have h1x : z * ((f.1 : ℤ) : F) =
      ((Xcoef m n g : ℤ) : F) + (n : F) * omegaF := by
    calc z * ((f.1 : ℤ) : F)
        = z * algebraMap (𝓞 F) F (omegaOCoords (f.1 : ℤ) 0) := by rw [h_omega0]
      _ = algebraMap (𝓞 F) F (m • omegaOCoords (g.1 : ℤ) 0 + n • omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1) := by
            rw [h1]
      _ = ((Xcoef m n g : ℤ) : F) + (n : F) * omegaF := by
            rw [hcomb, h_omega0, h_omega1]
            simp only [Xcoef, Bcoef]
            push_cast
            ring
  -- h2 in basis coordinates: z * (B_f + ω) = X' + n'·ω with X' = Xcoef m' n' g
  have h2x : z * (((Bcoef f : ℤ) : F) + omegaF) =
      ((Xcoef m' n' g : ℤ) : F) + (n' : F) * omegaF := by
    calc z * (((Bcoef f : ℤ) : F) + omegaF)
        = z * algebraMap (𝓞 F) F (omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1) := by
            rw [Bcoef, h_omega1]
      _ = algebraMap (𝓞 F) F (m' • omegaOCoords (g.1 : ℤ) 0 + n' • omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1) := by
            rw [h2]
      _ = ((Xcoef m' n' g : ℤ) : F) + (n' : F) * omegaF := by
            rw [hcomb, h_omega0, h_omega1]
            simp only [Xcoef, Bcoef]
            push_cast
            ring
  -- cross-multiplication: (z·f₁)(B_f + ω) = f₁·(z·(B_f + ω))
  have hkey : (((Xcoef m n g : ℤ) : F) + (n : F) * omegaF) *
      (((Bcoef f : ℤ) : F) + omegaF) =
      ((f.1 : ℤ) : F) * (((Xcoef m' n' g : ℤ) : F) + (n' : F) * omegaF) := by
    calc (((Xcoef m n g : ℤ) : F) + (n : F) * omegaF) * (((Bcoef f : ℤ) : F) + omegaF)
        = (z * ((f.1 : ℤ) : F)) * (((Bcoef f : ℤ) : F) + omegaF) := by rw [h1x]
      _ = ((f.1 : ℤ) : F) * (z * (((Bcoef f : ℤ) : F) + omegaF)) := by ring
      _ = ((f.1 : ℤ) : F) * (((Xcoef m' n' g : ℤ) : F) + (n' : F) * omegaF) := by rw [h2x]
  -- expand the left side using ω² = ω + 1047551
  have hexp : (((Xcoef m n g : ℤ) : F) + (n : F) * omegaF) *
      (((Bcoef f : ℤ) : F) + omegaF) =
      ((Xcoef m n g * Bcoef f + 1047551 * n : ℤ) : F) +
        ((Xcoef m n g + n * (Bcoef f + 1) : ℤ) : F) * omegaF := by
    push_cast
    linear_combination (n : F) * hw
  have hrhs : ((f.1 : ℤ) : F) * (((Xcoef m' n' g : ℤ) : F) + (n' : F) * omegaF) =
      (((f.1 : ℤ) * Xcoef m' n' g : ℤ) : F) + (((f.1 : ℤ) * n' : ℤ) : F) * omegaF := by
    push_cast
    ring
  have hcoef : ((Xcoef m n g * Bcoef f + 1047551 * n : ℤ) : F) +
      ((Xcoef m n g + n * (Bcoef f + 1) : ℤ) : F) * omegaF =
      (((f.1 : ℤ) * Xcoef m' n' g : ℤ) : F) + (((f.1 : ℤ) * n' : ℤ) : F) * omegaF := by
    rw [← hexp, ← hrhs]
    exact hkey
  exact coef_eq_of_eq hcoef
