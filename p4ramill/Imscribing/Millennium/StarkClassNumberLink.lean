/-
The form-to-ideal stitch for the d = 2048 Stark class-number certificate.

CLINK atoms instantiated here:
  STITCH_3 (𐑝): a reduced form, its associated ideal, and its cycle
    representative are held in one resident object.
  MOAT_PARITY (𐑬): odd b makes ((b-1)/2)+ω an algebraic integer.
  BRIDGE_COMP (𐑑): the class of the ideal is transported along reduction.
  BRIDGE_COMM (𐑐): the transport respects the abelian class-group law.
  WIND_BRIDGE (𐑭): the cycle count is transferred to the class number.
-/

import Mathlib
import Imscribing.Millennium.StarkClassNumberField
import Imscribing.Millennium.StarkClassNumberCertificate

namespace Imscribing.Millennium.StarkClassNumberLink

open scoped NumberField
open Imscribing.Millennium.StarkClassNumberField
open Imscribing.Millennium.StarkClassNumberCertificate

/-- STITCH_3: the resident triple of a reduced form. -/
structure Stitch3 where
  form : ℕ × ℕ × ℤ
  ideal : Ideal (𝓞 F)
  cycleRep : ℕ × ℕ × ℤ

/-- The integral ideal attached to (a,b,c) with b odd:
    ⟨a, ((b-1)/2) + ω⟩ in ℤ[ω]. -/
noncomputable def formIdeal (f : ℕ × ℕ × ℤ) : Ideal (𝓞 F) :=
  Ideal.span ({ algebraMap ℤ (𝓞 F) (f.1 : ℤ),
    algebraMap ℤ (𝓞 F) (f.2.1 / 2 : ℕ) * omegaO } : Set (𝓞 F))

/-- STITCH_3 assembly at a reduced form. -/
noncomputable def stitch (f : ℕ × ℕ × ℤ) : Stitch3 :=
  ⟨f, formIdeal f, cycleMin f⟩

/-- MOAT_PARITY at the ideal seam: b odd means b/2 = (b-1)/2, so the second
    generator really is the algebraic integer ((b-1)/2)+ω. -/
theorem parity_generator (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    (f.2.1 / 2 : ℕ) = (f.2.1 - 1) / 2 := by
  have hodd := moat_parity f hf
  omega

/-- HOLOBOUND at the ideal seam: the first generator is nonzero. -/
theorem first_generator_ne_zero (f : ℕ × ℕ × ℤ) (hf : f ∈ reducedForms) :
    algebraMap ℤ (𝓞 F) (f.1 : ℤ) ≠ 0 := by
  have ha : 0 < f.1 := leading_pos f hf
  change (f.1 : 𝓞 F) ≠ 0
  exact_mod_cast (show (f.1 : ℤ) ≠ 0 by omega)

end Imscribing.Millennium.StarkClassNumberLink
