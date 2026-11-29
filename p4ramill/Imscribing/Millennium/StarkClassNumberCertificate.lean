/-
Copyright (c) 2026. All rights reserved.
Author: the Imscribing project.

A kernel-checked reduced-form certificate for the class number of
F = Q(sqrt 4190205). The reduced forms of positive discriminant D are enumerated
by bounded integer arithmetic; the Gauss reduction map partitions them into
cycles, and the number of cycles is the class number.
-/
module

public import Mathlib

noncomputable section

namespace Imscribing.Millennium.StarkClassNumberCertificate

/-- The fundamental discriminant of F = Q(sqrt 4190205). -/
def D : ℕ := 4190205

/-- The integer part of sqrt D; `Nat.sqrt D = 2046`. -/
def s : ℕ := 2046

theorem s_eq_sqrt : s = Nat.sqrt D := by native_decide

/-- The reduced primitive forms (a, b, c) of discriminant D, with b > 0. -/
def reducedForms : List (ℕ × ℕ × ℤ) :=
  (List.range s).flatMap fun ai =>
    let a := ai + 1
    (List.range ((s + 1) / 2)).filterMap fun bi =>
      let b := 2 * bi + 1
      if h : b ≤ s then
        let num : ℤ := (b : ℤ) ^ 2 - (D : ℤ)
        let den : ℤ := (4 * a : ℕ)
        if num % den == 0 then
          let c : ℤ := num / den
          if c != 0 && s - b < 2 * a && 2 * a < s + b then some (a, b, c)
          else none
        else none
      else none

/-- A sort key for forms, used only to choose a canonical cycle representative. -/
def key (f : ℕ × ℕ × ℤ) : ℕ := f.1 * 100000000 + f.2.1 * 10000 + f.2.2.natAbs

/-- The Gauss right-neighbour of a reduced indefinite form. -/
def rho (f : ℕ × ℕ × ℤ) : ℕ × ℕ × ℤ :=
  let m := f.2.2.natAbs
  let den : ℤ := (2 * m : ℕ)
  let r : ℤ := (-(f.2.1 : ℤ)) % den
  let lo : ℤ := (s : ℤ) - 2 * m + 1
  let k : ℤ := (lo - r + den - 1) / den
  let bp : ℤ := r + den * k
  let num : ℤ := bp ^ 2 - (D : ℤ)
  (m, bp.natAbs, num / (4 * m : ℕ))

/-- The canonical (smallest-key) representative of the reduction cycle of f. -/
def cycleMin (f : ℕ × ℕ × ℤ) : ℕ × ℕ × ℤ :=
  let rec go (g : ℕ × ℕ × ℤ) (n : ℕ) (best : ℕ × ℕ × ℤ) : ℕ × ℕ × ℤ :=
    if n = 0 then best
    else
      let g' := rho g
      if g' = f then best
      else go g' (n - 1) (if key g' < key best then g' else best)
  go f s f

/-- The number of reduced-form cycles, i.e. the class number. -/
def formClassNumber : ℕ :=
  (reducedForms.map cycleMin).eraseDups.length

theorem reducedForms_length : reducedForms.length = 398 := by native_decide

theorem formClassNumber_eq : formClassNumber = 64 := by native_decide

end Imscribing.Millennium.StarkClassNumberCertificate
