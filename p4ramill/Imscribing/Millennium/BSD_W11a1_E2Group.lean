import Imscribing.Millennium.BSD_W11a1_FunField
import Mathlib

/-!
# The 2-torsion group structure of `W11a1` over an arbitrary field

The curve `Y² + Y = X³ − X²` as a Mathlib `WeierstrassCurve`, with the
`(ℤ/2)²` closure laws on `E[2](K)`: every 2-torsion point is its own
inverse, the sum of two distinct 2-torsion points is again a 2-torsion
point with `x`-coordinate `1 − a − b`, and distinct 2-torsion points are
distinct as points. No cubic/Vieta analysis is used: the group instances
of Mathlib's `WeierstrassCurve.Affine.Point` carry associativity, and the
only content is the coordinate algebra `2y + 1 = 0`.
-/

namespace Imscribing.Millennium.TrilatticeBSD

open WeierstrassCurve.Affine

section W11a1Group

/-- The Weierstrass model of `Y² + Y = X³ − X²` over `K`. -/
noncomputable def w11a1K (K : Type*) [Field K] : WeierstrassCurve K := ⟨0, -1, 1, 0, 0⟩

lemma a1_w11a1 (K : Type*) [Field K] : (w11a1K K).a₁ = 0 := rfl

lemma a2_w11a1 (K : Type*) [Field K] : (w11a1K K).a₂ = -1 := rfl

lemma a3_w11a1 (K : Type*) [Field K] : (w11a1K K).a₃ = 1 := rfl

lemma a4_w11a1 (K : Type*) [Field K] : (w11a1K K).a₄ = 0 := rfl

lemma a6_w11a1 (K : Type*) [Field K] : (w11a1K K).a₆ = 0 := rfl

variable {K : Type*} [Field K]

lemma negY_w11a1 (x y : K) : (w11a1K K).toAffine.negY x y = -y - 1 := by
  simp only [w11a1K, WeierstrassCurve.Affine.negY]
  ring

/-- A point is a 2-torsion point exactly when `2y + 1 = 0`. -/
lemma torsion2_negY (x y : K) : y = (w11a1K K).toAffine.negY x y ↔ 2 * y + 1 = 0 := by
  rw [negY_w11a1]
  constructor <;> intro h <;> linear_combination h

lemma yEq_of_torsion2 (h2 : (2:K) ≠ 0) {y₁ y₂ : K} (h₁ : 2 * y₁ + 1 = 0)
    (h₂ : 2 * y₂ + 1 = 0) : y₁ = y₂ := by
  have h : 2 * (y₁ - y₂) = 0 := by linear_combination h₁ - h₂
  rcases mul_eq_zero.mp h with h0 | h0
  · exact absurd h0 h2
  · exact sub_eq_zero.mp h0

/-- A 2-torsion point of the curve is nonsingular as soon as `3x² − 2x ≠ 0`. -/
lemma nonsingular_torsion2 {x y : K} (hon : y * y + y = x ^ 3 - x ^ 2)
    (hFx : 3 * x ^ 2 - 2 * x ≠ 0) : (w11a1K K).toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨?_, Or.inl ?_⟩
  · rw [WeierstrassCurve.Affine.equation_iff, a1_w11a1, a3_w11a1, a2_w11a1, a4_w11a1, a6_w11a1]
    linear_combination hon
  · rw [a1_w11a1, a2_w11a1, a4_w11a1]
    intro h
    apply hFx
    linear_combination (norm := ring_nf) -h

variable [DecidableEq K]

/-- Doubling: a 2-torsion point is its own inverse. -/
lemma torsion2_add_self {x y : K} {h : (w11a1K K).toAffine.Nonsingular x y}
    (hc : 2 * y + 1 = 0) : Point.some h + Point.some h = 0 :=
  Point.add_self_of_Y_eq (torsion2_negY x y |>.mpr hc)

/-- The line through two distinct 2-torsion points is horizontal. -/
lemma slope_torsion2 (h2 : (2:K) ≠ 0) {a b yA yB : K} (hcA : 2 * yA + 1 = 0)
    (hcB : 2 * yB + 1 = 0) (hab : a ≠ b) : (w11a1K K).toAffine.slope a b yA yB = 0 := by
  rw [WeierstrassCurve.Affine.slope_of_X_ne hab, yEq_of_torsion2 h2 hcA hcB, sub_self, zero_div]

omit [DecidableEq K] in
lemma addX_torsion2 (a b : K) : (w11a1K K).toAffine.addX a b 0 = 1 - a - b := by
  simp only [WeierstrassCurve.Affine.addX, a1_w11a1, a2_w11a1]
  ring

omit [DecidableEq K] in
lemma addY_torsion2 (a b yA : K) (hcA : 2 * yA + 1 = 0) :
    (w11a1K K).toAffine.addY a b yA 0 = yA := by
  simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY,
    zero_mul, zero_add]
  rw [negY_w11a1]
  linear_combination -hcA

/-- The sum of two distinct 2-torsion points is again a 2-torsion point, with
`x`-coordinate `1 − a − b` and the common `y`-coordinate. -/
lemma nonsingular_torsion2_add (h2 : (2:K) ≠ 0) {a b yA yB : K}
    {hA : (w11a1K K).toAffine.Nonsingular a yA} {hB : (w11a1K K).toAffine.Nonsingular b yB}
    (hcA : 2 * yA + 1 = 0) (hcB : 2 * yB + 1 = 0) (hab : a ≠ b) :
    (w11a1K K).toAffine.Nonsingular (1 - a - b) yA := by
  have hxy : ¬(a = b ∧ yA = (w11a1K K).toAffine.negY b yB) := fun hh => hab hh.1
  have hsl := slope_torsion2 h2 hcA hcB hab
  have h1 := WeierstrassCurve.Affine.nonsingular_add hA hB hxy
  rw [hsl] at h1
  rw [addX_torsion2 a b] at h1
  rw [addY_torsion2 a b yA hcA] at h1
  exact h1

lemma torsion2_add_eq (h2 : (2:K) ≠ 0) {a b yA yB : K}
    {hA : (w11a1K K).toAffine.Nonsingular a yA} {hB : (w11a1K K).toAffine.Nonsingular b yB}
    (hcA : 2 * yA + 1 = 0) (hcB : 2 * yB + 1 = 0) (hab : a ≠ b)
    (hS : (w11a1K K).toAffine.Nonsingular (1 - a - b) yA) :
    Point.some hA + Point.some hB = Point.some hS := by
  have hxy : ¬(a = b ∧ yA = (w11a1K K).toAffine.negY b yB) := fun hh => hab hh.1
  have hsl := slope_torsion2 h2 hcA hcB hab
  have hx : (w11a1K K).toAffine.addX a b ((w11a1K K).toAffine.slope a b yA yB) = 1 - a - b := by
    rw [hsl]
    exact addX_torsion2 a b
  have hy : (w11a1K K).toAffine.addY a b yA ((w11a1K K).toAffine.slope a b yA yB) = yA := by
    rw [hsl]
    exact addY_torsion2 a b yA hcA
  rw [Point.add_some hxy, Point.some.injEq]
  exact ⟨hx, hy⟩

lemma torsion2_add (h2 : (2:K) ≠ 0) {a b yA yB : K}
    {hA : (w11a1K K).toAffine.Nonsingular a yA} {hB : (w11a1K K).toAffine.Nonsingular b yB}
    (hcA : 2 * yA + 1 = 0) (hcB : 2 * yB + 1 = 0) (hab : a ≠ b) :
    ∃ hS : (w11a1K K).toAffine.Nonsingular (1 - a - b) yA,
      Point.some hA + Point.some hB = Point.some hS := by
  have hS := nonsingular_torsion2_add (hA := hA) (hB := hB) h2 hcA hcB hab
  exact ⟨hS, torsion2_add_eq h2 hcA hcB hab hS⟩

/-- Translation by a 2-torsion point is an involution. -/
lemma torsion2_add_add (h2 : (2:K) ≠ 0) {a b yA yB : K}
    {hA : (w11a1K K).toAffine.Nonsingular a yA} {hB : (w11a1K K).toAffine.Nonsingular b yB}
    (hcB : 2 * yB + 1 = 0) :
    Point.some hA + Point.some hB + Point.some hB = Point.some hA := by
  rw [add_assoc, torsion2_add_self hcB, add_zero]

/-- Distinct 2-torsion points are distinct as points. -/
lemma torsion2_some_ne_of_ne (h2 : (2:K) ≠ 0) {a b yA yB : K}
    {hA : (w11a1K K).toAffine.Nonsingular a yA} {hB : (w11a1K K).toAffine.Nonsingular b yB}
    (hcA : 2 * yA + 1 = 0) (hcB : 2 * yB + 1 = 0) (hab : a ≠ b) :
    Point.some hA ≠ Point.some hB := by
  intro he
  have h1 : Point.some hA + Point.some hB = 0 := by rw [← he, torsion2_add_self hcA]
  obtain ⟨hS, h2'⟩ := torsion2_add (hA := hA) (hB := hB) h2 hcA hcB hab
  rw [h2'] at h1
  exact Point.some_ne_zero hS h1

end W11a1Group

end Imscribing.Millennium.TrilatticeBSD
