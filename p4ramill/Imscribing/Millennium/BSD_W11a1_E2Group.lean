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

section Weil2

variable {K : Type*} [Field K] [DecidableEq K]

omit [DecidableEq K] in
/-- Four is nonzero in any field of characteristic not `2`. -/
lemma four_ne_zero' (h2 : (2:K) ≠ 0) : (4:K) ≠ 0 := by
  rw [show (4:K) = 2 * 2 from by norm_num]
  exact mul_ne_zero h2 h2

omit [DecidableEq K] in
/-- Two distinct roots of the 2-torsion cubic satisfy the Vieta sum identity. -/
lemma vieta_sum2 (h2 : (2:K) ≠ 0) {x₁ x₂ : K}
    (h₁ : 4 * x₁ ^ 3 - 4 * x₁ ^ 2 + 1 = 0) (h₂ : 4 * x₂ ^ 3 - 4 * x₂ ^ 2 + 1 = 0)
    (hd₁₂ : x₁ ≠ x₂) : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 = x₁ + x₂ := by
  have h4 := four_ne_zero' h2
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero_of_ne hd₁₂
  have hsum4 : 4 * ((x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - (x₁ + x₂))) = 0 := by
    linear_combination (norm := ring_nf) h₁ - h₂
  have hsum : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - (x₁ + x₂)) = 0 :=
    (mul_eq_zero.mp hsum4).resolve_left h4
  have hD : x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 - (x₁ + x₂) = 0 :=
    (mul_eq_zero.mp hsum).resolve_left hd
  linear_combination hD

omit [DecidableEq K] in
/-- The third 2-torsion x-value satisfies the cubic relation. -/
lemma third_root_eq (h2 : (2:K) ≠ 0) {x₁ x₂ : K}
    (h₁ : 4 * x₁ ^ 3 - 4 * x₁ ^ 2 + 1 = 0) (h₂ : 4 * x₂ ^ 3 - 4 * x₂ ^ 2 + 1 = 0)
    (hd₁₂ : x₁ ≠ x₂) : 4 * (1 - x₁ - x₂) ^ 3 - 4 * (1 - x₁ - x₂) ^ 2 + 1 = 0 := by
  have hsq12 := vieta_sum2 h2 h₁ h₂ hd₁₂
  have hthird : x₁ ^ 3 - x₁ ^ 2 + (x₁ + x₂) * (1 - x₁ - x₂) ^ 2 = 0 := by
    linear_combination (norm := ring_nf) (2 * x₁ + x₂ - 1) * hsq12
  linear_combination (norm := ring_nf) h₁ - 4 * hthird

omit [DecidableEq K] in
/-- Evaluation of the split 2-torsion cubic (4-normalized form). -/
lemma eval_prod4 (h2 : (2:K) ≠ 0) (x₁ x₂ u : K)
    (h₁ : 4 * x₁ ^ 3 - 4 * x₁ ^ 2 + 1 = 0) (h₂ : 4 * x₂ ^ 3 - 4 * x₂ ^ 2 + 1 = 0)
    (hd₁₂ : x₁ ≠ x₂) :
    4 * ((u - x₁) * ((u - x₂) * (u - (1 - x₁ - x₂)))) = 4 * u ^ 3 - 4 * u ^ 2 + 1 := by
  have hsq12 := vieta_sum2 h2 h₁ h₂ hd₁₂
  have hq0 : (x₁ + x₂) ^ 2 - x₁ * x₂ - (x₁ + x₂) = 0 := by
    linear_combination hsq12
  have hthird : x₁ ^ 3 - x₁ ^ 2 + (x₁ + x₂) * (1 - x₁ - x₂) ^ 2 = 0 := by
    linear_combination (norm := ring_nf) (2 * x₁ + x₂ - 1) * hsq12
  have h4s : 4 * ((x₁ + x₂) * (1 - x₁ - x₂) ^ 2) = 1 := by
    linear_combination (norm := ring_nf) 4 * hthird - h₁
  have hexp : (u - x₁) * ((u - x₂) * (u - (1 - x₁ - x₂)))
      = u ^ 3 - u ^ 2 + (x₁ * x₂ - (x₁ + x₂) ^ 2 + (x₁ + x₂)) * u
        + x₁ * x₂ * (x₁ + x₂ - 1) := by
    ring
  rw [hexp]
  have hX : 4 * x₁ * x₂ * (x₁ + x₂ - 1) - 1 = 0 := by
    linear_combination (norm := ring_nf) h4s - (4 * ((x₁ + x₂) - 1)) * hq0
  linear_combination (norm := ring_nf) hX - (4 * u) * hq0

/-- **Core algebra of the Weil `2`-pairing.**  The Silverman symmetric ratio
at a point `T = (u, v)` in generic position equals `-1`.  Here `x₃ = 1 − x₁ − x₂`
is the third 2-torsion x-value; `hB` excludes `T + P = Q` (i.e. `T = P + Q`),
which is the only point where the second Miller ratio vanishes. -/
lemma weil2_ratio (h2 : (2:K) ≠ 0) (x₁ x₂ u v yh : K)
    (h₁ : 4 * x₁ ^ 3 - 4 * x₁ ^ 2 + 1 = 0) (h₂ : 4 * x₂ ^ 3 - 4 * x₂ ^ 2 + 1 = 0)
    (hd₁₂ : x₁ ≠ x₂) (hyh : 2 * yh + 1 = 0) (honT : v * v + v = u ^ 3 - u ^ 2)
    (hu1 : u ≠ x₁) (hu2 : u ≠ x₂)
    (hB : ((v - yh) / (u - x₁)) ^ 2 + 1 - u - x₁ - x₂ ≠ 0) :
    (((v - yh) / (u - x₂)) ^ 2 + 1 - u - x₂ - x₁) / (u - x₁)
      / ((((v - yh) / (u - x₁)) ^ 2 + 1 - u - x₁ - x₂) / (u - x₂)) = -1 := by
  have h4 := four_ne_zero' h2
  have hsq : (2 * yh + 1) ^ 2 = 0 := by rw [hyh]; ring
  have hw4 : 4 * (v - yh) ^ 2 = 4 * v ^ 2 + 4 * v + 1 := by
    linear_combination (norm := ring_nf) (-2 * (2 * v + 1)) * hyh + hsq
  have honT4 : 4 * v ^ 2 + 4 * v + 1 = 4 * u ^ 3 - 4 * u ^ 2 + 1 := by
    linear_combination (norm := ring_nf) 4 * honT
  have key4 : 4 * ((u - x₁) * ((u - x₂) * (u - (1 - x₁ - x₂)))) = 4 * (v - yh) ^ 2 := by
    rw [hw4, honT4]
    exact eval_prod4 h2 x₁ x₂ u h₁ h₂ hd₁₂
  have key4d : 4 * (v - yh) ^ 2
      - 4 * ((u - x₁) * ((u - x₂) * (u - (1 - x₁ - x₂)))) = 0 := by
    rw [key4]; ring
  have hA₀ : 1 - u - x₁ - x₂ = -(u - (1 - x₁ - x₂)) := by ring
  have hBu : (u - x₁) * (u - x₂) ≠ 0 :=
    mul_ne_zero (sub_ne_zero_of_ne hu1) (sub_ne_zero_of_ne hu2)
  -- the cleared sum identity, in 4-normalized form
  have c1 : ((v - yh) ^ 2 + (1 - u - x₁ - x₂) * (u - x₂) ^ 2) * (u - x₁)
      + ((v - yh) ^ 2 + (1 - u - x₁ - x₂) * (u - x₁) ^ 2) * (u - x₂) = 0 := by
    have h4c : 4 * (((v - yh) ^ 2 + (1 - u - x₁ - x₂) * (u - x₂) ^ 2) * (u - x₁)
        + ((v - yh) ^ 2 + (1 - u - x₁ - x₂) * (u - x₁) ^ 2) * (u - x₂)) = 0 := by
      rw [hA₀]
      linear_combination (norm := ring_nf) (2 * u - x₁ - x₂) * key4d
    exact (mul_eq_zero.mp h4c).resolve_left h4
  -- bridges from the divided to the cleared forms
  have e1 : ((v - yh) / (u - x₂)) ^ 2 * (u - x₂) ^ 2 = (v - yh) ^ 2 := by
    field_simp
    rw [mul_comm]
    exact mul_div_cancel_left₀ ((v - yh) ^ 2) (sub_ne_zero_of_ne hu2)
  have e2 : ((v - yh) / (u - x₁)) ^ 2 * (u - x₁) ^ 2 = (v - yh) ^ 2 := by
    field_simp
    rw [mul_comm]
    exact mul_div_cancel_left₀ ((v - yh) ^ 2) (sub_ne_zero_of_ne hu1)
  have d1 : (((v - yh) / (u - x₂)) ^ 2 + 1 - u - x₂ - x₁) * (u - x₂) ^ 2
      = (v - yh) ^ 2 + (1 - u - x₁ - x₂) * (u - x₂) ^ 2 := by
    linear_combination (norm := ring_nf) e1
  have d2 : (((v - yh) / (u - x₁)) ^ 2 + 1 - u - x₁ - x₂) * (u - x₁) ^ 2
      = (v - yh) ^ 2 + (1 - u - x₁ - x₂) * (u - x₁) ^ 2 := by
    linear_combination (norm := ring_nf) e2
  -- the vanishing of the numerator-plus-denominator combination
  have core : (((v - yh) / (u - x₂)) ^ 2 + 1 - u - x₂ - x₁) * (u - x₂)
      + (((v - yh) / (u - x₁)) ^ 2 + 1 - u - x₁ - x₂) * (u - x₁) = 0 := by
    refine mul_right_cancel₀ hBu ?_
    rw [zero_mul]
    linear_combination (norm := ring_nf) d1 * (u - x₁) + d2 * (u - x₂) + c1
  have hAB : (((v - yh) / (u - x₂)) ^ 2 + 1 - u - x₂ - x₁) * (u - x₂)
      = -(((v - yh) / (u - x₁)) ^ 2 + 1 - u - x₁ - x₂) * (u - x₁) := by
    linear_combination core
  have hz1 : u - x₁ ≠ 0 := sub_ne_zero_of_ne hu1
  have key : (((v - yh) / (u - x₂)) ^ 2 + 1 - u - x₂ - x₁) / (u - x₁)
      / ((((v - yh) / (u - x₁)) ^ 2 + 1 - u - x₁ - x₂) / (u - x₂))
      = (((v - yh) / (u - x₂)) ^ 2 + 1 - u - x₂ - x₁) * (u - x₂)
        / ((u - x₁) * (((v - yh) / (u - x₁)) ^ 2 + 1 - u - x₁ - x₂)) := by
    field_simp
  rw [key, hAB]
  have hprod : ((v - yh) / (u - x₁)) ^ 2 + 1 - u - x₁ - x₂ ≠ 0 := hB
  rw [neg_mul, neg_div,
    mul_comm (u - x₁) (((v - yh) / (u - x₁)) ^ 2 + 1 - u - x₁ - x₂),
    div_self (mul_ne_zero hprod hz1)]

/-- The group-law x-coordinate of `T + Q` is the Miller-ratio abscissa. -/
lemma xcoord_add {u v x₂ yh : K} (hT : (w11a1K K).toAffine.Nonsingular u v)
    (hQ : (w11a1K K).toAffine.Nonsingular x₂ yh) (hu2 : u ≠ x₂) :
    ∃ hS : (w11a1K K).toAffine.Nonsingular
        ((w11a1K K).toAffine.addX u x₂ ((v - yh) / (u - x₂)))
        ((w11a1K K).toAffine.addY u x₂ v ((v - yh) / (u - x₂))),
      Point.some hT + Point.some hQ = Point.some hS := by
  have hxy : ¬(u = x₂ ∧ v = (w11a1K K).toAffine.negY x₂ yh) := fun hh => hu2 hh.1
  have h := Point.add_some hxy (h₁ := hT) (h₂ := hQ)
  simp only [WeierstrassCurve.Affine.slope_of_X_ne hu2] at h
  exact ⟨_, h⟩

/-- **The Weil `2`-pairing ratio through the group law.**  With `P`, `Q` the
2-torsion points `(x₁, yh)`, `(x₂, yh)` and `T = (u, v)` a point in generic
position, the Silverman symmetric ratio

  [f_P(T + Q) / f_P(T)] / [f_Q(T + P) / f_Q(T)],  f_P = x − x₁, f_Q = x − x₂,

evaluated through the group-law coordinates, equals `-1`. -/
lemma weil2_silverman (h2 : (2:K) ≠ 0) (x₁ x₂ u v yh : K)
    (hon₁ : yh * yh + yh = x₁ ^ 3 - x₁ ^ 2) (hon₂ : yh * yh + yh = x₂ ^ 3 - x₂ ^ 2)
    (hyh : 2 * yh + 1 = 0) (hx₁₂ : x₁ ≠ x₂) (hu1 : u ≠ x₁) (hu2 : u ≠ x₂)
    (honT : v * v + v = u ^ 3 - u ^ 2)
    (hS2 : (w11a1K K).toAffine.addX u x₁ ((v - yh) / (u - x₁)) - x₂ ≠ 0) :
    ((w11a1K K).toAffine.addX u x₂ ((v - yh) / (u - x₂)) - x₁) / (u - x₁)
      / (((w11a1K K).toAffine.addX u x₁ ((v - yh) / (u - x₁)) - x₂) / (u - x₂)) = -1 := by
  have hr₁ := curveKey K x₁ yh hon₁ hyh
  have hr₂ := curveKey K x₂ yh hon₂ hyh
  have hxr : (w11a1K K).toAffine.addX u x₂ ((v - yh) / (u - x₂))
      = ((v - yh) / (u - x₂)) ^ 2 + 1 - u - x₂ := by
    simp only [WeierstrassCurve.Affine.addX, a1_w11a1, a2_w11a1]
    ring
  have hxp : (w11a1K K).toAffine.addX u x₁ ((v - yh) / (u - x₁))
      = ((v - yh) / (u - x₁)) ^ 2 + 1 - u - x₁ := by
    simp only [WeierstrassCurve.Affine.addX, a1_w11a1, a2_w11a1]
    ring
  rw [hxp] at hS2
  rw [hxr, hxp]
  exact weil2_ratio h2 x₁ x₂ u v yh hr₁ hr₂ hx₁₂ hyh honT hu1 hu2 hS2

end Weil2

end Imscribing.Millennium.TrilatticeBSD
