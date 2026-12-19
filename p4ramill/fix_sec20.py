from pathlib import Path

p = Path("Imscribing/AbsoluteShtukaTower.lean")
s = p.read_text(encoding="utf-8")

old1 = "def zFlowStep {X : Type*}"
new1 = "noncomputable def zFlowStep {X : Type*}"
assert s.count(old1) == 1
s = s.replace(old1, new1, 1)

old2 = """theorem noether_twelve_residue (d : ℝ) :
    (12 : ℝ) * (-1 / 12 : ℝ) * (d / (d + 1)) + (d / (d + 1)) = 0 := by
  linear_combination sic_residue_cancellation d"""
new2 = """theorem noether_twelve_residue (d : ℝ) :
    (12 : ℝ) * (-1 / 12 : ℝ) * (d / (d + 1)) + (d / (d + 1)) = 0 := by
  have h := sic_residue_cancellation d
  unfold sicResidueFactor at h
  linarith"""
assert s.count(old2) == 1
s = s.replace(old2, new2, 1)

old3 = """  kappaEqOmegaSq : ∀ {A : Type} [AddCommGroup A] (λ₁ λ₂ δ ω₂ : A),
    λ₂ = (13 : ℕ) • λ₁ - δ → (12 : ℕ) • λ₁ = ω₂ + δ → λ₂ - λ₁ = ω₂"""
new3 = """  kappaEqOmegaSq : ∀ {A : Type} [AddCommGroup A] (l1 l2 dNode w2 : A),
    l2 = (13 : ℕ) • l1 - dNode → (12 : ℕ) • l1 = w2 + dNode → l2 - l1 = w2"""
assert s.count(old3) == 1
s = s.replace(old3, new3, 1)

old4 = "  kappaEqOmegaSq := fun λ₁ λ₂ δ ω₂ hm hn => mumford_noether_kappa λ₁ λ₂ δ ω₂ hm hn"
new4 = "  kappaEqOmegaSq := fun l1 l2 dNode w2 hm hn => mumford_noether_kappa l1 l2 dNode w2 hm hn"
assert s.count(old4) == 1
s = s.replace(old4, new4, 1)

p.write_text(s, encoding="utf-8")
print("Fixed all 3 Section 20 lines cleanly.")
