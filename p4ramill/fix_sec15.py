from pathlib import Path

p = Path("Imscribing/AbsoluteShtukaTower.lean")
s = p.read_text(encoding="utf-8")

old1 = """  have harg : Real.pi * ((D - j : ℕ) : ℝ) / D = Real.pi - Real.pi * (j : ℝ) / D := by
    rw [hsub]
    field_simp
    ring"""
new1 = """  have harg : Real.pi * ((D - j : ℕ) : ℝ) / D = Real.pi - Real.pi * (j : ℝ) / D := by
    rw [hsub]
    field_simp"""

old2 = """private theorem sum_range_drop_zero (n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (n + 1), if j = 0 then 0 else f j) =
      ∑ i ∈ Finset.range n, f (i + 1) := by
  rw [Finset.sum_range_succ']"""
new2 = """private theorem sum_range_drop_zero (n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (n + 1), if j = 0 then (0 : ℝ) else f j) =
      ∑ i ∈ Finset.range n, f (i + 1) := by
  rw [Finset.sum_range_succ' (fun j : ℕ => if j = 0 then (0 : ℝ) else f j) n]"""

old3 = """  have h_split :
      (∑ i ∈ Finset.range (2 * m), kroneckerTerm (2 * m + 1) chi (i + 1)) =
      (∑ i ∈ Finset.range m, kroneckerTerm (2 * m + 1) chi (i + 1)) +
      (∑ x ∈ Finset.range m, kroneckerTerm (2 * m + 1) chi (m + x + 1)) := by
    have h2m : 2 * m = m + m := by omega
    conv_lhs => rw [h2m, Finset.sum_range_add]"""
new3 = """  have h_split :
      (∑ i ∈ Finset.range (2 * m), kroneckerTerm (2 * m + 1) chi (i + 1)) =
      (∑ i ∈ Finset.range m, kroneckerTerm (2 * m + 1) chi (i + 1)) +
      (∑ x ∈ Finset.range m, kroneckerTerm (2 * m + 1) chi (m + x + 1)) := by
    have hr : Finset.range (2 * m) = Finset.range (m + m) := congrArg Finset.range (by omega)
    rw [hr, Finset.sum_range_add]"""

for idx, (o, n) in enumerate([(old1, new1), (old2, new2), (old3, new3)], 1):
    assert s.count(o) == 1, f"Pattern {idx} count={s.count(o)}"
    s = s.replace(o, n, 1)

p.write_text(s, encoding="utf-8")
print("Fixed all 3 Section 15 lines cleanly.")
