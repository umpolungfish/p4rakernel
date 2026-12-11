from pathlib import Path

p = Path("Imscribing/AbsoluteShtukaTower.lean")
s = p.read_text(encoding="utf-8")

old = """private theorem sum_range_drop_zero (n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (n + 1), if j = 0 then (0 : ℝ) else f j) =
      ∑ i ∈ Finset.range n, f (i + 1) := by
  rw [Finset.sum_range_succ' (fun j : ℕ => if j = 0 then (0 : ℝ) else f j) n]
  simp only [if_pos rfl, add_zero]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact if_neg (Nat.succ_ne_zero i)"""

new = """private theorem sum_range_drop_zero (n : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range (n + 1), if j = 0 then (0 : ℝ) else f j) =
      ∑ i ∈ Finset.range n, f (i + 1) := by
  have h1 : (∑ j ∈ Finset.range (n + 1), if j = 0 then (0 : ℝ) else f j) =
      (∑ i ∈ Finset.range n, if i + 1 = 0 then (0 : ℝ) else f (i + 1)) +
      (if (0 : ℕ) = 0 then (0 : ℝ) else f 0) :=
    Finset.sum_range_succ' (fun j => if j = 0 then (0 : ℝ) else f j) n
  rw [h1, if_pos rfl, add_zero]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact if_neg (Nat.succ_ne_zero i)"""

assert s.count(old) == 1, f"Pattern count={s.count(old)}"
p.write_text(s.replace(old, new, 1), encoding="utf-8")
print("Updated sum_range_drop_zero.")
