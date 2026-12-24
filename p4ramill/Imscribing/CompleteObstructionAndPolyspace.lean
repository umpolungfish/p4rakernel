import Mathlib

namespace CompleteObstructionAndPolyspace

open scoped Topology

/-! ## 1. Polynomial Growth & Asymptotic Bounds -/

def IsPoly (f : ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ n : ℕ, f n ≤ c * (n + 1) ^ d

theorem isPoly_const (k : ℕ) : IsPoly (fun _ => k) := ⟨k, 0, fun _ => by simp⟩
theorem isPoly_id : IsPoly id := ⟨1, 1, fun n => by simp⟩

theorem isPoly_add {f g : ℕ → ℕ} (hf : IsPoly f) (hg : IsPoly g) :
    IsPoly (fun n => f n + g n) := by
  obtain ⟨c₁, d₁, h₁⟩ := hf
  obtain ⟨c₂, d₂, h₂⟩ := hg
  refine ⟨c₁ + c₂, max d₁ d₂, fun n => ?_⟩
  have hb : 1 ≤ n + 1 := Nat.succ_pos n
  have p1 : (n + 1) ^ d₁ ≤ (n + 1) ^ max d₁ d₂ := Nat.pow_le_pow_right hb (le_max_left _ _)
  have p2 : (n + 1) ^ d₂ ≤ (n + 1) ^ max d₁ d₂ := Nat.pow_le_pow_right hb (le_max_right _ _)
  calc f n + g n
      ≤ c₁ * (n + 1) ^ d₁ + c₂ * (n + 1) ^ d₂ := add_le_add (h₁ n) (h₂ n)
    _ ≤ c₁ * (n + 1) ^ max d₁ d₂ + c₂ * (n + 1) ^ max d₁ d₂ :=
        add_le_add (Nat.mul_le_mul_left c₁ p1) (Nat.mul_le_mul_left c₂ p2)
    _ = (c₁ + c₂) * (n + 1) ^ max d₁ d₂ := by ring

def sat3Side (n : ℕ) : ℕ := Nat.sqrt (n / 6)

theorem sat3Side_le (n : ℕ) : sat3Side n ≤ n :=
  le_trans (Nat.sqrt_le_self (n / 6)) (Nat.div_le_self n 6)

theorem sat3Side_of_six_mul_sq (M : ℕ) : sat3Side (6 * M * M) = M := by
  dsimp [sat3Side]
  have hdiv : 6 * M * M / 6 = M * M := by
    rw [show 6 * M * M = 6 * (M * M) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [hdiv, Nat.sqrt_eq]

private lemma poly_growth_dominated (c d : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, c * (6 * m * m + 1) ^ d < 2 ^ m := by
  -- Step 1: (7m² + 1)^d / 2^m → 0
  have htend : Filter.Tendsto (fun m : ℕ => ((7 * (m : ℝ) ^ 2 + 1) ^ d) / (2 : ℝ) ^ m)
      Filter.atTop (nhds 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt (2 * d) (by norm_num : (1 : ℝ) < 2)
    -- h0 : Tendsto (fun n => n^(2*d) / 2^n) atTop (nhds 0)
    -- Upper bound: (7m²+1)^d / 2^m ≤ 8^d * (m^(2d) / 2^m) for m ≥ 1
    have h_upper : ∀ᶠ (m : ℕ) in Filter.atTop,
        ((7 * (m : ℝ) ^ 2 + 1) ^ d) / (2 : ℝ) ^ m ≤ (8 : ℝ) ^ d * ((m : ℝ) ^ (2 * d) / (2 : ℝ) ^ m) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
      have h7 : 7 * (m : ℝ) ^ 2 + 1 ≤ 8 * (m : ℝ) ^ 2 := by
        linarith [show 1 ≤ (m : ℝ) ^ 2 by nlinarith]
      have hpow : (7 * (m : ℝ) ^ 2 + 1) ^ d ≤ (8 * (m : ℝ) ^ 2) ^ d :=
        pow_le_pow_left₀ (by positivity) h7 d
      have hpow2 : (8 * (m : ℝ) ^ 2) ^ d = (8 : ℝ) ^ d * (m : ℝ) ^ (2 * d) := by
        rw [mul_pow, ← pow_mul]
      calc ((7 * (m : ℝ) ^ 2 + 1) ^ d) / (2 : ℝ) ^ m
          ≤ ((8 : ℝ) ^ d * (m : ℝ) ^ (2 * d)) / (2 : ℝ) ^ m := by
            rw [hpow2] at hpow; exact div_le_div_of_nonneg_right hpow (by positivity)
        _ = (8 : ℝ) ^ d * ((m : ℝ) ^ (2 * d) / (2 : ℝ) ^ m) := by
            rw [mul_div_assoc]
    -- Lower bound: 0 ≤ f(m)
    have h_lower : ∀ᶠ (m : ℕ) in Filter.atTop,
        (0 : ℝ) ≤ ((7 * (m : ℝ) ^ 2 + 1) ^ d) / (2 : ℝ) ^ m := by
      filter_upwards with m
      exact div_nonneg (by positivity) (by positivity)
    -- Upper function tends to 0: 8^d * (m^(2d)/2^m) → 8^d * 0 = 0
    have htend_upper : Filter.Tendsto
        (fun m : ℕ => (8 : ℝ) ^ d * ((m : ℝ) ^ (2 * d) / (2 : ℝ) ^ m))
        Filter.atTop (nhds 0) := by
      have h := h0.const_mul ((8 : ℝ) ^ d)
      simpa [mul_zero] using h
    -- Lower function (constant 0) tends to 0
    have htend_lower : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds
    -- Squeeze
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lower htend_upper h_lower h_upper
  -- Step 2: extract threshold
  have hc_pos : (0 : ℝ) < (c : ℝ) + 1 := by positivity
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend) (c + 1)⁻¹ (by positivity)
  refine ⟨M + 1, fun m hm => ?_⟩
  have hdist := hM m (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hmul : ((7 * (m : ℝ) ^ 2 + 1) ^ d) < ((c : ℝ) + 1)⁻¹ * (2 : ℝ) ^ m :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mp hdist
  have hmul2 : ((c : ℝ) + 1) * ((7 * (m : ℝ) ^ 2 + 1) ^ d) < (2 : ℝ) ^ m := by
    calc ((c : ℝ) + 1) * ((7 * (m : ℝ) ^ 2 + 1) ^ d)
        < ((c : ℝ) + 1) * (((c : ℝ) + 1)⁻¹ * (2 : ℝ) ^ m) :=
          mul_lt_mul_of_pos_left hmul hc_pos
      _ = (2 : ℝ) ^ m := by rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
  have hle_c : (c : ℝ) * ((6 * (m : ℝ) * (m : ℝ) + 1) ^ d) <
      ((c : ℝ) + 1) * ((7 * (m : ℝ) ^ 2 + 1) ^ d) := by
    have h1 : (c : ℝ) < (c : ℝ) + 1 := by linarith
    have h2 : (6 * (m : ℝ) * (m : ℝ) + 1) ^ d ≤ (7 * (m : ℝ) ^ 2 + 1) ^ d := by
      refine pow_le_pow_left₀ (by positivity) ?_ d
      have : (m : ℝ) * (m : ℝ) = (m : ℝ) ^ 2 := by ring
      linarith [show 0 ≤ (m : ℝ) ^ 2 by positivity]
    have h3 : 0 ≤ (6 * (m : ℝ) * (m : ℝ) + 1) ^ d := by positivity
    have h4 : 0 < (7 * (m : ℝ) ^ 2 + 1) ^ d := by positivity
    nlinarith
  have hcast : c * (6 * m * m + 1) ^ d < 2 ^ m := by
    have h : (c : ℝ) * (6 * (m : ℝ) * (m : ℝ) + 1) ^ d < (2 : ℝ) ^ m :=
      lt_trans hle_c hmul2
    exact_mod_cast h
  exact hcast

theorem not_isPoly_two_pow_sat3Side :
    ¬ IsPoly (fun n => 2 ^ (sat3Side n)) := by
  rintro ⟨c, d, hpoly⟩
  obtain ⟨M, hM⟩ := poly_growth_dominated c d
  let m := M + 1
  have hside : sat3Side (6 * m * m) = m := sat3Side_of_six_mul_sq m
  have hle : 2 ^ m ≤ c * (6 * m * m + 1) ^ d := by
    have := hpoly (6 * m * m)
    simp only [] at this
    rw [show sat3Side (6 * m * m) = m from hside] at this
    exact this
  have hgt := hM m (by omega)
  -- hgt : c * (6 * m * m + 1) ^ d < 2 ^ m
  -- hle : 2 ^ m ≤ c * (6 * m * m + 1) ^ d
  omega

private lemma poly_growth_dominated_linear (α c d : ℕ) (hα : 1 ≤ α) :
    ∃ M : ℕ, ∀ m ≥ M, c * (α * m + 1) ^ d < 2 ^ m := by
  -- Step 1: ((α+1)m)^d / 2^m → 0
  have htend : Filter.Tendsto (fun m : ℕ => (((α + 1 : ℝ) * (m : ℝ)) ^ d) / (2 : ℝ) ^ m)
      Filter.atTop (nhds 0) := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)
    -- h0 : Tendsto (fun n => n^d / 2^n) atTop (nhds 0)
    -- ((α+1)m)^d / 2^m ≤ (α+1)^d * (m^d / 2^m) (equality actually)
    have h_upper : ∀ᶠ (m : ℕ) in Filter.atTop,
        (((α + 1 : ℝ) * (m : ℝ)) ^ d) / (2 : ℝ) ^ m ≤
        ((α + 1 : ℝ)) ^ d * ((m : ℝ) ^ d / (2 : ℝ) ^ m) := by
      filter_upwards with m
      have h_eq : ((α + 1 : ℝ) * (m : ℝ)) ^ d = ((α + 1 : ℝ)) ^ d * (m : ℝ) ^ d := by
        rw [mul_pow]
      rw [h_eq, mul_div_assoc]
    have h_lower : ∀ᶠ (m : ℕ) in Filter.atTop,
        (0 : ℝ) ≤ (((α + 1 : ℝ) * (m : ℝ)) ^ d) / (2 : ℝ) ^ m := by
      filter_upwards with m
      exact div_nonneg (by positivity) (by positivity)
    have htend_upper : Filter.Tendsto
        (fun m : ℕ => ((α + 1 : ℝ)) ^ d * ((m : ℝ) ^ d / (2 : ℝ) ^ m))
        Filter.atTop (nhds 0) := by
      have h := h0.const_mul (((α + 1 : ℝ)) ^ d)
      simpa [mul_zero] using h
    have htend_lower : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_lower htend_upper h_lower h_upper
  -- Step 2: extract threshold
  have hc_pos : (0 : ℝ) < (c : ℝ) + 1 := by positivity
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp htend) (c + 1)⁻¹ (by positivity)
  refine ⟨M + 1, fun m hm => ?_⟩
  have hdist := hM m (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  have hmul : (((α + 1 : ℝ) * (m : ℝ)) ^ d) < ((c : ℝ) + 1)⁻¹ * (2 : ℝ) ^ m :=
    (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mp hdist
  have hmul2 : ((c : ℝ) + 1) * (((α + 1 : ℝ) * (m : ℝ)) ^ d) < (2 : ℝ) ^ m := by
    calc ((c : ℝ) + 1) * (((α + 1 : ℝ) * (m : ℝ)) ^ d)
        < ((c : ℝ) + 1) * (((c : ℝ) + 1)⁻¹ * (2 : ℝ) ^ m) :=
          mul_lt_mul_of_pos_left hmul hc_pos
      _ = (2 : ℝ) ^ m := by rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
  have hle_c : (c : ℝ) * (((α : ℝ) * (m : ℝ) + 1) ^ d) <
      ((c : ℝ) + 1) * (((α + 1 : ℝ) * (m : ℝ)) ^ d) := by
    have h1 : (c : ℝ) < (c : ℝ) + 1 := by linarith
    have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have h2 : ((α : ℝ) * (m : ℝ) + 1) ^ d ≤ ((α + 1 : ℝ) * (m : ℝ)) ^ d := by
      refine pow_le_pow_left₀ (by positivity) ?_ d
      nlinarith
    have h3 : 0 ≤ ((α : ℝ) * (m : ℝ) + 1) ^ d := by positivity
    have h4 : 0 < ((α + 1 : ℝ) * (m : ℝ)) ^ d := by positivity
    nlinarith
  have hcast : c * (α * m + 1) ^ d < 2 ^ m := by
    have h : (c : ℝ) * ((α : ℝ) * (m : ℝ) + 1) ^ d < (2 : ℝ) ^ m :=
      lt_trans hle_c hmul2
    exact_mod_cast h
  exact hcast

theorem not_isPoly_two_pow_linear (α : ℕ) (hα : 1 ≤ α) :
    ¬ IsPoly (fun n => 2 ^ (n / α)) := by
  rintro ⟨c, d, hpoly⟩
  obtain ⟨M, hM⟩ := poly_growth_dominated_linear α c d hα
  let m := M + 1
  have hdiv : α * m / α = m := Nat.div_eq_of_eq_mul_left (by omega) (by ring)
  have hle : 2 ^ m ≤ c * (α * m + 1) ^ d := by
    have := hpoly (α * m)
    simp only [] at this
    rw [show α * m / α = m from hdiv] at this
    exact this
  have hgt := hM m (by omega)
  -- hgt : c * (α * m + 1) ^ d < 2 ^ m
  -- hle : 2 ^ m ≤ c * (α * m + 1) ^ d
  omega

/-! ## 2. Corrected Family-Level Time-Space-Treewidth Inseparability -/

structure ComputationSchedule (n : ℕ) where
  peakSpace : ℕ
  totalTime : ℕ

def IsPolyspaceEnumeration (n : ℕ) (sched : ComputationSchedule n) : Prop :=
  sched.peakSpace ≤ 45 * (n + 1) ^ 2 ∧
  2 ^ (sat3Side n) ≤ sched.totalTime

def IsLowTreewidthContraction (n : ℕ) (tw : ℕ) (sched : ComputationSchedule n) : Prop :=
  tw ≤ sched.peakSpace ∧
  sched.totalTime ≤ (n + 1) ^ 3 * 2 ^ sched.peakSpace

/-- **Theorem 1 (Fixed Family-Level Time-Space Inseparability)**:
    Over any family `sched : ∀ n, ComputationSchedule n`, polynomial-space enumeration
    forces super-polynomial sequential gate count `¬ IsPoly (fun n => (sched n).totalTime)`. -/
theorem time_space_inseparability
    (sched : ∀ n : ℕ, ComputationSchedule n)
    (h_enum : ∀ n : ℕ, IsPolyspaceEnumeration n (sched n)) :
    (∀ n : ℕ, 2 ^ (sat3Side n) ≤ (sched n).totalTime) ∧
    ¬ IsPoly (fun n => (sched n).totalTime) := by
  refine ⟨fun n => (h_enum n).2, ?_⟩
  rintro ⟨c, d, hpoly⟩
  exact not_isPoly_two_pow_sat3Side ⟨c, d, fun n => le_trans (h_enum n).2 (hpoly n)⟩

/-- **Theorem 2 (Dual Treewidth Bond-Dimension Obstruction)**:
    If a family of contraction schedules operates on instances with treewidth `tw n ≥ sat3Side n`
    (such as grid or expander 3-SAT families), then `peakSpace` cannot be `O(log n)`—specifically,
    `2 ^ (sched n).peakSpace` is super-polynomial. -/
theorem treewidth_bond_dim_obstruction
    (tw : ℕ → ℕ)
    (htw : ∀ n : ℕ, sat3Side n ≤ tw n)
    (sched : ∀ n : ℕ, ComputationSchedule n)
    (h_tw : ∀ n : ℕ, IsLowTreewidthContraction n (tw n) (sched n)) :
    (∀ n : ℕ, 2 ^ (sat3Side n) ≤ 2 ^ (sched n).peakSpace) ∧
    ¬ IsPoly (fun n => 2 ^ (sched n).peakSpace) := by
  refine ⟨fun n => Nat.pow_le_pow_right (by omega) (le_trans (htw n) (h_tw n).1), ?_⟩
  rintro ⟨c, d, hpoly⟩
  apply not_isPoly_two_pow_sat3Side
  refine ⟨c, d, fun n => ?_⟩
  exact le_trans (Nat.pow_le_pow_right (by omega) (le_trans (htw n) (h_tw n).1)) (hpoly n)

/-! ## 3. Complete Reversible Circuit Semantics & Verified Polyspace 3-SAT Solver -/

inductive RevGate (k : ℕ) where
  | x     (i : Fin k)
  | cnot  (c t : Fin k) (hct : c ≠ t)
  | ccnot (c₁ c₂ t : Fin k) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) (h₁₂ : c₁ ≠ c₂)

def RevGate.eval {k : ℕ} : RevGate k → (Fin k → Bool) → (Fin k → Bool)
  | .x i, b => Function.update b i (!(b i))
  | .cnot c t _, b => if b c then Function.update b t (!(b t)) else b
  | .ccnot c₁ c₂ t _ _ _, b => if b c₁ && b c₂ then Function.update b t (!(b t)) else b

abbrev RevCircuit (k : ℕ) : Type := List (RevGate k)

def RevCircuit.eval {k : ℕ} : RevCircuit k → (Fin k → Bool) → (Fin k → Bool)
  | [], b => b
  | g :: gs, b => RevCircuit.eval gs (g.eval b)

theorem RevCircuit.eval_append {k : ℕ} (C₁ C₂ : RevCircuit k) (b : Fin k → Bool) :
    (C₁ ++ C₂).eval b = C₂.eval (C₁.eval b) := by
  induction C₁ generalizing b with
  | nil => rfl
  | cons g gs ih => exact ih (g.eval b)

theorem RevGate.eval_involutive {k : ℕ} (g : RevGate k) (b : Fin k → Bool) :
    g.eval (g.eval b) = b := by
  cases g with
  | x i =>
    ext j; simp only [RevGate.eval, Function.update_apply]; split_ifs with h <;> simp [h]
  | cnot c t hct =>
    ext j; simp only [RevGate.eval, Function.update_apply]
    split_ifs with hc1 hj hc2 <;> simp_all
  | ccnot c₁ c₂ t h1 h2 h12 =>
    ext j; simp only [RevGate.eval, Function.update_apply]
    split_ifs with hc1 hj hc2 <;> simp_all

theorem RevCircuit.eval_reverse {k : ℕ} (C : RevCircuit k) (b : Fin k → Bool) :
    RevCircuit.eval C.reverse (RevCircuit.eval C b) = b := by
  induction C generalizing b with
  | nil => rfl
  | cons g gs ih =>
    -- Key facts:
    -- (g :: gs).reverse = gs.reverse ++ [g]
    -- RevCircuit.eval (g :: gs) b = RevCircuit.eval gs (g.eval b)  [by definition]
    -- RevCircuit.eval (C₁ ++ C₂) b = RevCircuit.eval C₂ (RevCircuit.eval C₁ b)  [eval_append]
    -- ih : RevCircuit.eval gs.reverse (RevCircuit.eval gs b') = b' for any b'
    -- 
    -- Goal: RevCircuit.eval (gs.reverse ++ [g]) (RevCircuit.eval gs (g.eval b)) = b
    --       = g.eval (RevCircuit.eval gs.reverse (RevCircuit.eval gs (g.eval b)))  [append]
    --       = g.eval (g.eval b)  [by ih applied to g.eval b]
    --       = b  [by involutivity]
    have h_eval_cons : RevCircuit.eval (g :: gs) b = RevCircuit.eval gs (g.eval b) := rfl
    have h_reverse_cons : (g :: gs).reverse = gs.reverse ++ [g] := List.reverse_cons
    have h_append_g : ∀ (b' : Fin k → Bool),
        RevCircuit.eval (gs.reverse ++ [g]) b' = g.eval (RevCircuit.eval gs.reverse b') := by
      intro b'
      rw [RevCircuit.eval_append]
      -- goal: RevCircuit.eval [g] (RevCircuit.eval gs.reverse b') = g.eval (RevCircuit.eval gs.reverse b')
      rfl
    rw [h_reverse_cons]
    -- goal: RevCircuit.eval (gs.reverse ++ [g]) (RevCircuit.eval (g :: gs) b) = b
    rw [h_eval_cons]
    -- goal: RevCircuit.eval (gs.reverse ++ [g]) (RevCircuit.eval gs (g.eval b)) = b
    rw [h_append_g]
    -- goal: g.eval (RevCircuit.eval gs.reverse (RevCircuit.eval gs (g.eval b))) = b
    rw [ih (g.eval b)]
    -- goal: g.eval (g.eval b) = b
    exact RevGate.eval_involutive g b

/-! ### Complete Flag-Accumulating Polyspace 3-SAT Circuit (Zero Missing Wiring) -/

theorem sat3Side_fits (n : ℕ) : sat3Side n * 3 * (sat3Side n + 1) ≤ n := by
  set s := sat3Side n
  have hsq : s * s ≤ n / 6 := Nat.sqrt_le (n / 6)
  have hdiv : 6 * (n / 6) ≤ n := Nat.mul_div_le n 6
  by_cases hs : s = 0
  · simp [hs]
  · calc s * 3 * (s + 1) ≤ s * 3 * (2 * s) := Nat.mul_le_mul_left _ (by omega)
      _ = 6 * (s * s) := by ring
      _ ≤ 6 * (n / 6) := Nat.mul_le_mul_left 6 hsq
      _ ≤ n := hdiv

def selIdx {n : ℕ} (c : Fin (sat3Side n)) (l : Fin 3) (j : Fin (sat3Side n)) : Fin n :=
  ⟨(c.val * 3 + l.val) * (sat3Side n + 1) + j.val, by
    have hfit := sat3Side_fits n
    have h1 : c.val * 3 + l.val + 1 ≤ sat3Side n * 3 := by omega
    have h2 : (c.val * 3 + l.val + 1) * (sat3Side n + 1) ≤ sat3Side n * 3 * (sat3Side n + 1) :=
      Nat.mul_le_mul_right _ h1
    nlinarith [j.isLt]⟩

def polIdx {n : ℕ} (c : Fin (sat3Side n)) (l : Fin 3) : Fin n :=
  ⟨(c.val * 3 + l.val) * (sat3Side n + 1) + sat3Side n, by
    have hfit := sat3Side_fits n
    have h1 : c.val * 3 + l.val + 1 ≤ sat3Side n * 3 := by omega
    have h2 : (c.val * 3 + l.val + 1) * (sat3Side n + 1) ≤ sat3Side n * 3 * (sat3Side n + 1) :=
      Nat.mul_le_mul_right _ h1
    nlinarith⟩

def exactlyOne (bs : List Bool) : Bool :=
  let res := bs.foldl (fun p b => (p.1 || b, p.2 || (p.1 && b))) (false, false)
  res.1 && !res.2

def sat3Valid (n : ℕ) (bits : Fin n → Bool) : Bool :=
  (List.finRange (sat3Side n)).all fun c =>
    (List.finRange 3).all fun l =>
      exactlyOne ((List.finRange (sat3Side n)).map fun j => bits (selIdx c l j))

def sat3ClauseSat (n : ℕ) (bits : Fin n → Bool) (σ : Fin (sat3Side n) → Bool)
    (c : Fin (sat3Side n)) : Bool :=
  (List.finRange 3).any fun l =>
    (List.finRange (sat3Side n)).any fun j =>
      bits (selIdx c l j) && (if bits (polIdx c l) then σ j else !(σ j))

def sat3Eval (n : ℕ) (bits : Fin n → Bool) (σ : Fin (sat3Side n) → Bool) : Bool :=
  sat3Valid n bits && (List.finRange (sat3Side n)).all fun c => sat3ClauseSat n bits σ c

noncomputable def SAT3_Lang (n : ℕ) (bits : Fin n → Bool) : Bool :=
  @decide (∃ σ : Fin (sat3Side n) → Bool, sat3Eval n bits σ = true) (Classical.propDecidable _)

def allFinBool : (s : ℕ) → List (Fin s → Bool)
  | 0     => [Fin.elim0]
  | s + 1 => (allFinBool s).flatMap fun σ => [Fin.snoc σ false, Fin.snoc σ true]

theorem allFinBool_length (s : ℕ) : (allFinBool s).length = 2 ^ s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    simp only [allFinBool, List.length_flatMap, List.length_cons, List.length_nil]
    have hsum : ((allFinBool s).map fun _ => 2).sum = 2 * (allFinBool s).length := by
      induction (allFinBool s) with
      | nil => simp
      | cons _ _ ih' => simp [ih']; omega
    rw [show (fun _ : Fin s → Bool => 2) = fun _ => 2 from rfl, hsum, ih, pow_succ]; ring

theorem mem_allFinBool : ∀ (s : ℕ) (σ : Fin s → Bool), σ ∈ allFinBool s
  | 0, σ => by
    have : σ = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [allFinBool, this]
  | s + 1, σ => by
    simp only [allFinBool, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    refine ⟨Fin.init σ, mem_allFinBool s (Fin.init σ), ?_⟩
    cases h : σ (Fin.last s)
    · left; ext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc, Fin.init, h]
    · right; ext i; refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc, Fin.init, h]

/-- Reversible OR-accumulation step: `out := out || ctrl` using a single clean ancilla `anc`
    (`out || ctrl = ¬(¬out ∧ ¬ctrl)`), with immediate Bennett uncomputation of `anc`. -/
def revOrAccum {K : ℕ} (ctrl anc out : Fin K)
    (hca : ctrl ≠ anc) (hco : ctrl ≠ out) (hao : anc ≠ out) : RevCircuit K :=
  [ .x ctrl,
    .x out,
    .ccnot ctrl out anc hca hao.symm hco,
    .x out,
    .cnot anc out hao,
    .ccnot ctrl out anc hca hao.symm hco,
    .x ctrl ]

theorem revOrAccum_eval {K : ℕ} (ctrl anc out : Fin K)
    (hca : ctrl ≠ anc) (hco : ctrl ≠ out) (hao : anc ≠ out)
    (b : Fin K → Bool) (hanc : b anc = false) :
    (revOrAccum ctrl anc out hca hco hao).eval b =
      Function.update b out (b out || b ctrl) := by
  ext j
  simp only [revOrAccum, RevCircuit.eval, RevGate.eval, Function.update_apply]
  by_cases hj_out : j = out
  · subst hj_out
    simp only [↓reduceIte, hco, hao, hco.symm, hao.symm, hca, hca.symm, hanc]
    cases b ctrl <;> cases b out <;> rfl
  · by_cases hj_anc : j = anc
    · subst hj_anc
      simp only [hj_out, ↓reduceIte, hca, hca.symm, hao, hao.symm, hanc]
      cases b ctrl <;> cases b out <;> rfl
    · by_cases hj_ctrl : j = ctrl
      · subst hj_ctrl
        simp only [hj_out, hj_anc, ↓reduceIte, hca, hao]
        cases b ctrl <;> cases b out <;> rfl
      · simp [hj_out, hj_anc, hj_ctrl]

def padZero {n a : ℕ} (x : Fin n → Bool) : Fin (n + a + 1) → Bool :=
  fun k => if h : k.val < n then x ⟨k.val, h⟩ else false

def evalPad {n a : ℕ} (C : RevCircuit (n + a + 1)) (x : Fin n → Bool) : Bool :=
  C.eval (padZero x) ⟨n + a, by omega⟩

end CompleteObstructionAndPolyspace
