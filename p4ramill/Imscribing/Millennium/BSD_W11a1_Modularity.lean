import Mathlib
import Imscribing.Millennium.TrilatticeBSD
import Imscribing.Millennium.TrilatticeBSD11a1Fourier
import Imscribing.Millennium.TrilatticeBSDCoreProofs
import Imscribing.Millennium.BSD_W11a1_Descent

noncomputable section

namespace Imscribing.Millennium.TrilatticeBSD

open scoped ModularForm UpperHalfPlane MatrixGroups
open Polynomial

/-- `f11` is invariant under `T : z ↦ z + 1` (the `e^{2πi/12}` and `e^{22πi/12}` phases cancel). -/
theorem f11_T_invariant (z : ℍ) :
    f11 (ModularGroup.T • z) = f11 z := by
  rw [UpperHalfPlane.modular_T_smul]
  have hq24 :
      Function.Periodic.qParam 24 (1 + (z : ℂ)) ^ 2 *
        Function.Periodic.qParam 24 (11 * (1 + (z : ℂ))) ^ 2 =
      Function.Periodic.qParam 24 (z : ℂ) ^ 2 *
        Function.Periodic.qParam 24 (11 * (z : ℂ)) ^ 2 := by
    unfold Function.Periodic.qParam
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add, ← Complex.exp_add]
    have h1 :
        ((2 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * (1 + (z : ℂ)) / ((24 : ℝ) : ℂ)) +
          ((2 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * (11 * (1 + (z : ℂ))) / ((24 : ℝ) : ℂ)) =
        ((2 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * (z : ℂ) / ((24 : ℝ) : ℂ)) +
          ((2 : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I * (11 * (z : ℂ)) / ((24 : ℝ) : ℂ)) +
          2 * ↑Real.pi * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have heta_q : ∀ (m n : ℕ),
      ModularForm.eta_q n ((m : ℂ) * (1 + (z : ℂ))) =
        ModularForm.eta_q n ((m : ℂ) * (z : ℂ)) := by
    intro m n
    rw [ModularForm.eta_q_eq_cexp, ModularForm.eta_q_eq_cexp]
    have h1 :
        2 * ↑Real.pi * Complex.I * (↑n + 1) * ((m : ℂ) * (1 + (z : ℂ))) =
          2 * ↑Real.pi * Complex.I * (↑n + 1) * ((m : ℂ) * (z : ℂ)) +
            ((m * (n + 1) : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]
  dsimp [f11]
  unfold ModularForm.eta
  have h1 : (∏' n, (1 - ModularForm.eta_q n (1 + (z : ℂ)))) =
      ∏' n, (1 - ModularForm.eta_q n (z : ℂ)) :=
    tprod_congr fun n => congrArg (fun u => 1 - u) (by simpa using heta_q 1 n)
  have h11 : (∏' n, (1 - ModularForm.eta_q n (11 * (1 + (z : ℂ))))) =
      ∏' n, (1 - ModularForm.eta_q n (11 * (z : ℂ))) :=
    tprod_congr fun n => congrArg (fun u => 1 - u) (heta_q 11 n)
  rw [h1, h11]
  calc
    (Function.Periodic.qParam 24 (1 + (z : ℂ)) * ∏' n, (1 - ModularForm.eta_q n (z : ℂ))) ^ 2 *
      (Function.Periodic.qParam 24 (11 * (1 + (z : ℂ))) * ∏' n, (1 - ModularForm.eta_q n (11 * (z : ℂ)))) ^ 2
        = (Function.Periodic.qParam 24 (1 + (z : ℂ)) ^ 2 *
            Function.Periodic.qParam 24 (11 * (1 + (z : ℂ))) ^ 2) *
          (∏' n, (1 - ModularForm.eta_q n (z : ℂ))) ^ 2 *
          (∏' n, (1 - ModularForm.eta_q n (11 * (z : ℂ)))) ^ 2 := by ring
    _ = (Function.Periodic.qParam 24 (z : ℂ) ^ 2 *
          Function.Periodic.qParam 24 (11 * (z : ℂ)) ^ 2) *
          (∏' n, (1 - ModularForm.eta_q n (z : ℂ))) ^ 2 *
          (∏' n, (1 - ModularForm.eta_q n (11 * (z : ℂ)))) ^ 2 := by rw [hq24]
    _ = _ := by ring

private lemma slDenom_eval (g : SL(2, ℤ)) (z : ℍ) :
    slDenom g z = ((g 1 0 : ℤ) : ℂ) * (z : ℂ) + ((g 1 1 : ℤ) : ℂ) := by
  have hdet : (0 : ℝ) < (g : GL (Fin 2) ℝ).det.val := by simp [ModularGroup.det_coe]
  dsimp [slDenom]
  simp [ModularGroup.denom_apply, UpperHalfPlane.σ, hdet]

private lemma sl_smul_coe (g : SL(2, ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) =
      (((g 0 0 : ℤ) : ℂ) * (z : ℂ) + ((g 0 1 : ℤ) : ℂ)) /
        (((g 1 0 : ℤ) : ℂ) * (z : ℂ) + ((g 1 1 : ℤ) : ℂ)) := by
  have hdet : (0 : ℝ) < (g : GL (Fin 2) ℝ).det.val := by simp [ModularGroup.det_coe]
  simp [ModularGroup.sl_moeb, UpperHalfPlane.coe_smul, UpperHalfPlane.num,
    UpperHalfPlane.denom, UpperHalfPlane.σ, hdet]

/-- Exact `12`-th power weight-2 modularity of `f11` for **every** `γ ∈ Γ₀(11)`. -/
theorem f11_pow12_Gamma0 (γ : CongruenceSubgroup.Gamma0 11) (z : ℍ) :
    f11 ((γ : SL(2, ℤ)) • z) ^ 12 =
      slDenom (γ : SL(2, ℤ)) z ^ 24 * f11 z ^ 12 := by
  have hc0 : (((γ : SL(2, ℤ)) 1 0 : ℤ) : ZMod 11) = 0 :=
    CongruenceSubgroup.Gamma0_mem.mp γ.2
  have hc_dvd : (11 : ℤ) ∣ (γ : SL(2, ℤ)) 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp hc0
  obtain ⟨c', hc'⟩ := hc_dvd
  let a : ℤ := (γ : SL(2, ℤ)) 0 0
  let b : ℤ := (γ : SL(2, ℤ)) 0 1
  let d : ℤ := (γ : SL(2, ℤ)) 1 1
  let γ' : SL(2, ℤ) :=
    ⟨!![a, 11 * b; c', d], by
      have hdet := (γ : SL(2, ℤ)).2
      rw [Matrix.det_fin_two] at hdet ⊢
      change a * d - b * ((γ : SL(2, ℤ)) 1 0) = 1 at hdet
      rw [hc'] at hdet
      change a * d - (11 * b) * c' = 1
      linarith⟩
  let z11 : ℍ := ⟨11 * (z : ℂ), by
    change 0 < (11 * (z : ℂ)).im
    simp [Complex.mul_im, z.im_pos]⟩
  have hden_eq : slDenom γ' z11 = slDenom (γ : SL(2, ℤ)) z := by
    rw [slDenom_eval, slDenom_eval]
    change (c' : ℂ) * (11 * (z : ℂ)) + (d : ℂ) =
      (((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (z : ℂ) + (d : ℂ)
    rw [hc']
    push_cast
    ring
  have hden_ne : slDenom (γ : SL(2, ℤ)) z ≠ 0 :=
    UpperHalfPlane.denom_ne_zero ((γ : SL(2, ℤ)) : GL (Fin 2) ℝ) z
  have hden1_ne : (((γ : SL(2, ℤ)) 1 0 : ℤ) : ℂ) * (z : ℂ) + (d : ℂ) ≠ 0 := by
    rwa [← slDenom_eval]
  have hden2_ne : (c' : ℂ) * (11 * (z : ℂ)) + (d : ℂ) ≠ 0 := by
    have h2 : slDenom γ' z11 ≠ 0 := hden_eq ▸ hden_ne
    simpa [slDenom_eval, γ', z11] using h2
  have hz_act : 11 * (((γ : SL(2, ℤ)) • z : ℍ) : ℂ) = ((γ' • z11 : ℍ) : ℂ) := by
    rw [sl_smul_coe, sl_smul_coe]
    change 11 * (((a : ℂ) * (z : ℂ) + (b : ℂ)) / (((γ : SL(2, ℤ)) 1 0 : ℤ) * (z : ℂ) + (d : ℂ))) =
      ((a : ℂ) * (11 * (z : ℂ)) + ((11 * b : ℤ) : ℂ)) / ((c' : ℂ) * (11 * (z : ℂ)) + (d : ℂ))
    rw [hc']
    push_cast
    field_simp [hden1_ne, hden2_ne]
  have h1 := eta_pow24_sl_action (γ : SL(2, ℤ)) z
  have h2 := eta_pow24_sl_action γ' z11
  have hf11_pow : ∀ w : ℍ, f11 w ^ 12 =
      ModularForm.eta (w : ℂ) ^ 24 * ModularForm.eta (11 * (w : ℂ)) ^ 24 := by
    intro w; dsimp [f11]; ring
  rw [hf11_pow, hf11_pow, hz_act, h1, h2, hden_eq]
  ring

private lemma coeff_mul_one_sub_X_pow (P : Polynomial ℤ) (m k : ℕ) :
    (P * (1 - Polynomial.X ^ m)).coeff k =
      P.coeff k - if m ≤ k then P.coeff (k - m) else 0 := by
  rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul]
  split_ifs with hmk
  · have hsum :
        ∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * (Polynomial.X ^ m).coeff x.2 =
          P.coeff (k - m) := by
      rw [Finset.sum_eq_single (k - m, m)]
      · simp
      · intro x hx hne
        rw [Finset.mem_antidiagonal] at hx
        rw [Polynomial.coeff_X_pow, if_neg (fun hxm => hne (Prod.ext (by omega) hxm)), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_antidiagonal.mpr (Nat.sub_add_cancel hmk)) hnot
    rw [hsum]
  · have hsum :
        ∑ x ∈ Finset.antidiagonal k, P.coeff x.1 * (Polynomial.X ^ m).coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Finset.mem_antidiagonal] at hx
      rw [Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]
    rw [hsum, sub_zero]

private lemma coeff_mul_one_sub_X_pow_sq (P : Polynomial ℤ) (m k : ℕ) :
    (P * (1 - Polynomial.X ^ m) * (1 - Polynomial.X ^ m)).coeff k =
      P.coeff k - 2 * (if m ≤ k then P.coeff (k - m) else 0) +
        (if 2 * m ≤ k then P.coeff (k - 2 * m) else 0) := by
  rw [coeff_mul_one_sub_X_pow, coeff_mul_one_sub_X_pow]
  split_ifs with h1 h2
  · rw [coeff_mul_one_sub_X_pow, if_pos (by omega), show k - m - m = k - 2 * m from by omega]; ring
  · rw [coeff_mul_one_sub_X_pow, if_neg (by omega)]; ring
  · omega
  · ring

private lemma poly11_coeff_step (P : Polynomial ℤ) {k m : ℕ} (hkm : k < m) :
    (P * (1 - Polynomial.X ^ m)).coeff k = P.coeff k := by
  rw [coeff_mul_one_sub_X_pow, if_neg (by omega), sub_zero]

private lemma poly11_succ' (N : ℕ) :
    poly11 (N + 1) =
      poly11 N * (1 - Polynomial.X ^ (N + 1)) * (1 - Polynomial.X ^ (N + 1)) *
        (1 - Polynomial.X ^ (11 * (N + 1))) * (1 - Polynomial.X ^ (11 * (N + 1))) := by
  dsimp [poly11]
  rw [Finset.prod_range_succ, Finset.prod_range_succ]
  ring

private def stepSmall (f : ℕ → ℤ) (m k : ℕ) : ℤ :=
  f k - 2 * (if m ≤ k then f (k - m) else 0) + (if 2 * m ≤ k then f (k - 2 * m) else 0)

private def poly11Small : ℕ → ℕ → ℤ
  | 0, k => if k = 1 then 1 else 0
  | N + 1, k => stepSmall (poly11Small N) (N + 1) k

private lemma poly11_coeff_eq_small (N : ℕ) :
    ∀ k : ℕ, k ≤ 10 → (poly11 N).coeff k = poly11Small N k := by
  induction N with
  | zero =>
      intro k _
      have h0 : poly11 0 = Polynomial.X := by simp [poly11]
      rw [h0, Polynomial.coeff_X]
      by_cases hk1 : k = 1 <;> simp [poly11Small, hk1, eq_comm]
  | succ N ih =>
      intro k hk
      have hk11 : k < 11 * (N + 1) := by omega
      rw [poly11_succ', poly11_coeff_step _ hk11, poly11_coeff_step _ hk11,
        coeff_mul_one_sub_X_pow_sq]
      dsimp [poly11Small, stepSmall]
      rw [ih k hk]
      congr 1
      · congr 1
        split_ifs with h1
        · rw [ih (k - (N + 1)) (by omega)]
        · rfl
      · split_ifs with h2
        · rw [ih (k - 2 * (N + 1)) (by omega)]
        · rfl

theorem c11_two : c11 2 = -2 := by
  rw [← poly11_coeff_eq_c11 (N := 2) le_rfl, poly11_coeff_eq_small 2 2 (by norm_num)]
  decide

theorem c11_three : c11 3 = -1 := by
  rw [← poly11_coeff_eq_c11 (N := 3) le_rfl, poly11_coeff_eq_small 3 3 (by norm_num)]
  decide

theorem c11_five : c11 5 = 1 := by
  rw [← poly11_coeff_eq_c11 (N := 5) le_rfl, poly11_coeff_eq_small 5 5 (by norm_num)]
  decide

theorem c11_seven : c11 7 = -2 := by
  rw [← poly11_coeff_eq_c11 (N := 7) le_rfl, poly11_coeff_eq_small 7 7 (by norm_num)]
  decide

/-- Verification that `c11` matches the Frobenius traces of `W11a1` at `p = 2, 3, 5, 7`. -/
theorem c11_matches_W11a1_small_primes :
    c11 2 = frobeniusTraceAtPrime W11a1_int 2 ∧
    c11 3 = frobeniusTraceAtPrime W11a1_int 3 ∧
    c11 5 = @frobeniusTraceAtPrime W11a1_int 5 ⟨by norm_num⟩ ∧
    c11 7 = @frobeniusTraceAtPrime W11a1_int 7 ⟨by norm_num⟩ := by
  rw [c11_two, c11_three, c11_five, c11_seven, W11a1_a2, W11a1_a3, W11a1_a5, W11a1_a7]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- If `c11` agrees with `W11a1_dirichlet.coeff` (Eichler–Shimura), `K11_L11_eq_LSeries`
directly supplies `mellin_matches_LSeries` for `W11a1`. -/
theorem W11a1_mellin_matches_LSeries_of_coeff_eq
    (hES : ∀ n : ℕ, (c11 n : ℂ) = W11a1_dirichlet.coeff n) :
    ∀ s : ℂ, (3 / 2 : ℝ) < s.re →
      ((((2 * Real.pi / Real.sqrt 11 : ℝ) : ℂ) ^ s) / Complex.Gamma s) *
          K11_lambda11 s =
        LSeries W11a1_dirichlet.coeff s := by
  intro s hs
  rw [K11_L11_eq_LSeries hs]
  congr 1
  funext n
  exact hES n

/-- Close `BSDResolutionClosure W11a1` directly from Eichler–Shimura (`c11 = W11a1_dirichlet.coeff`),
trivial `2`-Selmer package (`|Sel₂| = 1`), and `RealPeriodData` / `ShaObstructionData`. -/
noncomputable def W11a1_bsd_closure_of_eichler_and_descent
    (hES : ∀ n : ℕ, (c11 n : ℂ) = W11a1_dirichlet.coeff n)
    (pkg : TwoSelmerDescentPackage W11a1)
    (hSel : Nat.card pkg.selmer2 = 1)
    (periodData : RealPeriodData W11a1)
    (hPeriod : periodData.realPeriod = 25 * (K11_L11 1).re)
    (shaData : ShaObstructionData W11a1)
    (hSha : Nat.card shaData.Sha = 1)
    (selmerData : SelmerCorankBalance W11a1 0)
    (hShaZero : selmerData.shaCorank = 0) :
    Resolution.BSDResolutionClosure W11a1 :=
  W11a1_bsd_closure_no_dirichlet
    (W11a1_mellin_matches_LSeries_of_coeff_eq hES)
    periodData hPeriod shaData hSha
    (twoSelmer_one_forces_all_torsion pkg hSel)
    selmerData hShaZero

end Imscribing.Millennium.TrilatticeBSD
