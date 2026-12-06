import Imscribing.Millennium.BSD_AnalyticBase
import Imscribing.Millennium.BSD_W11a1_Modularity
import Mathlib.Data.Nat.Factorization.Basic

/-!
# W11a1 Modularity & Eichler-Shimura Structural Bridge

1. Constructs `ModularContinuationData W11a1` (with `L := K11_L11`,
   `completedL := K11_lambda11`, `conductor := 11`, `rootNumber := 1`) from a
   Dirichlet coefficient match on `exists_globalMinimalModel W11a1`.
2. Reduces `W11a1_eichler_shimura : ∀ n, (c11 n : ℂ) = W11a1_dirichlet.coeff n`
   axiom-free and sorry-free to:
   - Hecke multiplicativity on `c11`,
   - good-prime `T_p` recurrence on `c11`,
   - `p = 11` bad-prime power match,
   - prime trace congruence `c11 p = frobeniusTraceAtPrime W11a1_int p` for `p ≠ 11`
     (already proved for `p ∈ {2, 3, 5, 7}` in `c11_matches_W11a1_small_primes`).
-/

namespace Imscribing.Millennium.TrilatticeBSD

open Complex

noncomputable def W11a1_modularContinuation_of_coeff_eq
    (hES : ∀ n : ℕ, (c11 n : ℂ) =
      (unconditionalHasseWeilDirichlet W11a1
        (Classical.choice (exists_globalMinimalModel W11a1))).coeff n) :
    Imscribing.Millennium.BSDResolution.ModularContinuationData W11a1 where
  L := K11_L11
  entire := K11_L11_entire
  matches_LSeries := by
    intro s hs
    have hL : K11_L11 s = LSeries (fun n => (c11 n : ℂ)) s := by
      simpa [K11_L11] using K11_L11_eq_LSeries hs
    rw [hL]
    congr 1
    funext n
    exact hES n
  conductor := 11
  conductor_pos := by norm_num
  rootNumber := 1
  rootNumber_sq := Or.inl rfl
  completedL := K11_lambda11
  completedL_entire := K11_lambda11_entire
  completedL_eq := by
    intro s hs
    have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero (fun m hm => by
      have hre := congrArg Complex.re hm
      simp at hre
      linarith)
    have h11_ne : ((11 : ℝ) : ℂ) ≠ 0 := by norm_num
    have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2pi_pos.ne'
    have hsq11_pos : 0 < √(11 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hq_pos : 0 < 2 * Real.pi / √(11 : ℝ) := div_pos h2pi_pos hsq11_pos
    have hq_ne : ((2 * Real.pi / √(11 : ℝ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq_pos.ne'
    have hlog_eq : Real.log (2 * Real.pi / √(11 : ℝ)) = Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log 11 := by
      rw [Real.log_div h2pi_pos.ne' hsq11_pos.ne', Real.sqrt_eq_rpow, Real.log_rpow (by norm_num)]
    have hexp_pref :
        (11 : ℂ) ^ (s / 2) * ((2 * Real.pi : ℝ) : ℂ) ^ (-s) *
          ((2 * Real.pi / √(11 : ℝ) : ℝ) : ℂ) ^ s = 1 := by
      have h11_c : (11 : ℂ) = ((11 : ℝ) : ℂ) := by norm_num
      rw [h11_c, Complex.cpow_def_of_ne_zero h11_ne,
          Complex.cpow_def_of_ne_zero h2pi_ne,
          Complex.cpow_def_of_ne_zero hq_ne]
      rw [← Complex.ofReal_log (by norm_num),
          ← Complex.ofReal_log h2pi_pos.le,
          ← Complex.ofReal_log hq_pos.le]
      rw [← Complex.exp_add, ← Complex.exp_add, hlog_eq]
      have hzero : (Real.log 11 : ℂ) * (s / 2) + (Real.log (2 * Real.pi) : ℂ) * (-s) +
          ((Real.log (2 * Real.pi) - (1 / 2 : ℝ) * Real.log 11 : ℝ) : ℂ) * s = 0 := by
        push_cast
        ring
      rw [hzero, Complex.exp_zero]
    have hc2pi : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    dsimp [K11_L11]
    rw [hc2pi]
    calc K11_lambda11 s
        = 1 * K11_lambda11 s := (one_mul _).symm
      _ = ((11 : ℂ) ^ (s / 2) * ((2 * Real.pi : ℝ) : ℂ) ^ (-s) *
            ((2 * Real.pi / √(11 : ℝ) : ℝ) : ℂ) ^ s) * K11_lambda11 s := by
          rw [hexp_pref]
      _ = (11 : ℂ) ^ (s / 2) * ((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s *
            (((2 * Real.pi / √(11 : ℝ) : ℝ) : ℂ) ^ s / Complex.Gamma s * K11_lambda11 s) := by
          field_simp [hΓ]
  functional_equation := by
    intro s
    simpa using K11_lambda11_functional_equation s

theorem W11a1_eichler_shimura_of_hecke_and_congruence
    (h_mult : ∀ m n : ℕ, m.Coprime n → c11 (m * n) = c11 m * c11 n)
    (h_rec : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 11 → ∀ k : ℕ, 2 ≤ k →
      c11 (p ^ k) = c11 p * c11 (p ^ (k - 1)) - (p : ℤ) * c11 (p ^ (k - 2)))
    (h_bad : ∀ k : ℕ, 1 ≤ k → (c11 (11 ^ k) : ℂ) = W11a1_dirichlet.coeff (11 ^ k))
    (h_prime : ∀ (p : ℕ) [Fact (Nat.Prime p)], p ≠ 11 →
      c11 p = frobeniusTraceAtPrime W11a1_int p) :
    ∀ n : ℕ, (c11 n : ℂ) = W11a1_dirichlet.coeff n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp [c11_zero, W11a1_dirichlet.coeff_zero]
    | 1 =>
      simp [c11_one, W11a1_dirichlet.coeff_one]
    | n + 2 =>
      set m := n + 2
      have hm_ne : m ≠ 0 := by omega
      let p := m.minFac
      have hp : Nat.Prime p := Nat.minFac_prime (by omega)
      haveI : Fact (Nat.Prime p) := ⟨hp⟩
      have hpdvd : p ∣ m := Nat.minFac_dvd m
      let k := m.factorization p
      have hk : 1 ≤ k := (hp.dvd_iff_one_le_factorization hm_ne).mp hpdvd
      let a := p ^ k
      let b := m / a
      have ha_dvd : a ∣ m := Nat.ordProj_dvd m p
      have ha_pos : 0 < a := pow_pos hp.pos k
      have ha_gt1 : 1 < a := one_lt_pow₀ hp.one_lt (by omega)
      have hab : a * b = m := Nat.mul_div_cancel' ha_dvd
      have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd (by omega) ha_dvd) ha_pos
      have hcop : a.Coprime b := (Nat.coprime_ordCompl hp hm_ne).pow_left k
      by_cases hb1 : b = 1
      · have hma : m = p ^ k := by
          have : m = a := by rw [← hab, hb1, mul_one]
          exact this
        rw [hma]
        by_cases hp11 : p = 11
        · rw [hp11]
          exact h_bad k hk
        · have hp_not_bad : p ∉ W11a1_globalMinimal.badPrimes := by
            rw [W11a1_globalMinimal_badPrimes, Finset.mem_singleton]
            exact hp11
          rcases Nat.eq_or_lt_of_le hk with hk1 | hk2
          · rw [← hk1, pow_one]
            rw [W11a1_dirichlet.coeff_good_prime p hp_not_bad]
            exact_mod_cast h_prime p hp11
          · have hk2' : 2 ≤ k := hk2
            have hpk1_lt : p ^ (k - 1) < m := by
              rw [hma]
              exact Nat.pow_lt_pow_right hp.one_lt (by omega)
            have hpk2_lt : p ^ (k - 2) < m := by
              rw [hma]
              exact Nat.pow_lt_pow_right hp.one_lt (by omega)
            have hp_lt : p < m := by
              have hk1' : 1 < k := by omega
              rw [hma]
              calc p = p ^ 1 := (pow_one p).symm
                _ < p ^ k := Nat.pow_lt_pow_right hp.one_lt hk1'
            have h1 := ih p hp_lt
            have h2 := ih (p ^ (k - 1)) hpk1_lt
            have h3 := ih (p ^ (k - 2)) hpk2_lt
            rw [W11a1_dirichlet.coeff_good_prime_power p hp_not_bad k hk2']
            have hc := h_rec p hp11 k hk2'
            have hc_c : (c11 (p ^ k) : ℂ) =
                (c11 p : ℂ) * (c11 (p ^ (k - 1)) : ℂ) - (p : ℂ) * (c11 (p ^ (k - 2)) : ℂ) := by
              exact_mod_cast hc
            rw [hc_c, h1, h2, h3]
      · have hb_gt1 : 1 < b := by omega
        have ha_lt : a < m := by
          rw [← hab]
          exact lt_mul_of_one_lt_right ha_pos hb_gt1
        have hb_lt : b < m := by
          rw [← hab]
          exact lt_mul_of_one_lt_left hb_pos ha_gt1
        rw [← hab]
        have hc_mul : (c11 (a * b) : ℂ) = (c11 a : ℂ) * (c11 b : ℂ) := by
          exact_mod_cast h_mult a b hcop
        rw [hc_mul, W11a1_dirichlet.coeff_mul_coprime a b hcop, ih a ha_lt, ih b hb_lt]

end Imscribing.Millennium.TrilatticeBSD
