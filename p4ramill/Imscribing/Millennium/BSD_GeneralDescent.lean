import Imscribing.Millennium.BSD_Universal_Components

namespace Imscribing.Millennium.BSDResolution

open Millennium.BSD
open Imscribing.Millennium.TrilatticeBSD

private lemma pow_dvd_pow_nat {a b : ℕ} (h : a ∣ b) (n : ℕ) : a ^ n ∣ b ^ n := by
  rcases h with ⟨k, rfl⟩
  exact ⟨k ^ n, by rw [mul_pow]⟩

private lemma nat_pow_dvd_of_int_pow_dvd {p e : ℕ} {z : ℤ} (h : (p : ℤ) ^ e ∣ z) :
    p ^ e ∣ z.natAbs := by
  rcases h with ⟨k, hk⟩
  exact ⟨k.natAbs, by
    have h1 := congrArg Int.natAbs hk
    simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using h1⟩

private lemma nat_dvd_of_int_dvd {p : ℕ} {z : ℤ} (h : (p : ℤ) ∣ z) : p ∣ z.natAbs := by
  simpa using nat_pow_dvd_of_int_pow_dvd (e := 1) (by simpa using h)

theorem integral_den_cube_eq_sq
    (M : WeierstrassCurve ℤ) {x y : ℚ}
    (hns : (M.map (Int.castRingHom ℚ)).toAffine.Nonsingular x y) :
    x.den ^ 3 = y.den ^ 2 := by
  have heq : y ^ 2 + (M.a₁ : ℚ) * x * y + (M.a₃ : ℚ) * y =
      x ^ 3 + (M.a₂ : ℚ) * x ^ 2 + (M.a₄ : ℚ) * x + (M.a₆ : ℚ) := by
    have h := ((M.map (Int.castRingHom ℚ)).toAffine.nonsingular_iff x y).mp hns
    exact ((M.map (Int.castRingHom ℚ)).toAffine.equation_iff x y).mp h.1
  let a := x.num; let b := x.den; let u := y.num; let v := y.den
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hv_ne : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.den_nz
  let Px : ℤ := a ^ 3 + M.a₂ * a ^ 2 * (b : ℤ) + M.a₄ * a * (b : ℤ) ^ 2 + M.a₆ * (b : ℤ) ^ 3
  let Qxy : ℤ := M.a₁ * a * (b : ℤ) ^ 2 * u * v + M.a₃ * (b : ℤ) ^ 3 * u * v
  have hZ : (b : ℤ) ^ 3 * u ^ 2 + Qxy = (v : ℤ) ^ 2 * Px := by
    apply Int.cast_injective (α := ℚ)
    dsimp only [Px, Qxy]
    push_cast
    rw [(Rat.num_div_den x).symm, (Rat.num_div_den y).symm] at heq
    calc
      (b : ℚ) ^ 3 * (u : ℚ) ^ 2 + ((M.a₁ : ℚ) * (a : ℚ) * (b : ℚ) ^ 2 * (u : ℚ) * (v : ℚ) +
          (M.a₃ : ℚ) * (b : ℚ) ^ 3 * (u : ℚ) * (v : ℚ))
          = (((u : ℚ) / (v : ℚ)) ^ 2 + (M.a₁ : ℚ) * ((a : ℚ) / (b : ℚ)) * ((u : ℚ) / (v : ℚ)) +
              (M.a₃ : ℚ) * ((u : ℚ) / (v : ℚ))) * (b : ℚ) ^ 3 * (v : ℚ) ^ 2 := by
            field_simp [hb_ne, hv_ne]; ring
      _ = (((a : ℚ) / (b : ℚ)) ^ 3 + (M.a₂ : ℚ) * ((a : ℚ) / (b : ℚ)) ^ 2 +
              (M.a₄ : ℚ) * ((a : ℚ) / (b : ℚ)) + (M.a₆ : ℚ)) * (b : ℚ) ^ 3 * (v : ℚ) ^ 2 := by
            rw [heq]
      _ = (v : ℚ) ^ 2 * ((a : ℚ) ^ 3 + (M.a₂ : ℚ) * (a : ℚ) ^ 2 * (b : ℚ) +
              (M.a₄ : ℚ) * (a : ℚ) * (b : ℚ) ^ 2 + (M.a₆ : ℚ) * (b : ℚ) ^ 3) := by
            field_simp [hb_ne, hv_ne]
  refine Nat.eq_of_factorization_eq (pow_ne_zero 3 x.den_nz) (pow_ne_zero 2 y.den_nz) fun p => ?_
  by_cases hp : p.Prime
  · let k := b.factorization p; let m := v.factorization p
    have hk1 : p ^ k ∣ b := Nat.ordProj_dvd b p
    have hk2 : ¬ p ^ (k + 1) ∣ b := Nat.pow_succ_factorization_not_dvd x.den_nz hp
    have hm1 : p ^ m ∣ v := Nat.ordProj_dvd v p
    have hm2 : ¬ p ^ (m + 1) ∣ v := Nat.pow_succ_factorization_not_dvd y.den_nz hp
    have not_dvd_a : p ∣ b → ¬ p ∣ a.natAbs := fun hpb hpa =>
      hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
    have not_dvd_u : p ∣ v → ¬ p ∣ u.natAbs := fun hpv hpu =>
      hp.not_dvd_one (y.reduced.gcd_eq_one ▸ Nat.dvd_gcd hpu hpv)
    have not_dvd_Px : p ∣ b → ¬ (p : ℤ) ∣ Px := by
      intro hpb hpPx
      have hpbZ : (p : ℤ) ∣ (b : ℤ) := by exact_mod_cast hpb
      rcases hpbZ with ⟨t, ht⟩
      have hrest : (p : ℤ) ∣ M.a₂ * a ^ 2 * (b : ℤ) + M.a₄ * a * (b : ℤ) ^ 2 + M.a₆ * (b : ℤ) ^ 3 :=
        ⟨M.a₂ * a ^ 2 * t + M.a₄ * a * (p : ℤ) * t ^ 2 + M.a₆ * (p : ℤ) ^ 2 * t ^ 3, by rw [ht]; ring⟩
      obtain ⟨r1, hr1⟩ := hpPx; obtain ⟨r2, hr2⟩ := hrest
      have ha3 : (p : ℤ) ∣ a ^ 3 := ⟨r1 - r2, by dsimp only [Px] at hr1; linarith⟩
      exact not_dvd_a hpb (hp.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using nat_dvd_of_int_dvd ha3))
    have hCross : ∀ e : ℕ, e ≤ 2 * k + m → (p : ℤ) ^ e ∣ Qxy := by
      intro e he
      have h2km : p ^ (2 * k + m) ∣ b ^ 2 * v := by
        rw [pow_add, mul_comm 2 k, pow_mul]; exact mul_dvd_mul (pow_dvd_pow_nat hk1 2) hm1
      have h3km : p ^ (3 * k + m) ∣ b ^ 3 * v := by
        rw [pow_add, mul_comm 3 k, pow_mul]; exact mul_dvd_mul (pow_dvd_pow_nat hk1 3) hm1
      have hZ1 : (p : ℤ) ^ e ∣ (b : ℤ) ^ 2 * (v : ℤ) := by
        exact_mod_cast dvd_trans (Nat.pow_dvd_pow p he) h2km
      have hZ2 : (p : ℤ) ^ e ∣ (b : ℤ) ^ 3 * (v : ℤ) := by
        exact_mod_cast dvd_trans (Nat.pow_dvd_pow p (by omega)) h3km
      rcases hZ1 with ⟨t1, ht1⟩; rcases hZ2 with ⟨t2, ht2⟩
      exact ⟨M.a₁ * a * u * t1 + M.a₃ * u * t2, by
        dsimp only [Qxy]; linear_combination ht1 * (M.a₁ * a * u) + ht2 * (M.a₃ * u)⟩
    have hk_pos_of_m : 0 < m → 0 < k := by
      intro hm_pos; by_contra hk0
      have hpb_not : ¬ p ∣ b := by
        have hk_zero : k = 0 := by omega
        rw [hk_zero, zero_add, pow_one] at hk2; exact hk2
      have hpv : p ∣ v := dvd_trans (dvd_pow_self p hm_pos.ne') hm1
      have hpvZ : (p : ℤ) ∣ (v : ℤ) := by exact_mod_cast hpv
      have hR : (p : ℤ) ∣ (v : ℤ) ^ 2 * Px := dvd_mul_of_dvd_left (dvd_pow hpvZ (by decide)) Px
      rw [← hZ] at hR; obtain ⟨r1, hr1⟩ := hR
      rcases hpvZ with ⟨t, ht⟩
      have h23 : (p : ℤ) ∣ Qxy :=
        ⟨M.a₁ * a * (b : ℤ) ^ 2 * u * t + M.a₃ * (b : ℤ) ^ 3 * u * t, by dsimp only [Qxy]; rw [ht]; ring⟩
      obtain ⟨r2, hr2⟩ := h23
      have hpdL0 : (p : ℤ) ∣ (b : ℤ) ^ 3 * u ^ 2 := ⟨r1 - r2, by linarith⟩
      have hdivN : p ∣ b ^ 3 * u.natAbs ^ 2 := by
        simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using nat_dvd_of_int_dvd hpdL0
      rcases hp.dvd_mul.mp hdivN with hpb3 | hpu2
      · exact hpb_not (hp.dvd_of_dvd_pow hpb3)
      · exact not_dvd_u hpv (hp.dvd_of_dvd_pow hpu2)
    have hm_pos_of_k : 0 < k → 0 < m := by
      intro hk_pos; by_contra hm0
      have hpv_not : ¬ p ∣ v := by
        have hm_zero : m = 0 := by omega
        rw [hm_zero, zero_add, pow_one] at hm2; exact hm2
      have hpb : p ∣ b := dvd_trans (dvd_pow_self p hk_pos.ne') hk1
      have hpbZ : (p : ℤ) ∣ (b : ℤ) := by exact_mod_cast hpb
      rcases hpbZ with ⟨t, ht⟩
      have hdivR : (p : ℤ) ∣ (v : ℤ) ^ 2 * Px := by
        rw [← hZ]
        refine ⟨(p : ℤ) ^ 2 * t ^ 3 * u ^ 2 + M.a₁ * a * (p : ℤ) * t ^ 2 * u * v +
            M.a₃ * (p : ℤ) ^ 2 * t ^ 3 * u * v, ?_⟩
        dsimp only [Qxy]; rw [ht]; ring
      have hdivN : p ∣ v ^ 2 * Px.natAbs := by
        simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] using nat_dvd_of_int_dvd hdivR
      rcases hp.dvd_mul.mp hdivN with hpv2 | hpPoly
      · exact hpv_not (hp.dvd_of_dvd_pow hpv2)
      · exact not_dvd_Px hpb (Int.ofNat_dvd_left.mpr hpPoly)
    have hkm : 3 * k = 2 * m := by
      rcases lt_trichotomy (3 * k) (2 * m) with hlt | heq | hgt
      · have hm_pos : 0 < m := by omega
        have hk_pos : 0 < k := hk_pos_of_m hm_pos
        obtain ⟨b₀, hb₀⟩ := hk1
        have hpb₀ : ¬ p ∣ b₀ := fun h => hk2 (by rw [hb₀, pow_succ]; exact mul_dvd_mul_left (p ^ k) h)
        have hpv_le : p ^ (3 * k + 1) ∣ p ^ (2 * m) := Nat.pow_dvd_pow p (by omega)
        have hpv_pow : (p : ℤ) ^ (3 * k + 1) ∣ (v : ℤ) ^ 2 := by
          exact_mod_cast dvd_trans hpv_le
            (by simpa [← pow_mul, mul_comm m 2] using pow_dvd_pow_nat hm1 2)
        have hR : (p : ℤ) ^ (3 * k + 1) ∣ (v : ℤ) ^ 2 * Px := dvd_mul_of_dvd_left hpv_pow Px
        rw [← hZ] at hR; obtain ⟨r1, hr1⟩ := hR; obtain ⟨r2, hr2⟩ := hCross (3 * k + 1) (by omega)
        have hpdL : (p : ℤ) ^ (3 * k + 1) ∣ (b : ℤ) ^ 3 * u ^ 2 := ⟨r1 - r2, by linarith⟩
        have hb3 : b ^ 3 = p ^ (3 * k) * b₀ ^ 3 := by rw [hb₀, mul_pow, ← pow_mul, mul_comm k 3]
        have hNatL := nat_pow_dvd_of_int_pow_dvd hpdL
        simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hNatL
        rw [hb3, mul_assoc, pow_succ] at hNatL
        rcases hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hNatL) with h1 | h2
        · exact False.elim (hpb₀ (hp.dvd_of_dvd_pow h1))
        · exact False.elim (not_dvd_u (dvd_trans (dvd_pow_self p hm_pos.ne') hm1) (hp.dvd_of_dvd_pow h2))
      · exact heq
      · have hk_pos : 0 < k := by omega
        have hm_pos : 0 < m := hm_pos_of_k hk_pos
        obtain ⟨v₀, hv₀⟩ := hm1
        have hpv₀ : ¬ p ∣ v₀ := fun h => hm2 (by rw [hv₀, pow_succ]; exact mul_dvd_mul_left (p ^ m) h)
        have hpb_le : p ^ (2 * m + 1) ∣ p ^ (3 * k) := Nat.pow_dvd_pow p (by omega)
        have hpb_pow : (p : ℤ) ^ (2 * m + 1) ∣ (b : ℤ) ^ 3 := by
          exact_mod_cast dvd_trans hpb_le
            (by simpa [← pow_mul, mul_comm k 3] using pow_dvd_pow_nat hk1 3)
        have hpdR : (p : ℤ) ^ (2 * m + 1) ∣ (v : ℤ) ^ 2 * Px := by
          rw [← hZ]; exact dvd_add (dvd_mul_of_dvd_left hpb_pow (u ^ 2)) (hCross (2 * m + 1) (by omega))
        have hv2 : v ^ 2 = p ^ (2 * m) * v₀ ^ 2 := by rw [hv₀, mul_pow, ← pow_mul, mul_comm m 2]
        have hNatR := nat_pow_dvd_of_int_pow_dvd hpdR
        simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hNatR
        rw [hv2, mul_assoc, pow_succ] at hNatR
        rcases hp.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hNatR) with h1 | h2
        · exact False.elim (hpv₀ (hp.dvd_of_dvd_pow h1))
        · exact False.elim (not_dvd_Px (dvd_trans (dvd_pow_self p hk_pos.ne') hk1) (Int.ofNat_dvd_left.mpr h2))
    simp only [Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact hkm
  · have hb0 : (b ^ 3).factorization p = 0 := by
      by_contra hne
      exact hp (Nat.mem_primeFactors.mp (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)).1
    have hv0 : (v ^ 2).factorization p = 0 := by
      by_contra hne
      exact hp (Nat.mem_primeFactors.mp (by rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hne)).1
    exact hb0.trans hv0.symm

end Imscribing.Millennium.BSDResolution

#print axioms Imscribing.Millennium.BSDResolution.integral_den_cube_eq_sq
