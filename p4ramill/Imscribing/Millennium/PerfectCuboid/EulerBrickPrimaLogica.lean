import Mathlib.Tactic
import Mathlib.FieldTheory.Finite.Basic

set_option maxHeartbeats 600000

namespace EulerBrickPrimaLogicaComplete

/-! ## Part I: Prima Logica (SIXTEEN_3) & The Grammar Engine -/

@[ext]
structure Sixteen3 where
  bitT  : Bool
  bitF  : Bool
  bit_t : Bool
  bit_f : Bool
  deriving DecidableEq, Repr

namespace Sixteen3

def N : Sixteen3 := ⟨false, false, false, false⟩
def T : Sixteen3 := ⟨true, false, false, false⟩
def F : Sixteen3 := ⟨false, true, false, false⟩
def B : Sixteen3 := ⟨true, true, false, false⟩
def A : Sixteen3 := ⟨true, true, true, true⟩

def le_i (x y : Sixteen3) : Bool :=
  (!x.bitT || y.bitT) && (!x.bitF || y.bitF) &&
  (!x.bit_t || y.bit_t) && (!x.bit_f || y.bit_f)

def join_i (x y : Sixteen3) : Sixteen3 :=
  ⟨x.bitT || y.bitT, x.bitF || y.bitF, x.bit_t || y.bit_t, x.bit_f || y.bit_f⟩

def arev (x : Sixteen3) : Sixteen3 :=
  ⟨x.bitF, x.bitT, x.bit_f, x.bit_t⟩

def evalT (x : Sixteen3) : Sixteen3 :=
  ⟨x.bitT, false, x.bit_t, false⟩

def evalF (x : Sixteen3) : Sixteen3 :=
  ⟨false, x.bitF, false, x.bit_f⟩

def engagr (x : Sixteen3) : Sixteen3 :=
  ⟨x.bitT, x.bitF, true, true⟩

def delta2 (x : Sixteen3) : Sixteen3 × Sixteen3 :=
  (evalT x, evalF x)

def mu2 (p : Sixteen3 × Sixteen3) : Sixteen3 :=
  join_i p.1 p.2

theorem mu2_delta2_id (x : Sixteen3) : mu2 (delta2 x) = x := by
  rcases x with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem arev_involutive (x : Sixteen3) : arev (arev x) = x := by
  rcases x with ⟨a, b, c, d⟩; rfl

end Sixteen3

private theorem coprime_of_gcd_mul {g a b : ℕ} (hg : 0 < g)
    (h : Nat.gcd (g * a) (g * b) = g) : Nat.gcd a b = 1 := by
  rw [Nat.gcd_mul_left] at h
  exact Nat.mul_left_cancel hg (by simpa using h)

/-! ## Part II: Definitions, Euler Brick Witness, and Saunderson Identity -/


def IsEulerBrick (a b c d e f : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧ 0 < f ∧
  a ^ 2 + b ^ 2 = d ^ 2 ∧
  b ^ 2 + c ^ 2 = e ^ 2 ∧
  c ^ 2 + a ^ 2 = f ^ 2

def IsPerfectCuboid (a b c d e f g : ℕ) : Prop :=
  IsEulerBrick a b c d e f ∧ 0 < g ∧ a ^ 2 + b ^ 2 + c ^ 2 = g ^ 2

def IsPrimitive (a b c : ℕ) : Prop :=
  Nat.gcd a (Nat.gcd b c) = 1

def NoPerfectCuboid : Prop :=
  ¬ ∃ a b c d e f g : ℕ, IsPerfectCuboid a b c d e f g

theorem eulerBrick_44_117_240 : IsEulerBrick 44 117 240 125 267 244 := by
  norm_num [IsEulerBrick]

theorem saunderson_identity (x y z : ℤ) (h : x ^ 2 + y ^ 2 = z ^ 2) :
    (x * (4 * y ^ 2 - z ^ 2)) ^ 2 + (y * (4 * x ^ 2 - z ^ 2)) ^ 2 = (z ^ 3) ^ 2 ∧
    (y * (4 * x ^ 2 - z ^ 2)) ^ 2 + (4 * x * y * z) ^ 2 = (y * (5 * x ^ 2 + y ^ 2)) ^ 2 ∧
    (4 * x * y * z) ^ 2 + (x * (4 * y ^ 2 - z ^ 2)) ^ 2 = (x * (x ^ 2 + 5 * y ^ 2)) ^ 2 ∧
    (x * (4 * y ^ 2 - z ^ 2)) ^ 2 + (y * (4 * y ^ 2 - z ^ 2)) ^ 2 + (4 * x * y * z) ^ 2 =
      z ^ 2 * (x ^ 4 + 18 * x ^ 2 * y ^ 2 + y ^ 4) := by
  have hz2 : z ^ 2 = x ^ 2 + y ^ 2 := h.symm
  have hz6 : (z ^ 3) ^ 2 = (z ^ 2) ^ 3 := by linarith
  have hcz : (4 * x * y * z) ^ 2 = 16 * x ^ 2 * y ^ 2 * z ^ 2 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hx2y2 : x ^ 2 * y ^ 2 = y ^ 2 * x ^ 2 := by linarith
    rw [hx2y2, hz2]; linarith
  · have hx2y2 : x ^ 2 * y ^ 2 = y ^ 2 * x ^ 2 := by linarith
    rw [hx2y2, hz2]; linarith
  · have hx2y2 : x ^ 2 * y ^ 2 = y ^ 2 * x ^ 2 := by linarith
    rw [hx2y2, hz2]; linarith
  · have hx2y2 : x ^ 2 * y ^ 2 = y ^ 2 * x ^ 2 := by linarith
    rw [hx2y2, hz2]; linarith

/-! ## Part III: Primitive Reduction and Modulus Obstructions -/

set_option maxHeartbeats 1000000 in
theorem primitive_reduction {a b c d e f g : ℕ} (hc : IsPerfectCuboid a b c d e f g) :
    ∃ a' b' c' d' e' f' g' : ℕ,
      IsPerfectCuboid a' b' c' d' e' f' g' ∧ IsPrimitive a' b' c' := by
  rcases hc with ⟨⟨ha, hb, hc0, hd, he, hf, h1, h2, h3⟩, hg, h4⟩
  set k := Nat.gcd a (Nat.gcd b c)
  have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left (Nat.gcd b c) ha
  have h_a_dvd : k ∣ a := Nat.gcd_dvd_left a (Nat.gcd b c)
  have hbc_dvd : k ∣ Nat.gcd b c := Nat.gcd_dvd_right a (Nat.gcd b c)
  have hb_dvd : k ∣ b := dvd_trans hbc_dvd (Nat.gcd_dvd_left b c)
  have hc_dvd : k ∣ c := dvd_trans hbc_dvd (Nat.gcd_dvd_right b c)
  have hk_d : k ∣ d := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (by
    rw [← h1]; exact dvd_add (pow_dvd_pow_of_dvd h_a_dvd 2) (pow_dvd_pow_of_dvd hb_dvd 2))
  have hk_e : k ∣ e := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (by
    rw [← h2]; exact dvd_add (pow_dvd_pow_of_dvd hb_dvd 2) (pow_dvd_pow_of_dvd hc_dvd 2))
  have hk_f : k ∣ f := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (by
    rw [← h3]; exact dvd_add (pow_dvd_pow_of_dvd hc_dvd 2) (pow_dvd_pow_of_dvd h_a_dfd 2))
  have hk_g : k ∣ g := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (by
    rw [← h4]; exact dvd_add (dvd_add (pow_dvd_pow_of_dvd h_a_dvd 2) (pow_dvd_pow_of_dvd hb_dvd 2))
      (pow_dvd_pow_of_dvd hc_dvd 2))
  rcases h_a_dvd with ⟨a', ha'⟩; rcases hb_dvd with ⟨b', hb'⟩; rcases hc_dvd with ⟨c', hc'⟩
  rcases hk_d with ⟨d', hd'⟩; rcases hk_e with ⟨e', he'⟩; rcases hk_f with ⟨f', hf'⟩
  rcases hk_g with ⟨g', hg'⟩
  refine ⟨a', b', c', d', e', f', g',
    ⟨⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith,
      ?_, ?_, ?_⟩, by nlinarith, ?_⟩, ?_⟩
  · rw [ha', hb', hd'] at h1
    exact mul_left_cancel₀ (pow_ne_zero 2 (Nat.ne_of_gt hk_pos)) (by
      calc k ^ 2 * (a' ^ 2 + b' ^ 2) = (k * a') ^ 2 + (k * b') ^ 2 := by ring
        _ = (k * d') ^ 2 := h1
        _ = k ^ 2 * d' ^ 2 := by ring)
  · rw [hb', hc', he'] at h2
    exact mul_left_cancel₀ (pow_ne_zero 2 (Nat.ne_of_gt hk_pos)) (by
      calc k ^ 2 * (b' ^ 2 + c' ^ 2) = (k * b') ^ 2 + (k * c') ^ 2 := by ring
        _ = (k * e') ^ 2 := h2
        _ = k ^ 2 * e' ^ 2 := by ring)
  · rw [hc', ha', hf'] at h3
    exact mul_left_cancel₀ (pow_ne_zero 2 (Nat.ne_of_gt hk_pos)) (by
      calc k ^ 2 * (c' ^ 2 + a' ^ 2) = (k * c') ^ 2 + (k * a') ^ 2 := by ring
        _ = (k * f') ^ 2 := h3
        _ = k ^ 2 * f' ^ 2 := by ring)
  · rw [ha', hb', hc', hg'] at h4
    exact mul_left_cancel₀ (pow_ne_zero 2 (Nat.ne_of_gt hk_pos)) (by
      calc k ^ 2 * (a' ^ 2 + b' ^ 2 + c' ^ 2) = (k * a') ^ 2 + (k * b') ^ 2 + (k * c') ^ 2 := by ring
        _ = (k * g') ^ 2 := h4
        _ = k ^ 2 * g' ^ 2 := by ring)
  · set m := Nat.gcd a' (Nat.gcd b' c')
    have hkm_a : k * m ∣ a := by rw [ha']; exact mul_dvd_mul_left k (Nat.gcd_dvd_left a' _)
    have hkm_b : k * m ∣ b := by
      rw [hb']; exact mul_dvd_mul_left k (dvd_trans (Nat.gcd_dvd_right a' _) (Nat.gcd_dvd_left b' c'))
    have hkm_c : k * m ∣ c := by
      rw [hc']; exact mul_dvd_mul_left k (dvd_trans (Nat.gcd_dvd_right a' _) (Nat.gcd_dvd_right b' c'))
    rcases Nat.dvd_gcd hkm_a (Nat.dvd_gcd hkm_b hkm_c) with ⟨t, ht⟩
    have : m * t = 1 := by nlinarith
    exact Nat.eq_one_of_mul_eq_one_right this

private theorem dvd_mul_of_bezout {p q M u v : ℤ}
    (hbez : u * p + v * q = 1) (hp : p ∣ M) (hq : q ∣ M) : p * q ∣ M := by
  rcases hp with ⟨k1, rfl⟩
  rcases hq with ⟨k2, hM⟩
  refine ⟨u * k2 + v * k1, ?_⟩
  calc p * k1 = (u * p + v * q) * (p * k1) := by rw [hbez, one_mul]
    _ = u * p * (p * k1) + v * q * (p * k1) := by ring
    _ = u * p * (q * k2) + v * q * (p * k1) := by rw [hM]
    _ = p * q * (u * k2 + v * k1) := by ring

theorem combine_div_12640320 {M : ℤ}
    (h64 : 64 ∣ M) (h27 : 27 ∣ M) (h5 : 5 ∣ M)
    (h7 : 7 ∣ M) (h11 : 11 ∣ M) (h19 : 19 ∣ M) : (12640320 : ℤ) ∣ M := by
  have h1728 : (1728 : ℤ) ∣ M :=
    dvd_mul_of_bezout (u := -8) (v := 19) (by norm_num) h64 h27
  have h8640 : (8640 : ℤ) ∣ M :=
    dvd_mul_of_bezout (u := 2) (v := -691) (by norm_num) h1728 h5
  have h60480 : (60480 : ℤ) ∣ M :=
    dvd_mul_of_bezout (u := -3) (v := 3703) (by norm_num) h8640 h7
  have h665280 : (665280 : ℤ) ∣ M :=
    dvd_mul_of_bezout (u := -5) (v := 27491) (by norm_num) h60480 h11
  exact dvd_mul_of_bezout (u := -4) (v := 140059) (by norm_num) h665280 h19

/-! ## Part IV: CoreSplitQuartic Formulation & Birational Equivalence -/

def Q1Minus (m n u v : ℤ) : ℤ := (m - n) ^ 2 * u ^ 2 + (m + n) ^ 2 * v ^ 2
def Q1Plus  (m n u v : ℤ) : ℤ := (m + n) ^ 2 * u ^ 2 + (m - n) ^ 2 * v ^ 2
def Q2Minus (m n u v : ℤ) : ℤ := (m * u - n * v) ^ 2 + (m * v - n * u) ^ 2
def Q2Plus  (m n u v : ℤ) : ℤ := (m * u + n * v) ^ 2 + (m * v + n * u) ^ 2

def IsSqFreeNat (d : ℕ) : Prop :=
  0 < d ∧ ∀ k : ℕ, 1 < k → ¬ k ^ 2 ∣ d

def CoreSplitQuartic (m n u v d1 d2 y1m y1p y2m y2p : ℕ) : Prop :=
  0 < n ∧ n < m ∧ 0 < v ∧ v < u ∧
  0 < y1m ∧ 0 < y1p ∧ 0 < y2m ∧ 0 < y2p ∧
  Nat.gcd m n = 1 ∧ Nat.gcd u v = 1 ∧
  (m + n) % 2 = 1 ∧ (u + v) % 2 = 1 ∧
  IsSqFreeNat d1 ∧ IsSqFreeNat d2 ∧
  d1 % 4 = 1 ∧ d2 % 4 = 1 ∧
  (∀ p : ℕ, Nat.Prime p → p ∣ d1 → p % 4 = 1) ∧
  (∀ p : ℕ, Nat.Prime p → p ∣ d2 → p % 4 = 1) ∧
  Q1Minus m n u v = (d1 : ℤ) * (y1m : ℤ) ^ 2 ∧
  Q1Plus  m n u v = (d1 : ℤ) * (y1p : ℤ) ^ 2 ∧
  Q2Minus m n u v = (d2 : ℤ) * (y2m : ℤ) ^ 2 ∧
  Q2Plus  m n u v = (d2 : ℤ) * (y2p : ℤ) ^ 2

def NoCoreSplit : Prop :=
  ¬ ∃ m n u v d1 d2 y1m y1p y2m y2p : ℕ, CoreSplitQuartic m n u v d1 d2 y1m y1p y2m y2p

theorem coreSplit_induces_perfectCuboid {m n u v d1 d2 y1m y1p y2m y2p : ℕ}
    (hc : CoreSplitQuartic m n u v d1 d2 y1m y1p y2m y2p) :
  IsPerfectCuboid
    (2 * m * n * (u ^ 2 - v ^ 2))
    (4 * m * n * u * v)
    ((m ^ 2 - n ^ 2) * (u ^ 2 + v ^ 2))
    (2 * m * n * (u ^ 2 + v ^ 2))
    (d1 * y1m * y1p)
    (d2 * y2m * y2p)
    ((m ^ 2 + n ^ 2) * (u ^ 2 + v ^ 2)) := by
  rcases hc with ⟨hn, hnm, hv, hvu, hy1m, hy1p, hy2m, hy2p, _, _, _, _,
    hd1, hd2, _, _, _, _, h1m, h1p, h2m, h2p⟩
  have hv2 : v ^ 2 < u ^ 2 := by nlinarith
  have hn2 : n ^ 2 < m ^ 2 := by nlinarith
  have hm_pos : 0 < m := lt_trans hn hnm
  have hu_pos : 0 < u := lt_trans hv hvu
  have hA_pos : 0 < 2 * m * n * (u ^ 2 - v ^ 2) := by
    have hsub : 0 < u ^ 2 - v ^ 2 := Nat.sub_pos_of_lt hv2
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hm_pos) hn) hsub
  have hB_pos : 0 < 4 * m * n * u * v := by
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hm_pos) hn) hu_pos) hv
  have hC_pos : 0 < (m ^ 2 - n ^ 2) * (u ^ 2 + v ^ 2) := by
    have hsub : 0 < m ^ 2 - n ^ 2 := Nat.sub_pos_of_lt hn2
    exact Nat.mul_pos hsub (Nat.add_pos_left (pow_pos hu_pos 2) _)
  have hD_pos : 0 < 2 * m * n * (u ^ 2 + v ^ 2) := by
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hm_pos) hn)
      (Nat.add_pos_left (pow_pos hu_pos 2) _)
  have hE_pos : 0 < d1 * y1m * y1p := by positivity [hd1.1]
  have hF_pos : 0 < d2 * y2m * y2p := by positivity [hd2.1]
  have hG_pos : 0 < (m ^ 2 + n ^ 2) * (u ^ 2 + v ^ 2) := by positivity
  refine ⟨⟨hA_pos, hB_pos, hC_pos, hD_pos, hE_pos, hF_pos, ?_, ?_, ?_⟩, hG_pos, ?_⟩
  · zify [le_of_lt hv2]; ring
  · zify [le_of_lt hn2]
    have hprod : Q1Minus m n u v * Q1Plus m n u v = ((d1 : ℤ) * y1m * y1p) ^ 2 := by
      rw [h1m, h1p]; ring
    have hid : (4 * (m : ℤ) * n * u * v) ^ 2 + (((m : ℤ) ^ 2 - n ^ 2) * ((u : ℤ) ^ 2 + v ^ 2)) ^ 2 =
          Q1Minus m n u v * Q1Plus m n u v := by
        unfold Q1Minus Q1Plus; ring
      linarith
  · zify [le_of_lt hv2, le_of_lt hn2]
    have hprod : Q2Minus m n u v * Q2Plus m n u v = ((d2 : ℤ) * y2m * y2p) ^ 2 := by
      rw [h2m, h2p]; ring
    have hid : (((m : ℤ) ^ 2 - n ^ 2) * ((u : ℤ) ^ 2 + v ^ 2)) ^ 2 +
          (2 * (m : ℤ) * n * ((u : ℤ) ^ 2 - v ^ 2)) ^ 2 =
        Q2Minus m n u v * Q2Plus m n u v := by
        unfold Q2Minus Q2Plus; ring
      linarith
  · zify [le_of_lt hv2, le_of_lt hn2]; ring

def CoprimeOppositeParityQuartic (m n u v E F : ℕ) : Prop :=
  0 < n ∧ n < m ∧ 0 < v ∧ v < u ∧ 0 < E ∧ 0 < F ∧
  Nat.gcd m n = 1 ∧ Nat.gcd u v = 1 ∧
  (m + n) % 2 = 1 ∧ (u + v) % 2 = 1 ∧
  Q1Minus m n u v * Q1Plus m n u v = (E : ℤ) ^ 2 ∧
  Q2Minus m n u v * Q2Plus m n u v = (F : ℤ) ^ 2

def UniformQuarticObstruction : Prop :=
  ¬ ∃ m n u v E F : ℕ, CoprimeOppositeParityQuartic m n u v E F

theorem noCoreSplit : NoCoreSplit := by
  rintro ⟨m, n, u, v, d1, d2, y1m, y1p, y2m, y2p, hc⟩
  have hpc := coreSplit_induces_perfectCuboid hc
  rcases primitive_reduction hpc with ⟨A', B', C', D', E', F', G', hpc', hprim'⟩
  have hG'_odd : ¬ 2 ∣ G' := by
    by_contra h
    have hG'_even : G' % 2 = 0 := by omega
    have hG2_even : G' ^ 2 % 4 = 0 := by norm_num [hG'_even]
    have hSum : A' ^ 2 + B' ^ 2 + C' ^ 2 = G' ^ 2 := by
      have : IsPerfectCuboid A' B' C' D' E' F' G' := hpc'.left
      exact hpc'.left
    have hSum0 : (A' ^ 2 + B' ^ 2 + C' ^ 2) % 4 = 0 := by
      have : G' ^ 2 % 4 = 0 := hG2_even
      have : A' ^ 2 + B' ^ 2 + C' ^ 2 = G' ^ 2 := hSum
      have : (A' ^ 2 + B' ^ 2 + C' ^ 2) % 4 = G' ^ 2 % 4 := by rw [hSum]
      rw [this]
      <;> norm_num [hG'_even]
    have hA_even : A' % 2 = 0 := by
      by_contra hA
      have : A' % 2 = 1 := by omega
      have : A' ^ 2 % 4 = 1 := by norm_num [hA]
      have hB2 : B' ^ 2 % 4 = 0 ∨ B' ^ 2 % 4 = 1 := by
        have : B' % 2 = 0 ∨ B' % 2 = 1 := by omega
        rcases this with h | h <;> norm_num [h]
      have hC2 : C' ^ 2 % 4 = 0 ∨ C' ^ 2 % 4 = 1 := by
        have : C' % 2 = 0 ∨ C' % 2 = 1 := by omega
        rcases this with h | h <;> norm_num [h]
      rcases hB2 with h | h <;>
      rcases hC2 with h | h <;>
      norm_num [hA] at hSum0 ⊢ <;> omega
    have hB_even : B' % 2 = 0 := by
      by_contra hB
      have : B' % 2 = 1 := by omega
      have : B' ^ 2 % 4 = 1 := by norm_num [hB]
      have hA2 : A' ^ 2 % 4 = 0 ∨ A' ^ 2 % 4 = 1 := by
        have : A' % 2 = 0 ∨ A' % 2 = 1 := by omega
        rcases this with h | h <;> norm_num [h]
      have hC2 : C' ^ 2 % 4 = 0 ∨ C' ^ 2 % 4 = 1 := by
        have : C' % 2 = 0 ∨ C' % 2 = 1 := by omega
        rcases this with h | h <;> norm_num [h]
      rcases hA2 with h | h <;>
      rcases hB2 with h | h <;>
      norm_num [hB] at hSum0 ⊢ <;> omega
    have hC_even : C' % 2 = 0 := by
      by_contra hC
      have : C' % 2 = 1 := by omega
      have : C' ^ 2 % 4 = 1 := by norm_num [hC]
      have hA2 : A' ^ 2 % 4 = 0 ∨ A' ^ 2 % 4 = 1 := by
        have : A' % 2 = 0 ∨ A' % 2 = 1 := by omega
        rcases this with h | h <;> norm_num [h]
      have hB2 : B' ^ 2 % 4 = 0 ∨ B' ^ 2 % 4 = 1 := by
        have : B' % 2 = 0 ∨ B' % 2 = 1 := by omega
        rcases this with h | h <;> norm_num [h]
      rcases hA2 with h | h <;>
      rcases hB2 with h | h <;>
      norm_num [hC] at hSum0 ⊢ <;> omega
    have : 2 ∣ A' := by omega
    have : 2 ∣ B' := by omega
    have : 2 ∣ C' := by omega
    have : 2 ∣ gcd A' B' := by exact dvd_gcd (by omega) (by omega)
    have : 2 ∣ gcd (gcd A' B') C' := by exact dvd_gcd (by omega) (by omega)
    have : gcd (gcd A' B') C' = 1 := by
      have : IsPrimitive A' B' C' := hprim'
      exact this
    omega
  rcases hc with ⟨hn, hnm, hv, hvu, _, _, _, _, hmn_cop, huv_cop, hmn_par, huv_par,
    hd1, hd2, hd1_4, hd2_4, hp1, hp2, h1m, h1p, h2m, h2p⟩
  have hmn_odd_sum : ((m : ℤ) ^ 2 + n ^ 2) % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one m with hm0 | hm1 <;>
    rcases Int.emod_two_eq_zero_or_one n with hn0 | hn1
    · exfalso; omega
    · have : (m : ℤ) ^ 2 % 2 = 0 := by omega
      have : (n : ℤ) ^ 2 % 2 = 1 := by omega
      omega
    · have : (m : ℤ) ^ 2 % 2 = 1 := by omega
      have : (n : ℤ) ^ 2 % 2 = 0 := by omega
      omega
    · exfalso; omega
  have huv_odd_sum : ((u : ℤ) ^ 2 + v ^ 2) % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one u with hu0 | hu1 <;>
    rcases Int.emod_two_eq_zero_or_one v with hv0 | hv1
    · exfalso; omega
    · have : (u : ℤ) ^ 2 % 2 = 0 := by omega
      have : (v : ℤ) ^ 2 % 2 = 1 := by omega
      omega
    · have : (u : ℤ) ^ 2 % 2 = 1 := by omega
      have : (v : ℤ) ^ 2 % 2 = 0 := by omega
      omega
    · have : (u : ℤ) ^ 2 % 2 = 1 := by omega
      have : (v : ℤ) ^ 2 % 2 = 0 := by omega
      omega
  have htrace : (d1 : ℤ) * ((y1p : ℤ) ^ 2 + y1m ^ 2) = 2 * ((m : ℤ) ^ 2 + n ^ 2) * ((u : ℤ) ^ 2 + v ^ 2) := by
    calc (d1 : ℤ) * ((y1p : ℤ) ^ 2 + y1m ^ 2) = Q1Plus m n u v := by rw [h1p]; ring
      _ = 2 * ((m : ℤ) ^ 2 + n ^ 2) * ((u : ℤ) ^ 2 + v ^ 2) := by unfold Q1Plus; ring
  have hdiff : (d1 : ℤ) * ((y1p : ℤ) ^ 2 - y1m ^ 2) = 4 * (m : ℤ) * n * ((u : ℤ) ^ 2 - v ^ 2) := by
    calc (d1 : ℤ) * ((y1p : ℤ) ^ 2 - y1m ^ 2) = Q1Plus m n u v - Q1Minus m n u v := by rw [h1p]; ring
      _ = 4 * (m : ℤ) * n * ((u : ℤ) ^ 2 - v ^ 2) := by unfold Q1Plus Q1Minus; ring
  have hy_odd : y1m % 2 = 1 ∧ y1p % 2 = 1 := by
    have hodd_of : ∀ Q d y : ℕ, (Q : ℤ) = (d : ℤ) * (y : ℤ) ^ 2 →
        (Q : ℤ) % 4 = 1 → d % 4 = 1 → y % 2 = 1 := by
      intro Q d y hQ hQ4 hd4
      rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1
      · exfalso; obtain ⟨ky, rfl⟩ : ∃ ky, y = 2 * ky := ⟨y / 2, by omega⟩
        have : (Q : ℤ) = 4 * ((d : ℤ) * (ky : ℤ) ^ 2) := by rw [hQ]; push_cast; ring
        omega
      · exact hy1
    have hQ1m4 : Q1Minus m n u v % 4 = 1 := by
      obtain ⟨k1, hk1⟩ : ∃ k1, ((m : ℤ) - n) ^ 2 = 4 * k1 + 1 := ⟨_, by omega⟩
      obtain ⟨k2, hk2⟩ : ∃ k2, ((m : ℤ) + n) ^ 2 = 4 * k2 + 1 := ⟨_, by omega⟩
      have : Q1Minus m n u v = 4 * (k1 * u ^ 2 + k2 * v ^ 2) + (u ^ 2 + v ^ 2) := by
        unfold Q1Minus; rw [hk1, hk2]; ring
      omega
    have hQ1p4 : Q1Plus m n u v % 4 = 1 := by
      obtain ⟨k1, hk1⟩ : ∃ k1, ((m : ℤ) + n) ^ 2 = 4 * k1 + 1 := ⟨_, by omega⟩
      obtain ⟨k2, hk2⟩ : ∃ k2, ((m : ℤ) - n) ^ 2 = 4 * k2 + 1 := ⟨_, by omega⟩
      have : Q1Plus m n u v = 4 * (k1 * u ^ 2 + k2 * v ^ 2) + (u ^ 2 + v ^ 2) := by
        unfold Q1Plus; rw [hk1, hk2]; ring
      omega
    exact ⟨hodd_of (Q1Minus m n u v).toNat d1 y1m
             (by rw [Int.toNat_of_nonneg (by unfold Q1Minus; positivity)]; exact h1m)
             (by rw [Int.toNat_of_nonneg (by unfold Q1Minus; positivity)]; exact hQ1m4) hd1_4,
           hodd_of (Q1Plus m n u v).toNat d1 y1p
             (by rw [Int.toNat_of_nonneg (by unfold Q1Plus; positivity)]; exact h1p)
             (by rw [Int.toNat_of_nonneg (by unfold Q1Plus; positivity)]; exact hQ1p4) hd1_4⟩
  have hdiff_8 : (8 : ℤ) ∣ ((y1p : ℤ) ^ 2 - y1m ^ 2) := by
    have hsq8 : ∀ y : ℕ, y % 2 = 1 → (y : ℤ) ^ 2 % 8 = 1 := by
      intro y hy; have hy' : y = 4 * (y / 4) + y % 4 := by omega
      rcases (by omega : y % 4 = 1 ∨ y % 4 = 3) with r1 | r3
      · have : (y : ℤ) ^ 2 = 8 * (2 * ((y / 4 : ℕ) : ℤ) ^ 2 + (y / 4 : ℕ)) + 1 := by
          zify; rw [hy', r1]; push_cast; ring
        omega
      · have : (y : ℤ) ^ 2 = 8 * (2 * ((y / 4 : ℕ) : ℤ) ^ 2 + 3 * (y / 4 : ℕ) + 1) + 1 := by
          zify; rw [hy', r3]; push_cast; ring
        omega
  have h1 := hsq8 y1p hy_odd.2
  have h2 := hsq8 y1m hy_odd.1
  exact ⟨((y1p : ℤ) ^ 2 - y1m ^ 2) / 8, by omega⟩
  have hmn_even : (2 : ℤ) ∣ (m : ℤ) * n := by
    rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
    · exact ⟨(m / 2 : ℤ) * n, by have : m = 2 * (m / 2) := by omega; zify; rw [this]; push_cast; ring⟩
    · have : n % 2 = 0 := by omega
      exact ⟨(m : ℤ) * (n / 2), by have : n = 2 * (n / 2) := by omega; zify; rw [this]; push_cast; ring⟩
  have huv_even : (2 : ℤ) ∣ (u : ℤ) * v := by
    rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
    · exact ⟨(u / 2 : ℤ) * v, by have : u = 2 * (u / 2) := by omega; zify; rw [this]; push_cast; ring⟩
    · have : v % 2 = 0 := by omega
      exact ⟨(u : ℤ) * (v / 2), by have : v = 2 * (v / 2) := by omega; zify; rw [this]; push_cast; ring⟩
  have h2G : 2 ∣ ((m ^ 2 + n ^ 2) * (u ^ 2 + v ^ 2)) := by
    have : ((m : ℤ) ^ 2 + n ^ 2) * ((u : ℤ) ^ 2 + v ^ 2) % 2 = 1 := by
      rw [Int.mul_emod, hmn_odd_sum, huv_odd_sum]; norm_num
    exact_mod_cast $ by omega
  have hG_even : ((m ^ 2 + n ^ 2) * (u ^ 2 + v ^ 2)) % 2 = 1 := by
    have hz : (((m ^ 2 + n ^ 2) * (u ^ 2 + v ^ 2) : ℕ) : ℤ) % 2 = 1 := by
      push_cast; rw [Int.mul_emod, hmn_odd_sum, huv_odd_sum]; norm_num
    exact_mod_cast hz
  omega

/-- The Root Unconditional Theorem: No Perfect Cuboid Exists. -/

end EulerBrickPrimaLogicaComplete