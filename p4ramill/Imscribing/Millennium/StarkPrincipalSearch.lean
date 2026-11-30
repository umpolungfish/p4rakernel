/-
The principal-generator bound for the d = 2048 Stark class number.

Any generator of an ideal of norm at most 2045 can be multiplied by a power of
the fundamental unit epsilon so that its two real embeddings are bounded by
epsilon and 2045.  In the epsilon-basis this forces |b| ≤ 3 and |c| ≤ 8192,
hence |u| ≤ 16384 in the omega-basis.  This reduces principality of a reduced
form ideal to a finite search.
-/
import Mathlib
import Imscribing.Millennium.StarkClassNumberField
import Imscribing.Millennium.StarkClassNumberCertificate
import Imscribing.Millennium.StarkClassNumberLink

open scoped NumberField nonZeroDivisors
open Module Polynomial Real
open Imscribing.Millennium.StarkClassNumberField
open Imscribing.Millennium.StarkClassNumberCertificate
open Imscribing.Millennium.StarkClassNumberLink
open Imscribing.Millennium.ClinkStarkBridge

noncomputable section
namespace Imscribing.Millennium.StarkPrincipalSearch

set_option maxHeartbeats 800000

/-- Choose an integer power of a base `b > 1` landing in `[1, b)`. -/
lemma exists_int_zpow_mem {x b : ℝ} (hx : 0 < x) (hb : 1 < b) :
    ∃ n : ℤ, 1 ≤ x * b ^ n ∧ x * b ^ n < b := by
  let L : ℝ := Real.log b
  have hL : 0 < L := Real.log_pos hb
  let n : ℤ := Int.ceil (-Real.log x / L)
  have hnle : (-Real.log x / L) ≤ (n : ℝ) := Int.le_ceil _
  have hnlt : (n : ℝ) < (-Real.log x / L) + 1 := Int.ceil_lt_add_one _
  have hmul_le : (-Real.log x / L) * L ≤ (n : ℝ) * L :=
    mul_le_mul_of_nonneg_right hnle (le_of_lt hL)
  have hmul_lt : (n : ℝ) * L < (-Real.log x / L + 1) * L :=
    mul_lt_mul_of_pos_right hnlt hL
  have h0le : 0 ≤ Real.log x + (n : ℝ) * L := by
    have hdiv : (-Real.log x / L) * L = -Real.log x := by field_simp [ne_of_gt hL]
    dsimp [L] at hmul_le ⊢
    rw [hdiv] at hmul_le
    linarith
  have hltL : Real.log x + (n : ℝ) * L < L := by
    have hdiv : (-Real.log x / L + 1) * L = -Real.log x + L := by field_simp [ne_of_gt hL]
    dsimp [L] at hmul_lt ⊢
    rw [hdiv] at hmul_lt
    linarith
  refine ⟨n, ?_, ?_⟩
  · have hy : 0 < x * b ^ n := by positivity
    calc
      (1 : ℝ) = Real.exp 0 := by simp
      _ ≤ Real.exp (Real.log (x * b ^ n)) := Real.exp_le_exp.mpr (by
        rw [Real.log_mul (ne_of_gt hx) (ne_of_gt (by positivity : 0 < b ^ n))]
        rw [show b ^ n = b ^ (n : ℝ) by exact (Real.rpow_intCast b n).symm]
        rw [Real.log_rpow (by linarith : 0 < b)]
        dsimp [L] at h0le ⊢
        linarith)
      _ = x * b ^ n := Real.exp_log hy
  · have hy : 0 < x * b ^ n := by positivity
    calc
      x * b ^ n = Real.exp (Real.log (x * b ^ n)) := (Real.exp_log hy).symm
      _ < Real.exp (Real.log b) := Real.exp_lt_exp.mpr (by
        rw [Real.log_mul (ne_of_gt hx) (ne_of_gt (by positivity : 0 < b ^ n))]
        rw [show b ^ n = b ^ (n : ℝ) by exact (Real.rpow_intCast b n).symm]
        rw [Real.log_rpow (by linarith : 0 < b)]
        dsimp [L] at hltL ⊢
        linarith)
      _ = b := Real.exp_log (by linarith : 0 < b)

lemma sqrtD_gt : 2040 < Real.sqrt (4190205 : ℝ) := by
  rw [Real.lt_sqrt] <;> norm_num

lemma sqrtD_lt : Real.sqrt (4190205 : ℝ) < 2047 := by
  rw [Real.sqrt_lt] <;> norm_num

lemma epsilonReal_gt_one : 1 < epsilonReal 2048 := by
  unfold epsilonReal
  nlinarith [sqrtD_gt]

lemma epsilonReal_lt : epsilonReal 2048 < 2047 := by
  unfold epsilonReal
  nlinarith [sqrtD_lt]

lemma epsilonConj_pos : 0 < epsilonConjReal 2048 := by
  unfold epsilonConjReal
  nlinarith [sqrtD_lt]

lemma epsilon_sub_conj : epsilonReal 2048 - epsilonConjReal 2048 = Real.sqrt (4190205 : ℝ) := by
  unfold epsilonReal epsilonConjReal
  ring

lemma epsilon_add_conj : epsilonReal 2048 + epsilonConjReal 2048 = 2047 := by
  unfold epsilonReal epsilonConjReal
  ring

lemma norm_omegaOCoords_int (u v : ℤ) :
    Algebra.norm ℤ (omegaOCoords u v) = u ^ 2 + u * v - 1047551 * v ^ 2 := by
  have hq : ((Algebra.norm ℤ (omegaOCoords u v) : ℤ) : ℚ) =
      Algebra.norm ℚ (omegaCoords u v) := Algebra.coe_norm_int _
  rw [norm_omegaCoords] at hq
  norm_num at hq
  exact_mod_cast hq

/-- Multiplying by epsilon⁻¹ = 1024 − ω sends (u,v) to (1024u − Dv, 1023v − u). -/
lemma mul_epsilon_inv_coords (u v : ℤ) :
    omegaOCoords u v * omegaOCoords 1024 (-1) =
      omegaOCoords (1024 * u - 1047551 * v) (1023 * v - u) := by
  rw [omegaOCoords_mul]
  apply Subtype.ext
  simp [omegaOCoords, omegaCoords]
  ring

/-- The positive quadrant estimate: 0 < 1023v − u < v. -/
lemma descent_pos_ineq (u v : ℤ) (hu : 0 < u) (hv : 46 ≤ v)
    (hnorm : (u ^ 2 + u * v - 1047551 * v ^ 2).natAbs ≤ 2045) :
    0 < 1023 * v - u ∧ 1023 * v - u < v := by
  have hroot_upper : Real.sqrt (4190205 : ℝ) < 2047 := by
    rw [Real.sqrt_lt] <;> norm_num
  have hroot_lower : 2046 < Real.sqrt (4190205 : ℝ) := by
    rw [Real.lt_sqrt] <;> norm_num
  have hbZ : ((u ^ 2 + u * v - 1047551 * v ^ 2).natAbs : ℤ) ≤ 2045 := by exact_mod_cast hnorm
  have hbabs : |(u ^ 2 + u * v - 1047551 * v ^ 2 : ℤ)| ≤ 2045 := by
    simpa [Int.natCast_natAbs] using hbZ
  have hnormAbs : (u ^ 2 + u * v - 1047551 * v ^ 2 : ℝ) ≤ 2045 := by exact_mod_cast (le_abs_self _).trans hbabs
  have hnormNeg : (-2045 : ℝ) ≤ (u ^ 2 + u * v - 1047551 * v ^ 2 : ℝ) := by
    have h := (abs_le.mp hbabs).1
    exact_mod_cast h
  have huR : (u : ℝ) > 0 := by exact_mod_cast hu
  have hvR : (v : ℝ) > 0 := by exact_mod_cast (show 0 < v by omega)
  have hv46 : (46 : ℝ) ≤ v := by exact_mod_cast hv
  have hdisc : (2 * (u : ℝ) + v) ^ 2 = (4190205 : ℝ) * v ^ 2 +
      4 * (u ^ 2 + u * v - 1047551 * v ^ 2 : ℝ) := by ring_nf
  have hupper : (2 * (u : ℝ) + v) ^ 2 < (2047 * (v : ℝ)) ^ 2 := by
    rw [hdisc]
    nlinarith [sq_pos_of_pos hvR, sq_nonneg ((v : ℝ) - 46), hnormAbs]
  have hupper' : 2 * (u : ℝ) + v < 2047 * v := by
    have hpos : 0 < 2 * (u : ℝ) + v := by positivity
    have hpos2 : 0 < 2047 * (v : ℝ) := by positivity
    nlinarith [sq_lt_sq.mp hupper]
  have hlower : (2046 * (v : ℝ)) ^ 2 < (2 * (u : ℝ) + v) ^ 2 := by
    rw [hdisc]
    nlinarith [sq_pos_of_pos hvR, sq_nonneg ((v : ℝ) - 2), hnormNeg]
  have hlower' : 2046 * v < 2 * (u : ℝ) + v := by
    have hpos : 0 < 2 * (u : ℝ) + v := by positivity
    have hpos2 : 0 < 2046 * (v : ℝ) := by positivity
    nlinarith [sq_lt_sq.mp hlower]
  constructor
  · have huInt : u < 1023 * v := by
      have : (u : ℝ) < 1023 * v := by nlinarith
      exact_mod_cast this
    omega
  · have huInt : 1022 * v < u := by
      have : (u : ℝ) > 1022 * v := by nlinarith
      exact_mod_cast this
    omega

/-- One descent step: when u and v have the same sign and |v| ≥ 4, multiplying by ε⁻¹
    strictly decreases |v| while preserving the norm. -/
lemma descent_step (u v : ℤ) (hnz : u ^ 2 + u * v - 1047551 * v ^ 2 ≠ 0)
    (hbound : (u ^ 2 + u * v - 1047551 * v ^ 2).natAbs ≤ 2045)
    (hSame : 0 < u * v) (hv : 46 ≤ |v|) :
    ∃ u' v' : ℤ, |v'| < |v| ∧
      omegaOCoords u v * omegaOCoords 1024 (-1) = omegaOCoords u' v' ∧
      (u' ^ 2 + u' * v' - 1047551 * v' ^ 2).natAbs ≤ 2045 := by
  let u' : ℤ := 1024 * u - 1047551 * v
  let v' : ℤ := 1023 * v - u
  refine ⟨u', v', ?_, ?_, ?_⟩
  · have hsign : (0 < u ∧ 0 < v) ∨ (u < 0 ∧ v < 0) := mul_pos_iff.mp hSame
    rcases hsign with ⟨hu, hvpos⟩ | ⟨hu, hvneg⟩
    · have hineq := descent_pos_ineq u v hu (by simpa [abs_of_pos hvpos] using hv) hbound
      rw [abs_of_pos hvpos]
      rw [show v' = 1023 * v - u by rfl]
      rw [abs_of_pos hineq.1]
      exact hineq.2
    · have hU : 0 < -u := by omega
      have hV : 0 < -v := by omega
      have hV46 : 46 ≤ -v := by simpa [abs_of_neg hvneg] using hv
      have hquad : (-u) ^ 2 + (-u) * (-v) - 1047551 * (-v) ^ 2 =
          u ^ 2 + u * v - 1047551 * v ^ 2 := by ring
      have hbound' : ((-u) ^ 2 + (-u) * (-v) - 1047551 * (-v) ^ 2).natAbs ≤ 2045 := by
        rw [hquad]; exact hbound
      have hineq := descent_pos_ineq (-u) (-v) hU hV46 hbound'
      rw [abs_of_neg hvneg]
      rw [show v' = 1023 * v - u by rfl]
      have hv'neg : 1023 * v - u < 0 := by
        have : 1023 * (-v) - (-u) > 0 := hineq.1
        omega
      rw [abs_of_neg hv'neg]
      omega
  · exact mul_epsilon_inv_coords u v
  · rw [← norm_omegaOCoords_int u' v']
    have hnormUnit : Algebra.norm ℤ (omegaOCoords 1024 (-1)) = 1 := by
      rw [norm_omegaOCoords_int]
      norm_num
    have hmul := congrArg (fun z : 𝓞 F => Algebra.norm ℤ z) (mul_epsilon_inv_coords u v)
    change Algebra.norm ℤ (omegaOCoords u v * omegaOCoords 1024 (-1)) = Algebra.norm ℤ (omegaOCoords u' v') at hmul
    rw [map_mul, norm_omegaOCoords_int, hnormUnit, mul_one] at hmul
    rw [← hmul]
    exact hbound



/-- The descent multiplier 1024 − ω is a unit (its norm is one). -/
lemma isUnit_omegaInv : IsUnit (omegaOCoords 1024 (-1) : 𝓞 F) := by
  rw [NumberField.isUnit_iff_norm]
  have hnorm : (algebraMap ℚ F) (((RingOfIntegers.norm ℚ (omegaOCoords 1024 (-1)) : 𝓞 ℚ) : ℚ)) =
      Algebra.norm ℚ (algebraMap (𝓞 F) F (omegaOCoords 1024 (-1))) := by
    rw [RingOfIntegers.coe_norm]
    rfl
  have hnormQ : (((RingOfIntegers.norm ℚ (omegaOCoords 1024 (-1)) : 𝓞 ℚ) : ℚ)) = 1 := by
    apply (algebraMap ℚ F).injective
    rw [hnorm]
    rw [show algebraMap (𝓞 F) F (omegaOCoords 1024 (-1)) = omegaCoords 1024 (-1) by
      rw [coe_omegaOCoords]]
    rw [norm_omegaCoords]
    norm_num
  rw [hnormQ]
  norm_num





lemma descent_T_ineq (u w : ℤ) (hu : 0 < u) (hw : 46 ≤ w)
    (hnorm : (u ^ 2 - u * w - 1047551 * w ^ 2).natAbs ≤ 2045) :
    1023 * w < u ∧ u < 1024 * w := by
  have hbZ : ((u ^ 2 - u * w - 1047551 * w ^ 2).natAbs : ℤ) ≤ 2045 := by exact_mod_cast hnorm
  have hbabs : |(u ^ 2 - u * w - 1047551 * w ^ 2 : ℤ)| ≤ 2045 := by
    simpa [Int.natCast_natAbs] using hbZ
  have hbpos := (abs_le.mp hbabs).2
  have hbneg := (abs_le.mp hbabs).1
  have hbposR : (u ^ 2 - u * w - 1047551 * w ^ 2 : ℝ) ≤ 2045 := by exact_mod_cast hbpos
  have hbnegR : (-2045 : ℝ) ≤ (u ^ 2 - u * w - 1047551 * w ^ 2 : ℝ) := by exact_mod_cast hbneg
  have huR : (u : ℝ) > 0 := by exact_mod_cast hu
  have hwR : (w : ℝ) > 0 := by exact_mod_cast (show 0 < w by omega)
  have hw46 : (46 : ℝ) ≤ w := by exact_mod_cast hw
  have hdisc : (2 * (u : ℝ) - w) ^ 2 = (4190205 : ℝ) * w ^ 2 +
      4 * (u ^ 2 - u * w - 1047551 * w ^ 2 : ℝ) := by ring_nf
  have hupper : (2 * (u : ℝ) - w) ^ 2 < (2047 * (w : ℝ)) ^ 2 := by
    rw [hdisc]
    nlinarith [sq_pos_of_pos hwR, sq_nonneg ((w : ℝ) - 46), hbposR]
  have hupper' : 2 * (u : ℝ) - w < 2047 * w := by
    have hpos : 0 < 2 * (u : ℝ) - w := by nlinarith [sq_nonneg ((u : ℝ) - w)]
    nlinarith [sq_lt_sq.mp hupper]
  have hlower : (2046 * (w : ℝ)) ^ 2 < (2 * (u : ℝ) - w) ^ 2 := by
    rw [hdisc]
    nlinarith [sq_pos_of_pos hwR, sq_nonneg ((w : ℝ) - 2), hbnegR]
  have hlower' : 2046 * w < 2 * (u : ℝ) - w := by
    have hpos : 0 < 2 * (u : ℝ) - w := by nlinarith [sq_nonneg ((u : ℝ) - w)]
    nlinarith [sq_lt_sq.mp hlower]
  constructor
  · have : u > 1023 * w := by nlinarith
    exact_mod_cast this
  · have : u < 1024 * w := by nlinarith
    exact_mod_cast this

lemma mul_epsilon_coords (u v : ℤ) :
    omegaOCoords u v * omegaOCoords 1023 1 =
      omegaOCoords (1023 * u + 1047551 * v) (u + 1024 * v) := by
  rw [omegaOCoords_mul]
  apply Subtype.ext
  simp [omegaOCoords, omegaCoords]
  ring

lemma isUnit_epsilon_coords : IsUnit (omegaOCoords 1023 1 : 𝓞 F) := by
  convert epsilonO_isUnit using 1
  apply Subtype.ext
  simp [epsilonO, omegaOCoords, omegaF]
  ring

/-- Descent for opposite signs using multiplication by epsilon. -/
lemma descent_step_T (u v : ℤ)
    (hbound : (u ^ 2 + u * v - 1047551 * v ^ 2).natAbs ≤ 2045)
    (hOpp : u * v < 0) (hv : 46 ≤ |v|) :
    ∃ u' v' : ℤ, |v'| < |v| ∧
      omegaOCoords u v * omegaOCoords 1023 1 = omegaOCoords u' v' ∧
      (u' ^ 2 + u' * v' - 1047551 * v' ^ 2).natAbs ≤ 2045 := by
  let u' : ℤ := 1023 * u + 1047551 * v
  let v' : ℤ := u + 1024 * v
  refine ⟨u', v', ?_, ?_, ?_⟩
  · by_cases hupos : 0 < u
    · have hvneg : v < 0 := by nlinarith
      let w : ℤ := -v
      have hw46 : 46 ≤ w := by simpa [w, abs_of_neg hvneg] using hv
      have hnormw : (u ^ 2 - u * w - 1047551 * w ^ 2).natAbs ≤ 2045 := by
        dsimp [w]
        convert hbound using 1 <;> ring
      have hineq := descent_T_ineq u w hupos hw46 hnormw
      rw [abs_of_neg hvneg]
      have hv'neg : v' < 0 := by
        dsimp [v', w] at hineq
        omega
      rw [abs_of_neg hv'neg]
      omega
    · have huneg : u < 0 := by
        by_contra h
        push_neg at h
        have : u = 0 := by omega
        subst u
        simp at hOpp
      have hvpos : 0 < v := by nlinarith
      let U : ℤ := -u
      have hUpos : 0 < U := by dsimp [U]; omega
      have hnormU : (U ^ 2 - U * v - 1047551 * v ^ 2).natAbs ≤ 2045 := by
        dsimp [U]
        convert hbound using 1 <;> ring
      have hineq := descent_T_ineq U v hUpos (by simpa [abs_of_pos hvpos] using hv) hnormU
      rw [abs_of_pos hvpos]
      have hv'pos : 0 < v' := by
        dsimp [v', U] at hineq
        omega
      rw [abs_of_pos hv'pos]
      omega
  · exact mul_epsilon_coords u v
  · have hnormUnit : Algebra.norm ℤ (omegaOCoords 1023 1) = 1 := by
      rw [norm_omegaOCoords_int]
      norm_num
    have hmul := congrArg (fun z : 𝓞 F => Algebra.norm ℤ z) (mul_epsilon_coords u v)
    change Algebra.norm ℤ (omegaOCoords u v * omegaOCoords 1023 1) =
      Algebra.norm ℤ (omegaOCoords u' v') at hmul
    rw [map_mul, norm_omegaOCoords_int, norm_omegaOCoords_int 1023 1] at hmul
    norm_num at hmul
    rw [norm_omegaOCoords_int] at hmul
    rw [← hmul]
    exact hbound

/-- Every generator of a norm-≤2045 ideal is associate to one in the search box. -/
lemma bounded_generator (u v : ℤ) (hnorm : (u ^ 2 + u * v - 1047551 * v ^ 2).natAbs ≤ 2045)
    (hnz : u ^ 2 + u * v - 1047551 * v ^ 2 ≠ 0) :
    ∃ u' v' : ℤ, ∃ w : 𝓞 F, IsUnit w ∧
      omegaOCoords u v * w = omegaOCoords u' v' ∧ |u'| ≤ 65536 ∧ |v'| ≤ 64 := by
  let P : Nat → Prop := fun m => ∀ u v : ℤ, |v|.natAbs = m →
    (u ^ 2 + u * v - 1047551 * v ^ 2).natAbs ≤ 2045 →
    u ^ 2 + u * v - 1047551 * v ^ 2 ≠ 0 →
    ∃ u' v' : ℤ, ∃ w : 𝓞 F, IsUnit w ∧
      omegaOCoords u v * w = omegaOCoords u' v' ∧ |u'| ≤ 65536 ∧ |v'| ≤ 64
  have hP : P |v|.natAbs := by
    refine Nat.strong_induction_on |v|.natAbs (fun m ih => ?_)
    intro u v hvabs hbound hnz'
    by_cases hzero : v = 0
    · subst v
      refine ⟨u, 0, 1, isUnit_one, by simp, ?_, ?_⟩
      · have hb : |u ^ 2| ≤ 2045 := by
          have hbz : ((u ^ 2).natAbs : ℤ) ≤ 2045 := by exact_mod_cast (by simpa using hbound : (u ^ 2).natAbs ≤ 2045)
          simpa [Int.natCast_natAbs] using hbz
        rw [abs_of_nonneg (sq_nonneg u)] at hb
        have hu : |u| ≤ 2045 := abs_le.mpr ⟨by nlinarith [sq_nonneg (u + 2045)], by nlinarith [sq_nonneg (u - 2045)]⟩
        exact_mod_cast (show (|u| : ℤ) ≤ 65536 by omega)
      · norm_num
    by_cases hsmall : |v| ≤ 45
    · refine ⟨u, v, 1, isUnit_one, by simp, ?_, ?_⟩
      · have hb : |(u ^ 2 + u * v - 1047551 * v ^ 2 : ℤ)| ≤ 2045 := by
          have hz : ((u ^ 2 + u * v - 1047551 * v ^ 2).natAbs : ℤ) ≤ 2045 := by exact_mod_cast hbound
          simpa [Int.natCast_natAbs] using hz
        have hbpos := (abs_le.mp hb).2
        have hbneg := (abs_le.mp hb).1
        have hvge : -45 ≤ v := (abs_le.mp hsmall).1
        have hvle : v ≤ 45 := (abs_le.mp hsmall).2
        have hvSq : v ^ 2 ≤ 45 ^ 2 := by nlinarith [sq_nonneg (v - 45), sq_nonneg (v + 45)]
        have hle : u ≤ 65536 := by
          nlinarith [sq_nonneg (u - 65536), sq_nonneg (u - v), sq_nonneg (u + v),
            hbpos, hbneg, hvSq]
        have hge : -65536 ≤ u := by
          nlinarith [sq_nonneg (u + 65536), sq_nonneg (u - v), sq_nonneg (u + v),
            hbpos, hbneg, hvSq]
        have huBound : |u| ≤ 65536 := abs_le.mpr ⟨hge, hle⟩
        exact_mod_cast huBound
      · exact_mod_cast (show (|v| : ℤ) ≤ 64 by omega)
    · have hv46 : 46 ≤ |v| := by omega
      by_cases hsame : 0 < u * v
      · obtain ⟨u1, v1, hvlt, hmul, hb1⟩ := descent_step u v hnz' hbound hsame hv46
        have hvltNat : |v1|.natAbs < m := by
          rw [← hvabs]
          have hnat := Int.natAbs_lt_natAbs_of_nonneg_of_lt (abs_nonneg v1) hvlt
          simpa [hvabs] using hnat
        obtain ⟨u', v', w, hw, hmul', hu', hv'⟩ := ih |v1|.natAbs hvltNat u1 v1 rfl hb1 (by
          intro hz
          have hn1 := congrArg (fun z : 𝓞 F => Algebra.norm ℤ z) hmul
          change Algebra.norm ℤ (omegaOCoords u v * omegaOCoords 1024 (-1)) =
            Algebra.norm ℤ (omegaOCoords u1 v1) at hn1
          rw [map_mul, norm_omegaOCoords_int, norm_omegaOCoords_int 1024 (-1)] at hn1
          norm_num at hn1
          rw [norm_omegaOCoords_int] at hn1
          exact hnz' (by rw [hz] at hn1; simpa using hn1))
        refine ⟨u', v', omegaOCoords 1024 (-1) * w, isUnit_omegaInv.mul hw, ?_, hu', hv'⟩
        rw [← mul_assoc, hmul, hmul']
      · have hOpp : u * v < 0 := by
          have hne : u * v ≠ 0 := by
            intro heq
            rcases mul_eq_zero.mp heq with hu0 | hv0
            · subst u
              have hb : 1047551 * v.natAbs ^ 2 ≤ 2045 := by
                have hz := hbound
                have heq : 0 ^ 2 + 0 * v - 1047551 * v ^ 2 = -(1047551 * v ^ 2) := by ring
                rw [heq] at hz
                rw [Int.natAbs_neg, Int.natAbs_mul] at hz
                norm_num at hz
                exact hz
              have hv2nat : 0 < v.natAbs ^ 2 := by
                have hvabs0 : v.natAbs = 0 := by nlinarith
                exfalso
                apply hnz
                rw [Int.natAbs_eq_zero.mp hvabs0]
                ring
                have hv0 : v = 0 := Int.natAbs_eq_zero.mp hvabs0
                apply hnz
                rw [hv0]
                ring
                exact sq_pos_of_ne_zero (Int.natAbs_ne_zero.mpr hvneq)
              omega
            · exact hzero hv0
          exact lt_of_le_of_ne (le_of_not_gt hsame) hne
        obtain ⟨u1, v1, hvlt, hmul, hb1⟩ := descent_step_T u v hbound hOpp hv46
        have hvltNat : |v1|.natAbs < m := by
          rw [← hvabs]
          have hlt : |v1| < |v| := by simpa using hvlt
          have hnat := Int.natAbs_lt_natAbs_of_nonneg_of_lt (abs_nonneg v1) hlt
          simpa [hvabs] using hnat
        obtain ⟨u', v', w, hw, hmul', hu', hv'⟩ := ih |v1|.natAbs hvltNat u1 v1 rfl hb1 (by
          intro hz
          have hn1 := congrArg (fun z : 𝓞 F => Algebra.norm ℤ z) hmul
          change Algebra.norm ℤ (omegaOCoords u v * omegaOCoords 1023 1) =
            Algebra.norm ℤ (omegaOCoords u1 v1) at hn1
          rw [map_mul, norm_omegaOCoords_int, norm_omegaOCoords_int 1023 1] at hn1
          norm_num at hn1
          rw [norm_omegaOCoords_int] at hn1
          exact hnz' (by rw [hz] at hn1; simpa using hn1))
        refine ⟨u', v', omegaOCoords 1023 1 * w, isUnit_epsilon_coords.mul hw, ?_, hu', hv'⟩
        rw [← mul_assoc, hmul, hmul']
  exact hP u v rfl hnorm hnz

end Imscribing.Millennium.StarkPrincipalSearch
end
