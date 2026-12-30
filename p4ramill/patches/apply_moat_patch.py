#!/usr/bin/env python3
"""
Idempotently update Imscribing/Uroboraeus/GaussianMoatResolution.lean (works on both
the unpatched file and the v1-patched file).
"""

from pathlib import Path
import sys

TARGET_DEFAULT = Path("Imscribing/Uroboraeus/GaussianMoatResolution.lean")

ANCHOR_PART_VII = """theorem hodge_step_2_resolves :
    EdgeResolution (HodgeEdge 2 InertHodgeStep) := by
  rcases hodge_step_2_has_bridge with ⟨hb⟩
  exact edge_bridge_implies_resolution hb"""

PART_VIII_HEADER = """-- ============================================================================
-- PART VIII: Finite-Prime CRT vs. Unbounded Column Density (Obstruction Gap)
-- ============================================================================"""

ANCHOR_AXIOMS = """#print axioms ImscribingMoat.crt_kills_finite_pattern"""

ADDITION_PART_VII = r"""

/-- R_ZFC amputation of the Hodge/Uraeus bridge relation reduces HodgeEdge to EuclideanEdge. -/
theorem rZFC_amputation_iff_euclidean (K : Nat) :
    EdgeResolution (EuclideanEdge K) ↔ EdgeResolution (HodgeEdge K (fun _ _ => False)) := by
  constructor
  · exact edge_resolution_mono (fun _ _ h => Or.inl h)
  · exact edge_resolution_mono (fun _ _ h => by
      rcases h with h1 | h2
      · exact h1
      · exact False.elim h2)

/-- Conditional Bridge Theorem:
    any BridgeRel with uniformly bounded distSq on Gaussian prime pairs turns
    EdgeResolution (HodgeEdge K0 BridgeRel) into GaussianMoatResolution. -/
theorem hodge_edge_bounded_implies_moat_resolution
    {K0 K1 : Nat} {BridgeRel : GInt → GInt → Prop}
    (hbound : ∀ z w : GInt, IsGaussianPrime z → IsGaussianPrime w →
      BridgeRel z w → distSq z w ≤ K1)
    (hres : EdgeResolution (HodgeEdge K0 BridgeRel)) :
    GaussianMoatResolution := by
  let K := if K0 ≤ K1 then K1 else K0
  rw [gaussianMoat_iff_euclideanEdge]
  refine ⟨K, ?_⟩
  rcases hres with ⟨f, hwalk, hesc⟩
  refine ⟨f, ?_, hesc⟩
  intro n
  refine ⟨(hwalk n).1, ?_⟩
  rcases (hwalk n).2 with hK0 | hRel
  · unfold EuclideanEdge
    dsimp only [K]
    split <;> omega
  · have hK1 : distSq (f n) (f (n + 1)) ≤ K1 :=
      hbound (f n) (f (n + 1)) (hwalk n).1 (hwalk (n + 1)).1 hRel
    unfold EuclideanEdge
    dsimp only [K]
    split <;> omega

/-- Pure inclusion variant via EuclideanEdge. -/
theorem hodge_edge_sub_euclidean_implies_moat_resolution
    {K0 K1 : Nat} {BridgeRel : GInt → GInt → Prop}
    (hsub : ∀ z w : GInt, BridgeRel z w → EuclideanEdge K1 z w)
    (hres : EdgeResolution (HodgeEdge K0 BridgeRel)) :
    GaussianMoatResolution :=
  hodge_edge_bounded_implies_moat_resolution (fun z w _ _ h => hsub z w h) hres

/-- Refutation of uniform boundedness for InertHodgeStep, even restricted to Gaussian primes. -/
theorem inertHodgeStep_prime_unbounded :
    ∀ K : Nat, ∃ z w : GInt,
      IsGaussianPrime z ∧ IsGaussianPrime w ∧
      InertHodgeStep z w ∧ ¬ EuclideanEdge K z w := by
  intro K
  rcases next_inert_prime_gt (K + 3) with ⟨p, hp_gt, hp_prime, hp_mod⟩
  have hw_prime : IsGaussianPrime ⟨Int.ofNat p, 0⟩ := by
    apply isGaussianPrime_of_inert_three_mod_four
    · change NatPrime ((Int.ofNat p).natAbs + (0 : Int).natAbs)
      have hsum : (Int.ofNat p).natAbs + (0 : Int).natAbs = p := rfl
      rw [hsum]; exact hp_prime
    · change ((Int.ofNat p).natAbs + (0 : Int).natAbs) % 4 = 3
      have hsum : (Int.ofNat p).natAbs + (0 : Int).natAbs = p := rfl
      rw [hsum]; exact hp_mod
    · exact Or.inr rfl
  refine ⟨⟨3, 0⟩, ⟨Int.ofNat p, 0⟩, prime_3_0_inert, hw_prime, ?_, ?_⟩
  · right
    refine ⟨rfl, rfl, by decide, ?_⟩
    change (3 : Int) < (p : Int)
    omega
  · intro hle
    unfold EuclideanEdge distSq normSq at hle
    change ((3 : Int) - Int.ofNat p).natAbs * ((3 : Int) - Int.ofNat p).natAbs +
           ((0 : Int) - 0).natAbs * ((0 : Int) - 0).natAbs ≤ K at hle
    cases hdiff : ((3 : Int) - Int.ofNat p) with
    | ofNat n =>
      have h1 : (3 : Int) - (p : Int) = (n : Int) := hdiff
      omega
    | negSucc n =>
      rw [hdiff] at hle
      have hn : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
      have h1 : (3 : Int) - (p : Int) = -((n + 1 : Nat) : Int) := by
        rw [← hn]; exact hdiff
      have hnat : (Int.negSucc n).natAbs = n + 1 := rfl
      have hz : ((0 : Int) - 0).natAbs = 0 := rfl
      rw [hnat, hz, Nat.mul_succ, Nat.zero_mul] at hle
      omega

theorem hodge_edge_prime_not_contained_in_euclidean :
    ∀ K : Nat, ∃ z w : GInt,
      IsGaussianPrime z ∧ IsGaussianPrime w ∧
      HodgeEdge 2 InertHodgeStep z w ∧ ¬ EuclideanEdge K z w := by
  intro K
  rcases inertHodgeStep_prime_unbounded K with ⟨z, w, hzp, hwp, hstep, hnot⟩
  exact ⟨z, w, hzp, hwp, Or.inr hstep, hnot⟩

theorem inertHodgeStep_fails_bounded_bridge_hyp :
    ¬ ∃ K1 : Nat, ∀ z w : GInt, IsGaussianPrime z → IsGaussianPrime w →
      InertHodgeStep z w → distSq z w ≤ K1 := by
  rintro ⟨K1, hbound⟩
  rcases inertHodgeStep_prime_unbounded K1 with ⟨z, w, hzp, hwp, hstep, hnot⟩
  exact hnot (hbound z w hzp hwp hstep)

/-- Arbitrarily wide composite bands on the positive real axis:
    4 * (K + 2)! + j is composite in Z[i] for every 2 ≤ j ≤ K + 2. -/
theorem real_axis_composite_gap (K : Nat) :
    ∀ j : Nat, 2 ≤ j → j ≤ K + 2 →
      ¬ IsGaussianPrime ⟨((4 * fact (K + 2) + j : Nat) : Int), 0⟩ := by
  intro j hj2 hjle
  rcases dvd_fact (K + 2) j (by omega) hjle with ⟨t, ht⟩
  have hfact_pos : 0 < fact (K + 2) := fact_pos (K + 2)
  have ht_pos : 0 < t := by
    cases t with
    | zero => rw [Nat.mul_zero] at ht; omega
    | succ _ => omega
  let a : GInt := ⟨(j : Int), 0⟩
  let b : GInt := ⟨((4 * t + 1 : Nat) : Int), 0⟩
  have hmul : (⟨((4 * fact (K + 2) + j : Nat) : Int), 0⟩ : GInt) = a * b := by
    apply ext
    · change ((4 * fact (K + 2) + j : Nat) : Int) =
             (j : Int) * ((4 * t + 1 : Nat) : Int) - 0 * 0
      rw [Int.zero_mul, Int.sub_zero]
      have hnat : 4 * fact (K + 2) + j = j * (4 * t + 1) := by
        rw [ht, Nat.left_distrib, Nat.mul_one]
        have ha : 4 * (j * t) = j * (4 * t) := by ac_rfl
        rw [ha]
      exact congrArg (fun n : Nat => (n : Int)) hnat
    · change (0 : Int) = (j : Int) * 0 + 0 * ((4 * t + 1 : Nat) : Int)
      rw [Int.mul_zero, Int.zero_mul, Int.add_zero]
  have ha_gt1 : 1 < normSq a := by
    unfold normSq
    change 1 < j * j + 0 * 0
    have hj1 : j = (j - 1) + 1 := by omega
    have hmul_j : j * j = j * (j - 1) + j := by
      calc j * j = j * ((j - 1) + 1) := by rw [← hj1]
        _ = j * (j - 1) + j := Nat.mul_succ j (j - 1)
    rw [hmul_j]
    omega
  have hb_gt1 : 1 < normSq b := by
    unfold normSq
    change 1 < (4 * t + 1) * (4 * t + 1) + 0 * 0
    rw [Nat.mul_succ]
    omega
  exact not_isGaussianPrime_of_factor hmul ha_gt1 hb_gt1

private theorem le_fact : ∀ m : Nat, m ≤ fact m
  | 0 => by decide
  | m + 1 => by
    have hpos := fact_pos m
    unfold fact
    cases hf : fact m with
    | zero => omega
    | succ k => rw [Nat.mul_succ]; omega

private theorem nat_sq_le_implies_le {d M : Nat} (h : d * d ≤ M) : d ≤ M := by
  if hle : d ≤ M then exact hle
  else
    have hlt : M + 1 ≤ d := by omega
    have hm1 := nat_mul_le_left (M + 1) hlt
    have hm2 := nat_mul_le_left d hlt
    rw [Nat.mul_comm d (M + 1)] at hm2
    have hsq : (M + 1) * (M + 1) ≤ d * d := Nat.le_trans hm1 hm2
    rw [Nat.mul_succ] at hsq
    omega

/-- No bounded-step Gaussian prime walk restricted to the positive real axis can escape. -/
theorem no_real_axis_bounded_escape (K : Nat) (f : Nat → GInt)
    (haxis : ∀ n : Nat, (f n).im = 0 ∧ 0 ≤ (f n).re)
    (hwalk : BoundedStepWalk K f) : ¬ Escapes f := by
  intro hesc
  let M : Nat := (f 0).re.natAbs + K
  let B : Nat := 4 * fact (M + 2)
  have hbound : ∀ n : Nat, (f n).re ≤ ((B + 1 : Nat) : Int) := by
    intro n
    induction n with
    | zero =>
      have h0 : 0 ≤ (f 0).re := (haxis 0).2
      have hle_M : M ≤ fact (M + 2) := Nat.le_trans (by omega : M ≤ M + 2) (le_fact (M + 2))
      cases hz : (f 0).re with
      | ofNat a =>
        have ha : (f 0).re.natAbs = a := by rw [hz]; rfl
        have hM : a ≤ M := by dsimp only [M]; rw [ha]; omega
        have hB : a ≤ B + 1 := by dsimp only [B]; omega
        change (a : Int) ≤ ((B + 1 : Nat) : Int)
        omega
      | negSucc a =>
        have hn : Int.negSucc a = -((a + 1 : Nat) : Int) := rfl
        rw [hz, hn] at h0
        omega
    | succ n ih =>
      have hstep := (hwalk n).2
      have hdist : ((f n).re - (f (n + 1)).re).natAbs ≤ M := by
        have hsq : ((f n).re - (f (n + 1)).re).natAbs *
                   ((f n).re - (f (n + 1)).re).natAbs ≤ M := by
          unfold distSq normSq at hstep
          change ((f n).re - (f (n + 1)).re).natAbs * ((f n).re - (f (n + 1)).re).natAbs +
                 ((f n).im - (f (n + 1)).im).natAbs * ((f n).im - (f (n + 1)).im).natAbs ≤ K at hstep
          have hM : K ≤ M := by dsimp only [M]; omega
          omega
        exact nat_sq_le_implies_le hsq
      have hnext_ge : 0 ≤ (f (n + 1)).re := (haxis (n + 1)).2
      have hdiff_le : (f (n + 1)).re - (f n).re ≤ (M : Int) := by
        cases hdf : ((f n).re - (f (n + 1)).re) with
        | ofNat a =>
          have h1 : (f n).re - (f (n + 1)).re = (a : Int) := hdf
          omega
        | negSucc a =>
          have hn : Int.negSucc a = -((a + 1 : Nat) : Int) := rfl
          have h1 : (f n).re - (f (n + 1)).re = -((a + 1 : Nat) : Int) := by
            rw [← hn]; exact hdf
          have ha : ((f n).re - (f (n + 1)).re).natAbs = a + 1 := by rw [hdf]; rfl
          omega
      cases hnext : (f (n + 1)).re with
      | negSucc a =>
        have hn : Int.negSucc a = -((a + 1 : Nat) : Int) := rfl
        rw [hnext, hn] at hnext_ge
        omega
      | ofNat a =>
        rw [hnext] at hdiff_le
        change (a : Int) - (f n).re ≤ (M : Int) at hdiff_le
        if ha_le : a ≤ B + 1 then
          change (a : Int) ≤ ((B + 1 : Nat) : Int)
          omega
        else
          exfalso
          have ha_ge : B + 2 ≤ a := by omega
          have ha_upper : a ≤ B + 1 + M := by omega
          let j : Nat := a - B
          have hj2 : 2 ≤ j := by dsimp only [j]; omega
          have hjle : j ≤ M + 2 := by dsimp only [j]; omega
          have hgap := real_axis_composite_gap M j hj2 hjle
          have hpt : f (n + 1) = ⟨((B + j : Nat) : Int), 0⟩ := by
            apply ext
            · have hBj : a = B + j := by dsimp only [j]; omega
              rw [hnext, hBj]
              rfl
            · exact (haxis (n + 1)).1
          rw [← hpt] at hgap
          exact hgap (hwalk (n + 1)).1
  rcases hesc ((B + 1) * (B + 1)) with ⟨n, hn⟩
  have hre := hbound n
  have hge := (haxis n).2
  have him := (haxis n).1
  cases hfn : (f n).re with
  | negSucc a =>
    have hneg : Int.negSucc a = -((a + 1 : Nat) : Int) := rfl
    rw [hfn, hneg] at hge
    omega
  | ofNat a =>
    rw [hfn] at hre
    change (a : Int) ≤ ((B + 1 : Nat) : Int) at hre
    have ha_le : a ≤ B + 1 := by omega
    have hnorm : normSq (f n) ≤ (B + 1) * (B + 1) := by
      unfold normSq
      have hre_abs : (f n).re.natAbs = a := by rw [hfn]; rfl
      have him_abs : (f n).im.natAbs = 0 := by rw [him]; rfl
      rw [hre_abs, him_abs, Nat.zero_mul, Nat.add_zero]
      have hm1 := nat_mul_le_left a ha_le
      have hm2 := nat_mul_le_left (B + 1) ha_le
      rw [Nat.mul_comm (B + 1) a] at hm2
      exact Nat.le_trans hm1 hm2
    omega

/-- Minimal real-axis Hodge transition: jumps only to the immediate next real-axis Gaussian prime. -/
def NextInertStep (z w : GInt) : Prop :=
  (z = ⟨1, 1⟩ ∧ w = ⟨3, 0⟩) ∨
  (z.im = 0 ∧ w.im = 0 ∧ 0 < z.re ∧ z.re < w.re ∧
    ∀ u : Int, z.re < u → u < w.re → ¬ IsGaussianPrime ⟨u, 0⟩)

/-- Symmetrized Hodge edge adjacency on Z[i]. -/
def SymHodgeEdge (z w : GInt) : Prop :=
  HodgeEdge 2 NextInertStep z w ∨ HodgeEdge 2 NextInertStep w z

/-- Non-Euclidean Hodge path distance relation on Z[i]. -/
inductive HodgePath : Nat → GInt → GInt → Prop where
  | refl (z : GInt) : HodgePath 0 z z
  | step {L : Nat} {z u w : GInt} :
      SymHodgeEdge z u → HodgePath L u w → HodgePath (L + 1) z w

theorem hodgePath_trans {L1 L2 : Nat} {z u w : GInt}
    (h1 : HodgePath L1 z u) (h2 : HodgePath L2 u w) :
    HodgePath (L1 + L2) z w := by
  revert h2
  induction h1 with
  | refl _ =>
    intro h2
    rw [Nat.zero_add]
    exact h2
  | step he _ ih =>
    intro h2
    rw [Nat.succ_add]
    exact HodgePath.step he (ih h2)

private theorem symHodgeEdge_symm {z w : GInt} (h : SymHodgeEdge z w) : SymHodgeEdge w z := by
  rcases h with h1 | h2
  · exact Or.inr h1
  · exact Or.inl h2

theorem hodgePath_symm {L : Nat} {z w : GInt} (h : HodgePath L z w) :
    HodgePath L w z := by
  induction h with
  | refl _ => exact HodgePath.refl _
  | step he _ ih =>
    exact hodgePath_trans ih (HodgePath.step (symHodgeEdge_symm he) (HodgePath.refl _))

private theorem symHodgeEdge_unit_re (x y : Int) :
    SymHodgeEdge ⟨x, y⟩ ⟨x + 1, y⟩ := by
  left; left
  unfold distSq normSq
  change (x - (x + 1)).natAbs * (x - (x + 1)).natAbs +
         (y - y).natAbs * (y - y).natAbs ≤ 2
  have hx : x - (x + 1) = -1 := by omega
  have hy : y - y = 0 := by omega
  rw [hx, hy]
  decide

private theorem symHodgeEdge_unit_im (x y : Int) :
    SymHodgeEdge ⟨x, y⟩ ⟨x, y + 1⟩ := by
  left; left
  unfold distSq normSq
  change (x - x).natAbs * (x - x).natAbs +
         (y - (y + 1)).natAbs * (y - (y + 1)).natAbs ≤ 2
  have hx : x - x = 0 := by omega
  have hy : y - (y + 1) = -1 := by omega
  rw [hx, hy]
  decide

private theorem hodgePath_re_nat (y : Int) :
    ∀ n : Nat, HodgePath n ⟨0, y⟩ ⟨(n : Int), y⟩
  | 0 => HodgePath.refl _
  | n + 1 =>
    have ih := hodgePath_re_nat y n
    have hstep : SymHodgeEdge ⟨(n : Int), y⟩ ⟨((n + 1 : Nat) : Int), y⟩ := by
      have heq : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [heq]
      exact symHodgeEdge_unit_re (n : Int) y
    hodgePath_trans ih (HodgePath.step hstep (HodgePath.refl _))

private theorem hodgePath_re_neg (y : Int) :
    ∀ n : Nat, HodgePath (n + 1) ⟨Int.negSucc n, y⟩ ⟨0, y⟩
  | 0 =>
    have hstep : SymHodgeEdge ⟨Int.negSucc 0, y⟩ ⟨0, y⟩ := by
      have h0 : (0 : Int) = Int.negSucc 0 + 1 := by decide
      rw [h0]
      exact symHodgeEdge_unit_re (Int.negSucc 0) y
    HodgePath.step hstep (HodgePath.refl _)
  | n + 1 =>
    have ih := hodgePath_re_neg y n
    have hstep : SymHodgeEdge ⟨Int.negSucc (n + 1), y⟩ ⟨Int.negSucc n, y⟩ := by
      have heq : Int.negSucc n = Int.negSucc (n + 1) + 1 := by
        have h1 : Int.negSucc (n + 1) = -((n + 2 : Nat) : Int) := rfl
        have h2 : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
        rw [h1, h2]; omega
      rw [heq]
      exact symHodgeEdge_unit_re (Int.negSucc (n + 1)) y
    HodgePath.step hstep ih

private theorem hodgePath_im_nat (x : Int) :
    ∀ n : Nat, HodgePath n ⟨x, 0⟩ ⟨x, (n : Int)⟩
  | 0 => HodgePath.refl _
  | n + 1 =>
    have ih := hodgePath_im_nat x n
    have hstep : SymHodgeEdge ⟨x, (n : Int)⟩ ⟨x, ((n + 1 : Nat) : Int)⟩ := by
      have heq : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [heq]
      exact symHodgeEdge_unit_im x (n : Int)
    hodgePath_trans ih (HodgePath.step hstep (HodgePath.refl _))

private theorem hodgePath_im_neg (x : Int) :
    ∀ n : Nat, HodgePath (n + 1) ⟨x, Int.negSucc n⟩ ⟨x, 0⟩
  | 0 =>
    have hstep : SymHodgeEdge ⟨x, Int.negSucc 0⟩ ⟨x, 0⟩ := by
      have h0 : (0 : Int) = Int.negSucc 0 + 1 := by decide
      rw [h0]
      exact symHodgeEdge_unit_im x (Int.negSucc 0)
    HodgePath.step hstep (HodgePath.refl _)
  | n + 1 =>
    have ih := hodgePath_im_neg x n
    have hstep : SymHodgeEdge ⟨x, Int.negSucc (n + 1)⟩ ⟨x, Int.negSucc n⟩ := by
      have heq : Int.negSucc n = Int.negSucc (n + 1) + 1 := by
        have h1 : Int.negSucc (n + 1) = -((n + 2 : Nat) : Int) := rfl
        have h2 : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
        rw [h1, h2]; omega
      rw [heq]
      exact symHodgeEdge_unit_im x (Int.negSucc (n + 1))
    HodgePath.step hstep ih

private theorem hodgePath_from_zero (z : GInt) :
    ∃ L : Nat, HodgePath L 0 z := by
  have hx : ∃ Lx : Nat, HodgePath Lx ⟨0, 0⟩ ⟨z.re, 0⟩ := by
    cases hre : z.re with
    | ofNat n => exact ⟨n, hodgePath_re_nat 0 n⟩
    | negSucc n => exact ⟨n + 1, hodgePath_symm (hodgePath_re_neg 0 n)⟩
  have hy : ∃ Ly : Nat, HodgePath Ly ⟨z.re, 0⟩ ⟨z.re, z.im⟩ := by
    cases him : z.im with
    | ofNat n => exact ⟨n, hodgePath_im_nat z.re n⟩
    | negSucc n => exact ⟨n + 1, hodgePath_symm (hodgePath_im_neg z.re n)⟩
  rcases hx with ⟨Lx, hpx⟩
  rcases hy with ⟨Ly, hpy⟩
  have hz : (⟨z.re, z.im⟩ : GInt) = z := by cases z; rfl
  have h0 : (⟨0, 0⟩ : GInt) = 0 := rfl
  rw [h0] at hpx
  rw [hz] at hpy
  exact ⟨Lx + Ly, hodgePath_trans hpx hpy⟩

/-- Every pair in Z[i] has a finite Hodge path length. -/
theorem hodgePath_connected (z w : GInt) :
    ∃ L : Nat, HodgePath L z w := by
  rcases hodgePath_from_zero z with ⟨Lz, hpz⟩
  rcases hodgePath_from_zero w with ⟨Lw, hpw⟩
  exact ⟨Lz + Lw, hodgePath_trans (hodgePath_symm hpz) hpw⟩

/-- Count of positive real-axis Gaussian primes up to k. -/
noncomputable def inertCount : Nat → Nat
  | 0 => 0
  | k + 1 =>
    inertCount k +
      @ite Nat (IsGaussianPrime ⟨Int.ofNat (k + 1), 0⟩)
        (Classical.propDecidable _) 1 0

private theorem inertCount_succ (k : Nat) :
    inertCount (k + 1) =
      inertCount k + @ite Nat (IsGaussianPrime ⟨Int.ofNat (k + 1), 0⟩)
        (Classical.propDecidable _) 1 0 := rfl

private theorem not_prime_1_0 : ¬ IsGaussianPrime ⟨1, 0⟩ :=
  not_isGaussianPrime_of_unit (by rfl)

private theorem not_prime_2_0 : ¬ IsGaussianPrime ⟨2, 0⟩ :=
  not_isGaussianPrime_of_factor (a := ⟨1, 1⟩) (b := ⟨1, -1⟩) (by rfl) (by decide) (by decide)

private theorem inertCount_1 : inertCount 1 = 0 := by
  change inertCount (0 + 1) = 0
  rw [inertCount_succ]
  change inertCount 0 + @ite Nat (IsGaussianPrime ⟨1, 0⟩) (Classical.propDecidable _) 1 0 = 0
  rw [if_neg not_prime_1_0]
  rfl

private theorem inertCount_2 : inertCount 2 = 0 := by
  change inertCount (1 + 1) = 0
  rw [inertCount_succ]
  change inertCount 1 + @ite Nat (IsGaussianPrime ⟨2, 0⟩) (Classical.propDecidable _) 1 0 = 0
  rw [if_neg not_prime_2_0, inertCount_1]

private theorem inertCount_3 : inertCount 3 = 1 := by
  change inertCount (2 + 1) = 1
  rw [inertCount_succ]
  change inertCount 2 + @ite Nat (IsGaussianPrime ⟨3, 0⟩) (Classical.propDecidable _) 1 0 = 1
  rw [if_pos prime_3_0_inert, inertCount_2]

private theorem inertCount_mono : ∀ (a b : Nat), a ≤ b → inertCount a ≤ inertCount b
  | a, 0, hab => by
    have ha : a = 0 := by omega
    subst ha; exact Nat.le_refl 0
  | a, b + 1, hab => by
    if heq : a = b + 1 then
      subst heq; exact Nat.le_refl _
    else
      have ih := inertCount_mono a b (by omega)
      rw [inertCount_succ b]
      omega

private theorem inertCount_succ_le (k : Nat) :
    inertCount (k + 1) ≤ inertCount k + 1 := by
  rw [inertCount_succ k]
  split <;> omega

private theorem inertCount_eq_of_no_prime (a : Nat) :
    ∀ (b : Nat), a ≤ b →
      (∀ u : Nat, a < u → u ≤ b → ¬ IsGaussianPrime ⟨Int.ofNat u, 0⟩) →
      inertCount b = inertCount a := by
  intro b
  induction b with
  | zero =>
    intro hab _
    have ha : a = 0 := by omega
    subst ha; rfl
  | succ b ih =>
    intro hab hno
    if heq : a = b + 1 then
      subst heq; rfl
    else
      have hle : a ≤ b := by omega
      have ihb := ih hle (fun u hu1 hu2 => hno u hu1 (by omega))
      rw [inertCount_succ b]
      have hnp : ¬ IsGaussianPrime ⟨Int.ofNat (b + 1), 0⟩ :=
        hno (b + 1) (by omega) (Nat.le_refl (b + 1))
      rw [if_neg hnp, ihb, Nat.add_zero]

private theorem inertCount_next_le (a b : Nat) (hab : a < b)
    (hno : ∀ u : Nat, a < u → u < b → ¬ IsGaussianPrime ⟨Int.ofNat u, 0⟩) :
    inertCount b ≤ inertCount a + 1 := by
  have hb1 : b = (b - 1) + 1 := by omega
  have heq : inertCount (b - 1) = inertCount a :=
    inertCount_eq_of_no_prime a (b - 1) (by omega) (fun u hu1 hu2 => hno u hu1 (by omega))
  have hstep := inertCount_succ_le (b - 1)
  rw [← hb1, heq] at hstep
  exact hstep

private theorem inertCount_next_eq (a b : Nat) (hab : a < b)
    (hb : IsGaussianPrime ⟨Int.ofNat b, 0⟩)
    (hno : ∀ u : Nat, a < u → u < b → ¬ IsGaussianPrime ⟨Int.ofNat u, 0⟩) :
    inertCount b = inertCount a + 1 := by
  have hb1 : b = (b - 1) + 1 := by omega
  have heq : inertCount (b - 1) = inertCount a :=
    inertCount_eq_of_no_prime a (b - 1) (by omega) (fun u hu1 hu2 => hno u hu1 (by omega))
  conv => lhs; rw [hb1]
  rw [inertCount_succ (b - 1), ← hb1, if_pos hb, heq]

private theorem hodgeEdge_nextInert_inertCount_diff {z w : GInt}
    (h : HodgeEdge 2 NextInertStep z w) :
    inertCount z.re.natAbs ≤ inertCount w.re.natAbs + 1 ∧
    inertCount w.re.natAbs ≤ inertCount z.re.natAbs + 1 := by
  rcases h with hdist | hstep
  · unfold distSq normSq at hdist
    have hxy := nat_sq_add_sq_le_two hdist
    have hr := int_natAbs_sub_le_one z.re w.re hxy.1
    constructor
    · have h1 := inertCount_mono z.re.natAbs (w.re.natAbs + 1) hr.1
      have h2 := inertCount_succ_le w.re.natAbs
      omega
    · have h1 := inertCount_mono w.re.natAbs (z.re.natAbs + 1) hr.2
      have h2 := inertCount_succ_le z.re.natAbs
      omega
  · rcases hstep with ⟨hz, hw⟩ | ⟨hzim, hwim, hzpos, hzw, hno⟩
    · subst hz; subst hw
      have h1 : (⟨1, 1⟩ : GInt).re.natAbs = 1 := rfl
      have h3 : (⟨3, 0⟩ : GInt).re.natAbs = 3 := rfl
      rw [h1, h3, inertCount_1, inertCount_3]
      decide
    · cases hzr : z.re with
      | negSucc a =>
        have hn : Int.negSucc a = -((a + 1 : Nat) : Int) := rfl
        rw [hzr, hn] at hzpos
        omega
      | ofNat a =>
        cases hwr : w.re with
        | negSucc b =>
          have hn : Int.negSucc b = -((b + 1 : Nat) : Int) := rfl
          rw [hzr, hwr, hn] at hzw
          omega
        | ofNat b =>
          change inertCount a ≤ inertCount b + 1 ∧ inertCount b ≤ inertCount a + 1
          rw [hzr, hwr] at hzpos hzw hno
          change (0 : Int) < (a : Int) at hzpos
          change (a : Int) < (b : Int) at hzw
          have hab : a < b := by omega
          constructor
          · have hm := inertCount_mono a b (by omega)
            omega
          · refine inertCount_next_le a b hab ?_
            intro u hu1 hu2
            apply hno (Int.ofNat u)
            · change (a : Int) < (u : Int); omega
            · change (u : Int) < (b : Int); omega

private theorem symHodgeEdge_inertCount_diff {z w : GInt}
    (h : SymHodgeEdge z w) :
    inertCount z.re.natAbs ≤ inertCount w.re.natAbs + 1 ∧
    inertCount w.re.natAbs ≤ inertCount z.re.natAbs + 1 := by
  rcases h with h1 | h2
  · exact hodgeEdge_nextInert_inertCount_diff h1
  · have hs := hodgeEdge_nextInert_inertCount_diff h2
    exact ⟨hs.2, hs.1⟩

theorem hodgePath_inertCount_bound {L : Nat} {z w : GInt} (h : HodgePath L z w) :
    inertCount w.re.natAbs ≤ inertCount z.re.natAbs + L := by
  induction h with
  | refl _ => omega
  | step he _ ih =>
    have hd := (symHodgeEdge_inertCount_diff he).2
    omega

private theorem exists_least_above_aux (P : Nat → Prop) (q : Nat) :
    ∀ (fuel n : Nat), n ≤ fuel → q < n → P n →
      ∃ m : Nat, q < m ∧ P m ∧ ∀ u : Nat, q < u → u < m → ¬ P u
  | 0, n, hle, hqn, _ => by omega
  | fuel + 1, n, hle, hqn, hPn =>
    match Classical.em (∃ u : Nat, q < u ∧ u < n ∧ P u) with
    | Or.inl ⟨u, hqu, hun, hPu⟩ =>
      exists_least_above_aux P q fuel u (by omega) hqu hPu
    | Or.inr hno =>
      ⟨n, hqn, hPn, fun u hqu hun hPu => hno ⟨u, hqu, hun, hPu⟩⟩

private structure InertSeqNode (n : Nat) where
  pt    : GInt
  prime : IsGaussianPrime pt
  geN   : n ≤ pt.re.natAbs
  count : inertCount pt.re.natAbs = n
  spine : (n = 0 ∧ pt = ⟨1, 1⟩) ∨ (0 < n ∧ pt.im = 0 ∧ 0 < pt.re)

private noncomputable def stepInertSeqNode :
    (n : Nat) → (prev : InertSeqNode n) →
    { nx : InertSeqNode (n + 1) // NextInertStep prev.pt nx.pt }
  | 0, prev =>
    have h11 : prev.pt = ⟨1, 1⟩ := by
      rcases prev.spine with ⟨_, h⟩ | ⟨hgt, _⟩
      · exact h
      · omega
    ⟨ { pt := ⟨3, 0⟩
        prime := prime_3_0_inert
        geN := by decide
        count := inertCount_3
        spine := Or.inr ⟨by decide, rfl, by decide⟩ }
    , Or.inl ⟨h11, rfl⟩ ⟩
  | k + 1, prev =>
    have hsp : prev.pt.im = 0 ∧ 0 < prev.pt.re := by
      rcases prev.spine with ⟨hk, _⟩ | ⟨_, him, hpos⟩
      · omega
      · exact ⟨him, hpos⟩
    let q : Nat := prev.pt.re.natAbs
    have hq_eq : prev.pt.re = Int.ofNat q := by
      cases hre : prev.pt.re with
      | ofNat a =>
        have ha : q = a := by dsimp only [q]; rw [hre]; rfl
        rw [ha]
      | negSucc a =>
        have hn : Int.negSucc a = -((a + 1 : Nat) : Int) := rfl
        have hpos := hsp.2
        rw [hre, hn] at hpos
        omega
    have hex_p := next_inert_prime_gt q
    let p := Classical.choose hex_p
    have hp := Classical.choose_spec hex_p
    have hp_gprime : IsGaussianPrime ⟨Int.ofNat p, 0⟩ := by
      apply isGaussianPrime_of_inert_three_mod_four
      · change NatPrime ((Int.ofNat p).natAbs + (0 : Int).natAbs)
        have hsum : (Int.ofNat p).natAbs + (0 : Int).natAbs = p := rfl
        rw [hsum]; exact hp.2.1
      · change ((Int.ofNat p).natAbs + (0 : Int).natAbs) % 4 = 3
        have hsum : (Int.ofNat p).natAbs + (0 : Int).natAbs = p := rfl
        rw [hsum]; exact hp.2.2
      · exact Or.inr rfl
    have hmin := exists_least_above_aux (fun u => IsGaussianPrime ⟨Int.ofNat u, 0⟩) q p p
      (Nat.le_refl p) hp.1 hp_gprime
    let m := Classical.choose hmin
    have hm := Classical.choose_spec hmin
    have hm_count : inertCount m = k + 2 := by
      have hc := inertCount_next_eq q m hm.1 hm.2.1 hm.2.2
      have hqc : inertCount q = k + 1 := prev.count
      rw [hqc] at hc
      exact hc
    have hm_ge : k + 2 ≤ m := by
      have h1 : k + 1 ≤ q := prev.geN
      have h2 := hm.1
      omega
    have hm_pos : (0 : Int) < Int.ofNat m := by
      have h2 := hm.1
      change (0 : Int) < (m : Int)
      omega
    have hstep : NextInertStep prev.pt ⟨Int.ofNat m, 0⟩ := by
      right
      refine ⟨hsp.1, rfl, hsp.2, ?_, ?_⟩
      · rw [hq_eq]
        have h2 := hm.1
        change (q : Int) < (m : Int)
        omega
      · intro u hu1 hu2
        rw [hq_eq] at hu1
        revert hu1 hu2
        cases u with
        | negSucc a =>
          intro hu1 _
          have hn : Int.negSucc a = -((a + 1 : Nat) : Int) := rfl
          rw [hn] at hu1
          change (q : Int) < -((a + 1 : Nat) : Int) at hu1
          omega
        | ofNat a =>
          intro hu1 hu2
          change (q : Int) < (a : Int) at hu1
          change (a : Int) < (m : Int) at hu2
          exact hm.2.2 a (by omega) (by omega)
    ⟨ { pt := ⟨Int.ofNat m, 0⟩
        prime := hm.2.1
        geN := hm_ge
        count := hm_count
        spine := Or.inr ⟨by omega, rfl, hm_pos⟩ }
    , hstep ⟩

private noncomputable def inertSeqNode : (n : Nat) → InertSeqNode n
  | 0 =>
    { pt := ⟨1, 1⟩
      prime := isGaussianPrime_of_NatPrime_normSq ⟨1, 1⟩ (isNatPrime_sound 2 (by decide))
      geN := by decide
      count := inertCount_1
      spine := Or.inl ⟨rfl, rfl⟩ }
  | n + 1 => (stepInertSeqNode n (inertSeqNode n)).val

/-- Non-Euclidean Resolution: an infinite nearest-inert-prime walk resolves HodgeEdge 2 NextInertStep. -/
theorem nextInert_step_2_resolves :
    EdgeResolution (HodgeEdge 2 NextInertStep) := by
  let f : Nat → GInt := fun n => (inertSeqNode n).pt
  refine ⟨f, ?_, ?_⟩
  · intro n
    exact ⟨(inertSeqNode n).prime, Or.inr (stepInertSeqNode n (inertSeqNode n)).property⟩
  · intro R
    refine ⟨R + 1, ?_⟩
    have hge : R + 1 ≤ (f (R + 1)).re.natAbs := (inertSeqNode (R + 1)).geN
    have hle1 : 1 ≤ (f (R + 1)).re.natAbs := by omega
    have hmul := nat_mul_le_left (f (R + 1)).re.natAbs hle1
    rw [Nat.mul_one] at hmul
    unfold normSq
    omega

theorem nextInert_step_2_has_bridge :
    Nonempty (EdgeBridgeData (HodgeEdge 2 NextInertStep)) :=
  (edge_resolution_iff_bridge (HodgeEdge 2 NextInertStep)).mp nextInert_step_2_resolves

/-- Complete Non-Euclidean Bounded-Step Escape Theorem:
    There exists an infinite Gaussian prime walk f with unit Hodge step (HodgePath 1),
    unbounded escape in the Hodge metric itself (every path from 0 to f n has length ≥ n),
    and unbounded escape in Euclidean normSq. -/
theorem non_euclidean_hodge_bounded_walk_resolves :
    ∃ f : Nat → GInt,
      (∀ n : Nat, IsGaussianPrime (f n)) ∧
      (∀ n : Nat, HodgePath 1 (f n) (f (n + 1))) ∧
      (∀ n L : Nat, HodgePath L 0 (f n) → n ≤ L) ∧
      Escapes f := by
  let f : Nat → GInt := fun n => (inertSeqNode n).pt
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (inertSeqNode n).prime
  · intro n
    exact HodgePath.step (Or.inl (Or.inr (stepInertSeqNode n (inertSeqNode n)).property)) (HodgePath.refl _)
  · intro n L hpath
    have hb := hodgePath_inertCount_bound hpath
    have h0 : (0 : GInt).re.natAbs = 0 := rfl
    have h0c : inertCount 0 = 0 := rfl
    have hfn : inertCount (f n).re.natAbs = n := (inertSeqNode n).count
    rw [h0, h0c, Nat.zero_add, hfn] at hb
    exact hb
  · intro R
    refine ⟨R + 1, ?_⟩
    have hge : R + 1 ≤ (f (R + 1)).re.natAbs := (inertSeqNode (R + 1)).geN
    have hle1 : 1 ≤ (f (R + 1)).re.natAbs := by omega
    have hmul := nat_mul_le_left (f (R + 1)).re.natAbs hle1
    rw [Nat.mul_one] at hmul
    unfold normSq
    omega"""

ADDITION_AXIOMS = r"""
#print axioms ImscribingMoat.rZFC_amputation_iff_euclidean
#print axioms ImscribingMoat.hodge_edge_bounded_implies_moat_resolution
#print axioms ImscribingMoat.inertHodgeStep_prime_unbounded
#print axioms ImscribingMoat.inertHodgeStep_fails_bounded_bridge_hyp
#print axioms ImscribingMoat.real_axis_composite_gap
#print axioms ImscribingMoat.no_real_axis_bounded_escape
#print axioms ImscribingMoat.hodgePath_connected
#print axioms ImscribingMoat.nextInert_step_2_resolves
#print axioms ImscribingMoat.non_euclidean_hodge_bounded_walk_resolves"""


def main() -> int:
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else TARGET_DEFAULT
    if not path.exists():
        raise FileNotFoundError(f"Target file not found: {path}")

    src = path.read_text(encoding="utf-8")

    i_start = src.find(ANCHOR_PART_VII)
    if i_start == -1 or src.count(ANCHOR_PART_VII) != 1:
        raise RuntimeError(f"Expected unique Part VII anchor in {path}")

    i_part8 = src.find(PART_VIII_HEADER)
    if i_part8 == -1 or src.count(PART_VIII_HEADER) != 1:
        raise RuntimeError(f"Expected unique Part VIII header in {path}")
    if i_part8 <= i_start:
        raise RuntimeError("Part VIII header appears before Part VII anchor")

    src_mid = (
        src[:i_start]
        + ANCHOR_PART_VII
        + ADDITION_PART_VII
        + "\n\n"
        + src[i_part8:]
    )

    i_ax = src_mid.find(ANCHOR_AXIOMS)
    if i_ax == -1 or src_mid.count(ANCHOR_AXIOMS) != 1:
        raise RuntimeError(f"Expected unique axioms anchor in {path}")

    patched = src_mid[:i_ax] + ANCHOR_AXIOMS + ADDITION_AXIOMS + "\n"

    path.write_text(patched, encoding="utf-8")
    print(f"[ok] Updated {path} ({len(patched.splitlines())} total lines)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())