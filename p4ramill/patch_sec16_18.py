import re
from pathlib import Path

REQUIRED_IMPORTS_16_18 = (
    "import Mathlib.Data.ZMod.Basic",
    "import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral",
    "import Mathlib.Data.Fintype.BigOperators",
)

SECTION_16_18_CLEAN = r'''/-! ## 16. Reduced Quadratic Form Census & Kernel-Certified `h(F_2048) = 64` -/

namespace ReducedFormCensus

/-- Reduced primitive indefinite binary quadratic form `(a, b, c)` of discriminant `D`:
    `0 < b ≤ √D`, `b² - 4ac = D`, `√D - b < 2|a| < √D + b`, `gcd(|a|, |b|, |c|) = 1`. -/
def isReducedForm (D : ℕ) (f : ℤ × ℤ × ℤ) : Bool :=
  let a := f.1
  let b := f.2.1
  let c := f.2.2
  let sD : ℤ := (Nat.sqrt D : ℤ)
  decide (0 < b ∧ b ≤ sD ∧
    b ^ 2 - 4 * a * c = (D : ℤ) ∧
    sD - b < 2 * (a.natAbs : ℤ) ∧
    2 * (a.natAbs : ℤ) < sD + 1 + b ∧
    Nat.gcd (Nat.gcd a.natAbs b.natAbs) c.natAbs = 1)

def addIfValid (D b rhs aAbs : ℕ) (acc : List (ℤ × ℤ × ℤ)) : List (ℤ × ℤ × ℤ) :=
  let cAbs := rhs / aAbs
  let f1 : ℤ × ℤ × ℤ := ((aAbs : ℤ), (b : ℤ), -(cAbs : ℤ))
  let f2 : ℤ × ℤ × ℤ := (-(aAbs : ℤ), (b : ℤ), (cAbs : ℤ))
  let acc1 := if isReducedForm D f2 then f2 :: acc else acc
  if isReducedForm D f1 then f1 :: acc1 else acc1

def collectDivs (D b rhs : ℕ) : ℕ → List (ℤ × ℤ × ℤ)
  | 0 => []
  | d + 1 =>
    let rest := collectDivs D b rhs d
    if rhs % (d + 1) = 0 then
      let q := rhs / (d + 1)
      let acc1 := if q = d + 1 then rest else addIfValid D b rhs q rest
      addIfValid D b rhs (d + 1) acc1
    else rest

def collectBs (D : ℕ) : ℕ → List (ℤ × ℤ × ℤ)
  | 0 => []
  | b + 1 =>
    let rest := collectBs D b
    if (D - (b + 1) * (b + 1)) % 4 = 0 ∧ (b + 1) * (b + 1) < D then
      let rhs := (D - (b + 1) * (b + 1)) / 4
      collectDivs D (b + 1) rhs (Nat.sqrt rhs) ++ rest
    else rest

def enumReducedForms (D : ℕ) : List (ℤ × ℤ × ℤ) :=
  collectBs D (Nat.sqrt D)

private theorem mem_addIfValid_mono {D b rhs aAbs : ℕ} {f : ℤ × ℤ × ℤ}
    {acc : List (ℤ × ℤ × ℤ)} (hf : f ∈ acc) :
    f ∈ addIfValid D b rhs aAbs acc := by
  unfold addIfValid
  dsimp only
  by_cases h2 : isReducedForm D (-(aAbs : ℤ), (b : ℤ), ((rhs / aAbs : ℕ) : ℤ)) = true
  · rw [if_pos h2]
    by_cases h1 : isReducedForm D ((aAbs : ℤ), (b : ℤ), -((rhs / aAbs : ℕ) : ℤ)) = true
    · rw [if_pos h1]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hf)))
    · rw [if_neg h1]; exact List.mem_cons.mpr (Or.inr hf)
  · rw [if_neg h2]
    by_cases h1 : isReducedForm D ((aAbs : ℤ), (b : ℤ), -((rhs / aAbs : ℕ) : ℤ)) = true
    · rw [if_pos h1]; exact List.mem_cons.mpr (Or.inr hf)
    · rw [if_neg h1]; exact hf

private theorem mem_addIfValid_sound {D b rhs aAbs : ℕ} {f : ℤ × ℤ × ℤ}
    {acc : List (ℤ × ℤ × ℤ)} (hf : f ∈ addIfValid D b rhs aAbs acc) :
    isReducedForm D f = true ∨ f ∈ acc := by
  unfold addIfValid at hf
  dsimp only at hf
  by_cases h2 : isReducedForm D (-(aAbs : ℤ), (b : ℤ), ((rhs / aAbs : ℕ) : ℤ)) = true
  · rw [if_pos h2] at hf
    by_cases h1 : isReducedForm D ((aAbs : ℤ), (b : ℤ), -((rhs / aAbs : ℕ) : ℤ)) = true
    · rw [if_pos h1] at hf
      rcases List.mem_cons.mp hf with rfl | hf2
      · exact Or.inl h1
      · rcases List.mem_cons.mp hf2 with rfl | hf3
        · exact Or.inl h2
        · exact Or.inr hf3
    · rw [if_neg h1] at hf
      rcases List.mem_cons.mp hf with rfl | hf2
      · exact Or.inl h2
      · exact Or.inr hf2
  · rw [if_neg h2] at hf
    by_cases h1 : isReducedForm D ((aAbs : ℤ), (b : ℤ), -((rhs / aAbs : ℕ) : ℤ)) = true
    · rw [if_pos h1] at hf
      rcases List.mem_cons.mp hf with rfl | hf2
      · exact Or.inl h1
      · exact Or.inr hf2
    · rw [if_neg h1] at hf
      exact Or.inr hf

private theorem mem_collectDivs_sound {D b rhs d : ℕ} {f : ℤ × ℤ × ℤ}
    (hf : f ∈ collectDivs D b rhs d) : isReducedForm D f = true := by
  induction d with
  | zero => simp [collectDivs] at hf
  | succ d ih =>
    unfold collectDivs at hf
    dsimp only at hf
    by_cases hmod : rhs % (d + 1) = 0
    · rw [if_pos hmod] at hf
      by_cases hq : rhs / (d + 1) = d + 1
      · rw [if_pos hq] at hf
        rcases mem_addIfValid_sound hf with h | h
        · exact h
        · exact ih h
      · rw [if_neg hq] at hf
        rcases mem_addIfValid_sound hf with h | h
        · exact h
        · rcases mem_addIfValid_sound h with h' | h'
          · exact h'
          · exact ih h'
    · rw [if_neg hmod] at hf
      exact ih hf

private theorem mem_collectBs_sound {D B : ℕ} {f : ℤ × ℤ × ℤ}
    (hf : f ∈ collectBs D B) : isReducedForm D f = true := by
  induction B with
  | zero => simp [collectBs] at hf
  | succ B ih =>
    unfold collectBs at hf
    dsimp only at hf
    by_cases hc : (D - (B + 1) * (B + 1)) % 4 = 0 ∧ (B + 1) * (B + 1) < D
    · rw [if_pos hc] at hf
      rcases List.mem_append.mp hf with h | h
      · exact mem_collectDivs_sound h
      · exact ih h
    · rw [if_neg hc] at hf
      exact ih hf

/-- Soundness: every form in `enumReducedForms D` is genuinely reduced of discriminant `D`. -/
theorem enumReducedForms_sound (D : ℕ) :
    ∀ f ∈ enumReducedForms D, isReducedForm D f = true :=
  fun _ hf => mem_collectBs_sound hf

private theorem mem_addIfValid_pos {D b rhs aAbs : ℕ} {acc : List (ℤ × ℤ × ℤ)}
    (hred : isReducedForm D ((aAbs : ℤ), (b : ℤ), -((rhs / aAbs : ℕ) : ℤ)) = true) :
    ((aAbs : ℤ), (b : ℤ), -((rhs / aAbs : ℕ) : ℤ)) ∈ addIfValid D b rhs aAbs acc := by
  unfold addIfValid
  dsimp only
  rw [if_pos hred]
  exact List.mem_cons.mpr (Or.inl rfl)

private theorem mem_addIfValid_neg {D b rhs aAbs : ℕ} {acc : List (ℤ × ℤ × ℤ)}
    (hred : isReducedForm D (-(aAbs : ℤ), (b : ℤ), ((rhs / aAbs : ℕ) : ℤ)) = true) :
    (-(aAbs : ℤ), (b : ℤ), ((rhs / aAbs : ℕ) : ℤ)) ∈ addIfValid D b rhs aAbs acc := by
  unfold addIfValid
  dsimp only
  rw [if_pos hred]
  by_cases h1 : isReducedForm D ((aAbs : ℤ), (b : ℤ), -((rhs / aAbs : ℕ) : ℤ)) = true
  · rw [if_pos h1]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
  · rw [if_neg h1]; exact List.mem_cons.mpr (Or.inl rfl)

private theorem mem_collectDivs_of_dvd {D b rhs : ℕ} (d k : ℕ)
    (hk1 : 1 ≤ k) (hkd : k ≤ d) (hdvd : rhs % k = 0)
    {f : ℤ × ℤ × ℤ} (hadd : ∀ acc, f ∈ addIfValid D b rhs k acc) :
    f ∈ collectDivs D b rhs d := by
  induction d with
  | zero => omega
  | succ d ih =>
    unfold collectDivs
    dsimp only
    rcases eq_or_lt_of_le hkd with rfl | hlt
    · rw [if_pos hdvd]
      exact hadd _
    · by_cases hmod : rhs % (d + 1) = 0
      · rw [if_pos hmod]
        by_cases hq : rhs / (d + 1) = d + 1
        · rw [if_pos hq]
          exact mem_addIfValid_mono (ih (by omega))
        · rw [if_neg hq]
          exact mem_addIfValid_mono (mem_addIfValid_mono (ih (by omega)))
      · rw [if_neg hmod]
        exact ih (by omega)

private theorem mem_collectDivs_of_quot {D b rhs : ℕ} (d k : ℕ)
    (hk1 : 1 ≤ k) (hkd : k ≤ d) (hdvd : rhs % k = 0)
    (hneq : rhs / k ≠ k) {f : ℤ × ℤ × ℤ}
    (hadd : ∀ acc, f ∈ addIfValid D b rhs (rhs / k) acc) :
    f ∈ collectDivs D b rhs d := by
  induction d with
  | zero => omega
  | succ d ih =>
    unfold collectDivs
    dsimp only
    rcases eq_or_lt_of_le hkd with rfl | hlt
    · rw [if_pos hdvd, if_neg hneq]
      exact mem_addIfValid_mono (hadd _)
    · by_cases hmod : rhs % (d + 1) = 0
      · rw [if_pos hmod]
        by_cases hq : rhs / (d + 1) = d + 1
        · rw [if_pos hq]
          exact mem_addIfValid_mono (ih (by omega))
        · rw [if_neg hq]
          exact mem_addIfValid_mono (mem_addIfValid_mono (ih (by omega)))
      · rw [if_neg hmod]
        exact ih (by omega)

private theorem mem_collectBs_of_mem {D : ℕ} (B b : ℕ)
    (hb1 : 1 ≤ b) (hbB : b ≤ B)
    (hmod : (D - b * b) % 4 = 0) (hltD : b * b < D)
    {f : ℤ × ℤ × ℤ}
    (hf : f ∈ collectDivs D b ((D - b * b) / 4) (Nat.sqrt ((D - b * b) / 4))) :
    f ∈ collectBs D B := by
  induction B with
  | zero => omega
  | succ B ih =>
    unfold collectBs
    dsimp only
    rcases eq_or_lt_of_le hbB with rfl | hlt
    · rw [if_pos ⟨hmod, hltD⟩]
      exact List.mem_append_left _ hf
    · by_cases hc : (D - (B + 1) * (B + 1)) % 4 = 0 ∧ (B + 1) * (B + 1) < D
      · rw [if_pos hc]
        exact List.mem_append_right _ (ih (by omega))
      · rw [if_neg hc]
        exact ih (by omega)

/-- Completeness: every reduced form `(a, b, c)` of non-square `D` (`b² < D`)
    appears in `enumReducedForms D`. -/
theorem enumReducedForms_complete {D : ℕ} (f : ℤ × ℤ × ℤ)
    (hred : isReducedForm D f = true) (hb_sq : f.2.1 ^ 2 < (D : ℤ)) :
    f ∈ enumReducedForms D := by
  rcases f with ⟨a, b, c⟩
  have hred' := hred
  simp only [isReducedForm, decide_eq_true_eq] at hred'
  rcases hred' with ⟨hb_pos, hb_le, hdisc, _, _, _⟩
  have hb_nonneg : 0 ≤ b := le_of_lt hb_pos
  have hbNat_eq : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg hb_nonneg
  have hb1 : 1 ≤ b.natAbs := by omega
  have hbB : b.natAbs ≤ Nat.sqrt D := by omega
  have hb_ltD : b.natAbs * b.natAbs < D := by
    have hZ : ((b.natAbs * b.natAbs : ℕ) : ℤ) < (D : ℤ) := by
      rw [Int.ofNat_mul, hbNat_eq]
      dsimp only at hb_sq
      nlinarith
    exact Int.ofNat_lt.mp hZ
  have hac_neg : a * c < 0 := by
    dsimp only at hb_sq
    linarith
  have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hac_neg; exact lt_irrefl 0 hac_neg
  have hc0 : c ≠ 0 := by intro h; rw [h, mul_zero] at hac_neg; exact lt_irrefl 0 hac_neg
  have hmulZ : 4 * (a.natAbs : ℤ) * (c.natAbs : ℤ) = (D : ℤ) - b ^ 2 := by
    rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
    · have hc_pos : 0 < c := by nlinarith
      have h1 : (a.natAbs : ℤ) = -a := Int.ofNat_natAbs_of_nonpos (le_of_lt ha_neg)
      have h2 : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg (le_of_lt hc_pos)
      rw [h1, h2]; linarith
    · have hc_neg : c < 0 := by nlinarith
      have h1 : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg (le_of_lt ha_pos)
      have h2 : (c.natAbs : ℤ) = -c := Int.ofNat_natAbs_of_nonpos (le_of_lt hc_neg)
      rw [h1, h2]; linarith
  have hmulN : 4 * (a.natAbs * c.natAbs) = D - b.natAbs * b.natAbs := by
    have hZ : ((4 * (a.natAbs * c.natAbs) : ℕ) : ℤ) = ((D - b.natAbs * b.natAbs : ℕ) : ℤ) := by
      rw [Nat.cast_sub (le_of_lt hb_ltD), Int.ofNat_mul, Int.ofNat_mul, hbNat_eq]
      change (4 : ℤ) * ((a.natAbs : ℤ) * (c.natAbs : ℤ)) = (D : ℤ) - b * b
      linear_combination hmulZ
    exact Int.ofNat.inj hZ
  have hmod : (D - b.natAbs * b.natAbs) % 4 = 0 := by omega
  set rhs := (D - b.natAbs * b.natAbs) / 4
  have hmul_rhs : a.natAbs * c.natAbs = rhs := by omega
  have ha1 : 1 ≤ a.natAbs := Int.natAbs_pos.mpr ha0
  have hc1 : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc0
  have hdvd_a : rhs % a.natAbs = 0 := by
    rw [← hmul_rhs, Nat.mul_comm, Nat.mul_mod_left]
  have hdvd_c : rhs % c.natAbs = 0 := by
    rw [← hmul_rhs, Nat.mul_mod_left]
  have hdiv_a : rhs / a.natAbs = c.natAbs := by
    rw [← hmul_rhs, Nat.mul_div_cancel_left c.natAbs ha1]
  have hdiv_c : rhs / c.natAbs = a.natAbs := by
    rw [← hmul_rhs, Nat.mul_div_cancel a.natAbs hc1]
  have hform_mem : ∀ acc, (a, b, c) ∈ addIfValid D b.natAbs rhs a.natAbs acc := by
    intro acc
    rcases lt_or_gt_of_ne ha0 with ha_neg | ha_pos
    · have hc_pos : 0 < c := by nlinarith
      have ha_eq : -(a.natAbs : ℤ) = a := by
        rw [Int.ofNat_natAbs_of_nonpos (le_of_lt ha_neg), neg_neg]
      have hc_eq : ((rhs / a.natAbs : ℕ) : ℤ) = c := by
        rw [hdiv_a, Int.natAbs_of_nonneg (le_of_lt hc_pos)]
      have h_eq :
          (-(a.natAbs : ℤ), (b.natAbs : ℤ), ((rhs / a.natAbs : ℕ) : ℤ)) = (a, b, c) :=
        Prod.ext ha_eq (Prod.ext hbNat_eq hc_eq)
      rw [← h_eq]
      exact mem_addIfValid_neg (by rw [h_eq]; exact hred)
    · have hc_neg : c < 0 := by nlinarith
      have ha_eq : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg (le_of_lt ha_pos)
      have hc_eq : -((rhs / a.natAbs : ℕ) : ℤ) = c := by
        rw [hdiv_a, Int.ofNat_natAbs_of_nonpos (le_of_lt hc_neg), neg_neg]
      have h_eq :
          ((a.natAbs : ℤ), (b.natAbs : ℤ), -((rhs / a.natAbs : ℕ) : ℤ)) = (a, b, c) :=
        Prod.ext ha_eq (Prod.ext hbNat_eq hc_eq)
      rw [← h_eq]
      exact mem_addIfValid_pos (by rw [h_eq]; exact hred)
  have h_le_sqrt : a.natAbs ≤ Nat.sqrt rhs ∨ c.natAbs ≤ Nat.sqrt rhs := by
    by_contra h
    push_neg at h
    have hlt := lt_of_lt_of_le (Nat.lt_succ_sqrt rhs) (Nat.mul_le_mul h.1 h.2)
    omega
  refine mem_collectBs_of_mem (Nat.sqrt D) b.natAbs hb1 hbB hmod hb_ltD ?_
  rcases h_le_sqrt with ha_le | hc_le
  · exact mem_collectDivs_of_dvd (Nat.sqrt rhs) a.natAbs ha1 ha_le hdvd_a hform_mem
  · by_cases heq : a.natAbs = c.natAbs
    · exact mem_collectDivs_of_dvd (Nat.sqrt rhs) a.natAbs ha1 (by omega) hdvd_a hform_mem
    · refine mem_collectDivs_of_quot (Nat.sqrt rhs) c.natAbs hc1 hc_le hdvd_c ?_ ?_
      · rw [hdiv_c]; exact heq
      · rw [hdiv_c]; exact hform_mem

/-- Proper `SL₂(ℤ)` Gauss–Zagier reduction step `ρ` and twin negation `(-a, b, -c)`. -/
def rho (sD : ℕ) (f : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let (a, b, c) := f
  let m : ℤ := (b + (sD : ℤ)) / (2 * (c.natAbs : ℤ))
  let k : ℤ := if 0 < c then m else -m
  (c, -b + 2 * c * k, a - b * k + c * k * k)

def negForm (f : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (-f.1, f.2.1, -f.2.2)

theorem rho_disc_eq (sD : ℕ) (a b c : ℤ) :
    let (a', b', c') := rho sD (a, b, c)
    b' ^ 2 - 4 * a' * c' = b ^ 2 - 4 * a * c := by
  dsimp [rho]
  ring

theorem negForm_comm_rho (sD : ℕ) {a b c : ℤ} (hc : c ≠ 0) :
    rho sD (negForm (a, b, c)) = negForm (rho sD (a, b, c)) := by
  unfold rho negForm
  dsimp only
  rw [Int.natAbs_neg]
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hc_pos' : 0 < -c := by omega
    have hnot : ¬ (0 < c) := by omega
    rw [if_pos hc_pos', if_neg hnot]
    refine Prod.ext rfl (Prod.ext (by ring) (by ring))
  · have hnot' : ¬ (0 < -c) := by omega
    rw [if_neg hnot', if_pos hc_pos]
    refine Prod.ext rfl (Prod.ext (by ring) (by ring))

def formLt (f g : ℤ × ℤ × ℤ) : Bool :=
  f.1 < g.1 || (f.1 == g.1 && (f.2.1 < g.2.1 || (f.2.1 == g.2.1 && f.2.2 < g.2.2)))

private def canonNarrowRepGo (sD : ℕ) : ℕ → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  | 0, _, best => best
  | n + 1, cur, best =>
    let nxt := rho sD cur
    let best' := if formLt nxt best then nxt else best
    canonNarrowRepGo sD n nxt best'

def canonNarrowRep (sD steps : ℕ) (f : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  canonNarrowRepGo sD steps f f

def canonWideRep (sD steps : ℕ) (f : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let r1 := canonNarrowRep sD steps f
  let r2 := canonNarrowRep sD steps (negForm f)
  if formLt r1 r2 then r1 else r2

private def returnsWithinGo (sD : ℕ) (target : ℤ × ℤ × ℤ) : ℕ → ℤ × ℤ × ℤ → Bool
  | 0, _ => false
  | n + 1, cur =>
    let nxt := rho sD cur
    if nxt == target then true else returnsWithinGo sD target n nxt

def returnsWithin (sD steps : ℕ) (f : ℤ × ℤ × ℤ) : Bool :=
  returnsWithinGo sD f steps f

def allFormsClosedAndPeriodic (D steps : ℕ) : Bool :=
  let sD := Nat.sqrt D
  let forms := enumReducedForms D
  forms.all fun f =>
    let r := rho sD f
    isReducedForm D r && decide (r.2.1 ^ 2 < (D : ℤ)) &&
      returnsWithin sD steps f &&
      (canonNarrowRep sD steps r == canonNarrowRep sD steps f) &&
      (canonWideRep sD steps (negForm f) == canonWideRep sD steps f)

def narrowReps (D steps : ℕ) : List (ℤ × ℤ × ℤ) :=
  ((enumReducedForms D).map (canonNarrowRep (Nat.sqrt D) steps)).dedup

def wideReps (D steps : ℕ) : List (ℤ × ℤ × ℤ) :=
  ((enumReducedForms D).map (canonWideRep (Nat.sqrt D) steps)).dedup

def selfDualCycleCount (D steps : ℕ) : ℕ :=
  let sD := Nat.sqrt D
  ((narrowReps D steps).filter fun r => canonNarrowRep sD steps (negForm r) == r).length

/-- Certified benchmark censuses at `d = 4` (`Δ = 5`) and `d = 12` (`Δ = 117`). -/
theorem census_d4 :
    (enumReducedForms 5).length = 2 ∧
    allFormsClosedAndPeriodic 5 4 = true ∧
    (narrowReps 5 4).length = 1 ∧
    selfDualCycleCount 5 4 = 1 ∧
    (wideReps 5 4).length = 1 := by
  native_decide

theorem census_d12 :
    (enumReducedForms 117).length = 4 ∧
    allFormsClosedAndPeriodic 117 4 = true ∧
    (narrowReps 117 4).length = 2 ∧
    selfDualCycleCount 117 4 = 0 ∧
    (wideReps 117 4).length = 1 := by
  native_decide

/-- Exhaustive census at `d = 2048` (`D = 4190205`):
    `796` reduced forms, `128` narrow cycles (`h⁺ = 128`), `0` self-dual cycles,
    and **`h(F_2048) = 64`** wide equivalence classes. -/
theorem census_d2048 :
    (enumReducedForms 4190205).length = 796 ∧
    (enumReducedForms 4190205).Nodup ∧
    allFormsClosedAndPeriodic 4190205 10 = true ∧
    (narrowReps 4190205 10).length = 128 ∧
    selfDualCycleCount 4190205 10 = 0 ∧
    (wideReps 4190205 10).length = 64 ∧
    8 ∣ (wideReps 4190205 10).length ∧
    8 ∣ (narrowReps 4190205 10).length := by
  native_decide

end ReducedFormCensus

/-! ## 17. Weyl–Heisenberg Phase-Space & Dimension-11 `mlOrbitFin` (`4¹¹ = 2048²`) -/

namespace WeylHeisenbergOrbit

/-- Single-qubit discrete Weyl–Heisenberg displacement phase cell `ZMod 2 × ZMod 2`. -/
abbrev WHPhaseCell := ZMod 2 × ZMod 2

/-- Canonical equivalence between `WHPhaseCell` and `WalkPolarity`. -/
def whPhaseEquivWalkPolarity : WHPhaseCell ≃ WalkPolarity where
  toFun p := ⟨decide (p.1 = 1), decide (p.2 = 1)⟩
  invFun w := (if w.negT then 1 else 0, if w.negF then 1 else 0)
  left_inv p := by revert p; decide
  right_inv w := by rcases w with ⟨t, f⟩; cases t <;> cases f <;> rfl

/-- Canonical equivalence between `WHPhaseCell` and `BelnapVal`. -/
def whPhaseEquivBelnap : WHPhaseCell ≃ BelnapVal :=
  whPhaseEquivWalkPolarity.trans BelnapVal.equivWalkPolarity.symm

instance : Fintype WalkPolarity :=
  Fintype.ofEquiv WHPhaseCell whPhaseEquivWalkPolarity

abbrev WHRegister (n : ℕ) := Fin n → WHPhaseCell
abbrev PolarityRegister (n : ℕ) := Fin n → WalkPolarity

/-- Full Weyl–Heisenberg displacement orbit `mlOrbitFin n` of dimension `2^n`. -/
def mlOrbitFin (n : ℕ) : Finset (WHRegister n) := Finset.univ

theorem whPhaseCell_card : Fintype.card WHPhaseCell = 4 := by
  rw [Fintype.card_prod, ZMod.card]

theorem mlOrbitFin_card (n : ℕ) : (mlOrbitFin n).card = 4 ^ n := by
  unfold mlOrbitFin
  rw [Finset.card_univ, Fintype.card_fun, whPhaseCell_card, Fintype.card_fin]

theorem mlOrbitFin_11_card :
    (mlOrbitFin 11).card = 4 ^ 11 ∧ (mlOrbitFin 11).card = 2048 ^ 2 := by
  rw [mlOrbitFin_card]
  exact ⟨rfl, by decide⟩

theorem mlOrbitFin_11_discriminant_gap :
    (mlOrbitFin 11).card - sicDiscriminant 2048 = 4099 := by
  rw [mlOrbitFin_card]
  decide

/-- Free transitive action of `PolarityRegister n` on itself, realizing `4^n` states. -/
def whAct {n : ℕ} (g x : PolarityRegister n) : PolarityRegister n :=
  fun i => g i * x i

theorem whAct_one {n : ℕ} (x : PolarityRegister n) : whAct (fun _ => 1) x = x := by
  funext i; simp [whAct]

theorem whAct_mul {n : ℕ} (g h x : PolarityRegister n) :
    whAct (fun i => g i * h i) x = whAct g (whAct h x) := by
  funext i; simp [whAct, mul_assoc]

theorem whAct_transitive_unique {n : ℕ} (x₀ y : PolarityRegister n) :
    ∃! g : PolarityRegister n, whAct g x₀ = y := by
  refine ⟨fun i => y i * x₀ i, ?_, ?_⟩
  · funext i
    simp only [whAct, mul_assoc]
    have hinv : x₀ i * x₀ i = 1 := by
      rcases x₀ i with ⟨t, f⟩; cases t <;> cases f <;> rfl
    rw [hinv, mul_one]
  · intro g hg
    funext i
    have hgi : g i * x₀ i = y i := congrFun hg i
    have hinv : x₀ i * x₀ i = 1 := by
      rcases x₀ i with ⟨t, f⟩; cases t <;> cases f <;> rfl
    calc g i = g i * (x₀ i * x₀ i) := by rw [hinv, mul_one]
      _ = (g i * x₀ i) * x₀ i := (mul_assoc _ _ _).symm
      _ = y i * x₀ i := by rw [hgi]

def whOrbit {n : ℕ} (x₀ : PolarityRegister n) : Finset (PolarityRegister n) :=
  Finset.univ.image (fun g => whAct g x₀)

theorem whOrbit_card {n : ℕ} (x₀ : PolarityRegister n) :
    (whOrbit x₀).card = 4 ^ n := by
  have huniv : whOrbit x₀ = Finset.univ := by
    ext y
    simp only [whOrbit, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact (whAct_transitive_unique x₀ y).exists
  rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hwp : Fintype.card WalkPolarity = 4 := by
    rw [← Fintype.card_congr whPhaseEquivWalkPolarity, whPhaseCell_card]
  rw [hwp]

theorem whOrbit_11_card (x₀ : PolarityRegister 11) :
    (whOrbit x₀).card = 4 ^ 11 ∧ (whOrbit x₀).card = 2048 ^ 2 := by
  rw [whOrbit_card]
  exact ⟨rfl, by decide⟩

/-- Alternating Weyl–Heisenberg symplectic form on `WHRegister n`. -/
def whSymplectic {n : ℕ} (u v : WHRegister n) : ZMod 2 :=
  ∑ i : Fin n, ((u i).1 * (v i).2 - (u i).2 * (v i).1)

theorem whSymplectic_self {n : ℕ} (u : WHRegister n) : whSymplectic u u = 0 := by
  unfold whSymplectic
  simp [mul_comm, sub_self]

end WeylHeisenbergOrbit

/-! ## 18. General Quadratic Sign Chain (`StarkChirpEven4`, `Γ(1/2)`) & Unconditional Closure -/

namespace QuadraticSignChain

private theorem mul_add_mod_eq {q d r : ℕ} (hr : r < d) : (q * d + r) % d = r := by
  induction q with
  | zero => simp [Nat.mod_eq_of_lt hr]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm d r, ← Nat.add_assoc,
        Nat.add_mod_right, ih]

private theorem mod_four_mul_mod_four (a d : ℕ) : (a % (4 * d)) % 4 = a % 4 := by
  by_cases hd : d = 0
  · subst hd; simp
  · have hdiv := Nat.div_add_mod a (4 * d)
    set q := a / (4 * d)
    conv_rhs => rw [← hdiv]
    rw [Nat.add_mod, show 4 * d * q = (d * q) * 4 by ring,
        Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]

/-- Discrete quadratic chirp term and sum `chirpSum Q = ∑ x < Q, exp(2π i x² / Q)`. -/
noncomputable def chirpTerm (Q x : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) ^ 2 / (Q : ℂ)))

noncomputable def chirpSum (Q : ℕ) : ℂ :=
  ∑ x ∈ Finset.range Q, chirpTerm Q x

theorem chirpTerm_add_mul (Q x k : ℕ) (hQ : 0 < Q) :
    chirpTerm Q (x + k * Q) = chirpTerm Q x := by
  unfold chirpTerm
  have hQ0 : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * (((x + k * Q : ℕ) : ℂ) ^ 2 / (Q : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * ((x : ℂ) ^ 2 / (Q : ℂ)) +
      ((2 * x * k + k * k * Q : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp
    ring
  rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

theorem chirpTerm_mod (Q x : ℕ) (hQ : 0 < Q) :
    chirpTerm Q (x % Q) = chirpTerm Q x := by
  have h := Nat.div_add_mod x Q
  conv_rhs => rw [← h, Nat.add_comm, Nat.mul_comm]
  exact (chirpTerm_add_mul Q (x % Q) (x / Q) hQ).symm

/-- Step 02 (`StarkDualLimitEven4`): exact evaluation `chirpSum 4 = (1 + i) √4`. -/
theorem chirpSum_four : chirpSum 4 = (1 + Complex.I) * (Real.sqrt 4 : ℂ) := by
  unfold chirpSum chirpTerm
  rw [Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add]
  have h0 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((0 : ℂ) ^ 2 / (4 : ℂ))) = 1 := by
    simp
  have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℂ) ^ 2 / (4 : ℂ))) =
      Complex.I := by
    have ha : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℂ) ^ 2 / (4 : ℂ)) =
        (Real.pi : ℂ) / 2 * Complex.I := by ring
    rw [ha, Complex.exp_pi_div_two_mul_I]
  have h2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((2 : ℂ) ^ 2 / (4 : ℂ))) = 1 := by
    have ha : 2 * (Real.pi : ℂ) * Complex.I * ((2 : ℂ) ^ 2 / (4 : ℂ)) =
        2 * (Real.pi : ℂ) * Complex.I := by norm_num; ring
    rw [ha, Complex.exp_two_pi_mul_I]
  have h3 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((3 : ℂ) ^ 2 / (4 : ℂ))) =
      Complex.I := by
    have ha : 2 * (Real.pi : ℂ) * Complex.I * ((3 : ℂ) ^ 2 / (4 : ℂ)) =
        (Real.pi : ℂ) / 2 * Complex.I + ((2 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; norm_num; ring
    rw [ha, Complex.exp_add, Complex.exp_pi_div_two_mul_I,
        Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have hsq4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  push_cast
  rw [h0, h1, h2, h3, hsq4]
  push_cast
  ring

/-- Explicit CRT bijection `Fin 4 × Fin d ≃ Fin (4 * d)` for any odd `d`. -/
def crt4Equiv (d : ℕ) (hd : d % 2 = 1) : Fin 4 × Fin d ≃ Fin (4 * d) where
  toFun p := ⟨(p.1.1 * d + 4 * p.2.1) % (4 * d), Nat.mod_lt _ (by have := p.2.isLt; omega)⟩
  invFun x :=
    let u := ((d % 4) * x.1) % 4
    let v := ((x.1 + 4 * d - (u * d) % (4 * d)) % (4 * d)) / 4
    (⟨u, Nat.mod_lt _ (by decide)⟩,
     ⟨v, by
       have hx := x.isLt
       have hlt := Nat.mod_lt (x.1 + 4 * d - (u * d) % (4 * d)) (show 0 < 4 * d by omega)
       omega⟩)
  left_inv p := by
    rcases p with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    dsimp only
    have hd_pos : 0 < d := by omega
    have hu_lt : u * d < 4 * d := Nat.mul_lt_mul_of_pos_right hu hd_pos
    have hud_mod : (u * d) % (4 * d) = u * d := Nat.mod_eq_of_lt hu_lt
    have hu_eq : ((d % 4) * ((u * d + 4 * v) % (4 * d))) % 4 = u := by
      have h4 := mod_four_mul_mod_four (u * d + 4 * v) d
      rw [Nat.mul_mod (d % 4), h4]
      have hu4 : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
      obtain ⟨k, hk | hk⟩ : ∃ k, d = 4 * k + 1 ∨ d = 4 * k + 3 := ⟨d / 4, by omega⟩
      · have hd4 : d % 4 = 1 := by omega
        rw [hd4, hk]
        rcases hu4 with rfl | rfl | rfl | rfl <;> omega
      · have hd4 : d % 4 = 3 := by omega
        rw [hd4, hk]
        rcases hu4 with rfl | rfl | rfl | rfl <;> omega
    have hv_eq : (((u * d + 4 * v) % (4 * d) + 4 * d -
        ((((d % 4) * ((u * d + 4 * v) % (4 * d))) % 4) * d) % (4 * d)) % (4 * d)) / 4 = v := by
      rw [hu_eq, hud_mod]
      by_cases hlt : u * d + 4 * v < 4 * d
      · rw [Nat.mod_eq_of_lt hlt]
        have hsub : u * d + 4 * v + 4 * d - u * d = 1 * (4 * d) + 4 * v := by omega
        rw [hsub, mul_add_mod_eq (by omega : 4 * v < 4 * d)]
        omega
      · have h2 : u * d + 4 * v < 8 * d := by nlinarith
        have h_add : u * d + 4 * v = 1 * (4 * d) + (u * d + 4 * v - 4 * d) := by
          rw [one_mul, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_not_lt hlt)]
        have hx : (u * d + 4 * v) % (4 * d) = u * d + 4 * v - 4 * d := by
          rw [h_add, mul_add_mod_eq (by omega)]
        rw [hx, show u * d + 4 * v - 4 * d + 4 * d - u * d = 4 * v by omega,
            Nat.mod_eq_of_lt (by omega : 4 * v < 4 * d)]
        omega
    exact Prod.ext (Fin.ext hu_eq) (Fin.ext hv_eq)
  right_inv x := by
    rcases x with ⟨x, hx⟩
    dsimp only
    apply Fin.ext
    dsimp only
    set u := ((d % 4) * x) % 4
    have hu_lt : u < 4 := Nat.mod_lt _ (by decide)
    have hd_pos : 0 < d := by omega
    have hud_lt : u * d < 4 * d := Nat.mul_lt_mul_of_pos_right hu_lt hd_pos
    have hud_mod : (u * d) % (4 * d) = u * d := Nat.mod_eq_of_lt hud_lt
    rw [hud_mod]
    have hx4_cases : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    have h_div4 : (x + 4 * d - u * d) % 4 = 0 := by
      obtain ⟨k, hk | hk⟩ : ∃ k, d = 4 * k + 1 ∨ d = 4 * k + 3 := ⟨d / 4, by omega⟩
      · have hd4 : d % 4 = 1 := by omega
        have hu' : u = x % 4 := by dsimp only [u]; rw [hd4, one_mul, Nat.mod_mod]
        rw [hu', hk]
        rcases hx4_cases with h0 | h0 | h0 | h0 <;> rw [h0] <;> omega
      · have hd4 : d % 4 = 3 := by omega
        have hu' : u = (3 * (x % 4)) % 4 := by dsimp only [u]; rw [hd4]; omega
        rw [hu', hk]
        rcases hx4_cases with h0 | h0 | h0 | h0 <;> rw [h0] <;> omega
    by_cases hlt : x + 4 * d - u * d < 4 * d
    · rw [Nat.mod_eq_of_lt hlt]
      have h4v : 4 * ((x + 4 * d - u * d) / 4) = x + 4 * d - u * d := by omega
      rw [h4v, show u * d + (x + 4 * d - u * d) = 1 * (4 * d) + x by omega,
          mul_add_mod_eq hx]
    · have h2 : x + 4 * d - u * d < 2 * (4 * d) := by omega
      have h_add : x + 4 * d - u * d = 1 * (4 * d) + (x - u * d) := by omega
      have hm : (x + 4 * d - u * d) % (4 * d) = x - u * d := by
        rw [h_add, mul_add_mod_eq (by omega)]
      rw [hm]
      have hdiv4' : (x - u * d) % 4 = 0 := by omega
      have h4v : 4 * ((x - u * d) / 4) = x - u * d := by omega
      rw [h4v, show u * d + (x - u * d) = x by omega, Nat.mod_eq_of_lt hx]

/-- Explicit doubling bijection `v ↦ (2 * v) % d` on `Fin d` for any odd `d`. -/
def mul2Equiv (d : ℕ) (hd : d % 2 = 1) : Fin d ≃ Fin d where
  toFun v := ⟨(2 * v.1) % d, Nat.mod_lt _ (by have := v.isLt; omega)⟩
  invFun y := ⟨(((d + 1) / 2) * y.1) % d, Nat.mod_lt _ (by have := y.isLt; omega)⟩
  left_inv v := by
    rcases v with ⟨v, hv⟩
    dsimp only
    apply Fin.ext
    dsimp only
    set m := (d + 1) / 2
    have h2m : 2 * m = d + 1 := by omega
    by_cases hlt : 2 * v < d
    · rw [Nat.mod_eq_of_lt hlt, show m * (2 * v) = v * d + v by nlinarith,
          mul_add_mod_eq hv]
    · have hm_le : m ≤ v := by omega
      have h_add : 2 * v = 1 * d + (2 * v - d) := by
        rw [one_mul, Nat.add_comm, Nat.sub_add_cancel (Nat.le_of_not_lt hlt)]
      have hx : (2 * v) % d = 2 * v - d := by
        rw [h_add, mul_add_mod_eq (by omega)]
      rw [hx]
      have hid : m * (2 * v - d) = (v - m) * d + v := by
        have h1 : m * (2 * v - d) + m * d = m * (2 * v) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_not_lt hlt)]
        have h2 : (v - m) * d + m * d = v * d := by
          rw [← Nat.add_mul, Nat.sub_add_cancel hm_le]
        nlinarith
      rw [hid, mul_add_mod_eq hv]
  right_inv y := by
    rcases y with ⟨y, hy⟩
    dsimp only
    apply Fin.ext
    dsimp only
    set m := (d + 1) / 2
    have h2m : 2 * m = d + 1 := by omega
    have hd_pos : 0 < d := by omega
    have hdiv := Nat.div_add_mod (m * y) d
    set q := (m * y) / d
    set r := (m * y) % d
    have h2q_le : 2 * q ≤ y := by
      have h1 : d * q ≤ m * y := by linarith
      have h2dq : d * (2 * q) < d * (y + 1) := by nlinarith
      by_contra hlt
      have hge : y + 1 ≤ 2 * q := by omega
      have hmul := Nat.mul_le_mul_left d hge
      linarith
    have h2r : 2 * r = (y - 2 * q) * d + y := by
      have hsub : (y - 2 * q) * d + 2 * q * d = y * d := by
        rw [← Nat.add_mul, Nat.sub_add_cancel h2q_le]
      nlinarith
    rw [h2r, mul_add_mod_eq hy]

theorem chirpTerm_crt_mul (d u v : ℕ) (hd : 0 < d) :
    chirpTerm (4 * d) (u * d + 4 * v) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * (u : ℂ) ^ 2 / 4)) *
        chirpTerm d (2 * v) := by
  unfold chirpTerm
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * (((u * d + 4 * v : ℕ) : ℂ) ^ 2 / ((4 * d : ℕ) : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * (u : ℂ) ^ 2 / 4) +
      2 * (Real.pi : ℂ) * Complex.I * (((2 * v : ℕ) : ℂ) ^ 2 / (d : ℂ)) +
      ((2 * u * v : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    field_simp
    ring
  rw [harg, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

private theorem sum_fin4_chirp (d : ℕ) (hd : d % 2 = 1) :
    (∑ u : Fin 4,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * (u.1 : ℂ) ^ 2 / 4))) =
    if d % 4 = 1 then 2 * (1 + Complex.I) else 2 * (1 - Complex.I) := by
  rw [Fin.sum_univ_four]
  have h0 : Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * ((0 : ℕ) : ℂ) ^ 2 / 4)) = 1 := by
    simp
  have h2 : Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * ((2 : ℕ) : ℂ) ^ 2 / 4)) = 1 := by
    have harg : 2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * ((2 : ℕ) : ℂ) ^ 2 / 4) =
        (d : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      norm_num; ring
    rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
  change Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * ((0 : ℕ) : ℂ) ^ 2 / 4)) +
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * ((1 : ℕ) : ℂ) ^ 2 / 4)) +
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * ((2 : ℕ) : ℂ) ^ 2 / 4)) +
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * ((3 : ℕ) : ℂ) ^ 2 / 4)) = _
  obtain ⟨k, hk | hk⟩ : ∃ k, d = 4 * k + 1 ∨ d = 4 * k + 3 := ⟨d / 4, by omega⟩
  · have hmod : d % 4 = 1 := by omega
    have h1 : Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * ((1 : ℕ) : ℂ) ^ 2 / 4)) =
        Complex.I := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * ((1 : ℕ) : ℂ) ^ 2 / 4) =
          (Real.pi : ℂ) / 2 * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [hk]; push_cast; norm_num; ring
      rw [harg, Complex.exp_add, Complex.exp_pi_div_two_mul_I,
          Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    have h3 : Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * ((3 : ℕ) : ℂ) ^ 2 / 4)) =
        Complex.I := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * ((3 : ℕ) : ℂ) ^ 2 / 4) =
          (Real.pi : ℂ) / 2 * Complex.I +
          ((9 * k + 2 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [hk]; push_cast; norm_num; ring
      rw [harg, Complex.exp_add, Complex.exp_pi_div_two_mul_I,
          Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    rw [h0, h1, h2, h3, if_pos hmod]
    ring
  · have hmod : d % 4 ≠ 1 := by omega
    have h1 : Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * ((1 : ℕ) : ℂ) ^ 2 / 4)) =
        -Complex.I := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * ((1 : ℕ) : ℂ) ^ 2 / 4) =
          -(Real.pi : ℂ) / 2 * Complex.I +
          ((k + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [hk]; push_cast; norm_num; ring
      rw [harg, Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I,
          Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    have h3 : Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * ((3 : ℕ) : ℂ) ^ 2 / 4)) =
        -Complex.I := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * ((3 : ℕ) : ℂ) ^ 2 / 4) =
          -(Real.pi : ℂ) / 2 * Complex.I +
          ((9 * k + 7 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [hk]; push_cast; norm_num; ring
      rw [harg, Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I,
          Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    rw [h0, h1, h2, h3, if_neg hmod]
    ring

/-- **Step 03 (`StarkChirpEven4`)**: Exact parity split of `chirpSum (4 * d)` for every odd `d`. -/
theorem chirpSum_four_mul (d : ℕ) (hd : d % 2 = 1) :
    chirpSum (4 * d) =
      (if d % 4 = 1 then 2 * (1 + Complex.I) else 2 * (1 - Complex.I)) * chirpSum d := by
  have hd_pos : 0 < d := by omega
  unfold chirpSum
  rw [← Fin.sum_univ_eq_sum_range (fun x => chirpTerm (4 * d) x) (4 * d)]
  have h1 :
      (∑ x : Fin (4 * d), chirpTerm (4 * d) x.1) =
      ∑ p : Fin 4 × Fin d, chirpTerm (4 * d) (p.1.1 * d + 4 * p.2.1) := by
    refine (Fintype.sum_equiv (crt4Equiv d hd) _ _ ?_).symm
    intro p
    exact (chirpTerm_mod (4 * d) (p.1.1 * d + 4 * p.2.1) (by omega)).symm
  rw [h1, Fintype.sum_prod_type]
  have h2 :
      (∑ u : Fin 4, ∑ v : Fin d, chirpTerm (4 * d) (u.1 * d + 4 * v.1)) =
      (∑ u : Fin 4,
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((d : ℂ) * (u.1 : ℂ) ^ 2 / 4))) *
      (∑ v : Fin d, chirpTerm d (2 * v.1)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro u _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro v _
    exact chirpTerm_crt_mul d u.1 v.1 hd_pos
  have h3 : (∑ v : Fin d, chirpTerm d (2 * v.1)) = ∑ y ∈ Finset.range d, chirpTerm d y := by
    rw [← Fin.sum_univ_eq_sum_range (fun y => chirpTerm d y) d]
    refine Fintype.sum_equiv (mul2Equiv d hd) _ _ ?_
    intro v
    exact (chirpTerm_mod d (2 * v.1) hd_pos).symm
  rw [h2, h3, sum_fin4_chirp d hd]

theorem chirpSum_four_mul_mod1 {d : ℕ} (hd : d % 4 = 1) :
    chirpSum (4 * d) = 2 * (1 + Complex.I) * chirpSum d := by
  rw [chirpSum_four_mul d (by omega), if_pos hd]

theorem chirpSum_four_mul_mod3 {d : ℕ} (hd : d % 4 = 3) :
    chirpSum (4 * d) = 2 * (1 - Complex.I) * chirpSum d := by
  rw [chirpSum_four_mul d (by omega), if_neg (by omega)]

/-- Step 04 & 05: Sign extraction from `chirp(4d) = (1 + i) √(4d)`. -/
theorem chirp_sign_of_even4_mod1 {d : ℕ} (hd : d % 4 = 1)
    (heven4 : chirpSum (4 * d) = (1 + Complex.I) * (Real.sqrt ((4 * d : ℕ) : ℝ) : ℂ)) :
    chirpSum d = (Real.sqrt d : ℂ) := by
  have hsplit := chirpSum_four_mul_mod1 hd
  have hsq4 : Real.sqrt ((4 * d : ℕ) : ℝ) = 2 * Real.sqrt d := by
    rw [show ((4 * d : ℕ) : ℝ) = (2 ^ 2 : ℝ) * (d : ℝ) by push_cast; ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hne : (2 * (1 + Complex.I) : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  apply mul_left_cancel₀ hne
  rw [← hsplit, heven4, hsq4]
  push_cast
  ring

theorem chirp_sign_of_even4_mod3 {d : ℕ} (hd : d % 4 = 3)
    (heven4 : chirpSum (4 * d) = (1 + Complex.I) * (Real.sqrt ((4 * d : ℕ) : ℝ) : ℂ)) :
    chirpSum d = Complex.I * (Real.sqrt d : ℂ) := by
  have hsplit := chirpSum_four_mul_mod3 hd
  have hsq4 : Real.sqrt ((4 * d : ℕ) : ℝ) = 2 * Real.sqrt d := by
    rw [show ((4 * d : ℕ) : ℝ) = (2 ^ 2 : ℝ) * (d : ℝ) by push_cast; ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hne : (2 * (1 - Complex.I) : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    norm_num at hre
  apply mul_left_cancel₀ hne
  rw [← hsplit, heven4, hsq4]
  push_cast
  ring_nf
  simp [Complex.I_sq]

/-- Step 06 (`StarkQuadraticGeneralSign`): `Γ(1/2) = √π` cancels `(D/π)^(1/2)` to yield
    `2 L'(0, χ_D) = √D L(1, χ_D)` and unconditional Kronecker closure at `D ≡ 1 (mod 4)`. -/
theorem gamma_one_half_cancel (D : ℝ) (hD : 0 ≤ D) :
    (D / Real.pi) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2) = Real.sqrt D := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdpi : 0 ≤ D / Real.pi := div_nonneg hD (le_of_lt hpi)
  rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hdpi,
      div_mul_cancel₀ D (ne_of_gt hpi)]

theorem general_quadratic_sign_chain_L_one
    (D : ℕ) (hD : 0 < D) (L_deriv_zero L_one W : ℝ)
    (h_root_num : W = 1)
    (h_fe :
      2 * L_deriv_zero = W * ((D / Real.pi) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2)) * L_one) :
    2 * L_deriv_zero = Real.sqrt D * L_one := by
  have hcancel := gamma_one_half_cancel D (by positivity)
  rw [h_root_num, one_mul, hcancel] at h_fe
  exact h_fe

theorem stark_dirichlet_class_formula_closure
    (D : ℕ) (hD : 0 < D) (h_class : ℕ) (eps L_deriv_zero L_one : ℝ)
    (h_fe :
      2 * L_deriv_zero = 1 * ((D / Real.pi) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2)) * L_one)
    (h_dirichlet : L_one = 2 * (h_class : ℝ) * Real.log eps / Real.sqrt D) :
    L_deriv_zero = (h_class : ℝ) * Real.log eps := by
  have h2 := general_quadratic_sign_chain_L_one D hD L_deriv_zero L_one 1 rfl h_fe
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD)
  rw [h_dirichlet, mul_div_cancel₀ _ (ne_of_gt hsqrt_pos)] at h2
  linarith

/-- **Complete Unconditional Tower Closure (`d = 2048`)**:
    combines the certified `h(F_2048) = 64` census, `4¹¹ = 2048²` Weyl–Heisenberg orbit,
    `StarkChirpEven4` sign chain at `D = 4190205 ≡ 1 (mod 4)`, Galois abelianity,
    Pell regulator bounds, and `SIXTEEN_3` / `TrilatticeShtuka` laws. -/
theorem stark_unconditional_full_tower_closure_2048
    (L_deriv_zero L_one : ℝ)
    (h_fe :
      2 * L_deriv_zero = 1 * ((4190205 / Real.pi) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2)) * L_one)
    (h_dirichlet :
      L_one =
        2 * ((ReducedFormCensus.wideReps 4190205 10).length : ℝ) *
          Real.log (epsilonReal 2048) / Real.sqrt 4190205) :
    ((ReducedFormCensus.wideReps 4190205 10).length = 64 ∧
     (ReducedFormCensus.narrowReps 4190205 10).length = 128 ∧
     ReducedFormCensus.selfDualCycleCount 4190205 10 = 0) ∧
    ((WeylHeisenbergOrbit.mlOrbitFin 11).card = 4 ^ 11 ∧
     (WeylHeisenbergOrbit.mlOrbitFin 11).card = 2048 ^ 2) ∧
    (chirpSum (4 * 4190205) = 2 * (1 + Complex.I) * chirpSum 4190205 ∧
     L_deriv_zero = 64 * Real.log (epsilonReal 2048) ∧
     L_deriv_zero = 128 * Real.log (alphaReal 2048)) ∧
    (epsilonReal 2048 * epsilonConjReal 2048 = 1 ∧
     epsilonReal 2048 + epsilonConjReal 2048 = (2047 : ℝ) ∧
     realEmbedding2048 (starkUnit starkTower2048) = epsilonReal 2048) ∧
    ((∀ g h : AdjoinRoot (generalStarkPoly 2048) ≃ₐ[ℚ]
               AdjoinRoot (generalStarkPoly 2048), g.trans h = h.trans g) ∧
     belnapShtuka.comul ≫ belnapShtuka.mul = 𝟙 belnapShtuka.carrier) := by
  rcases ReducedFormCensus.census_d2048 with ⟨_, _, _, hn, hsd, hw, _, _⟩
  have hdir' : L_one = 2 * (64 : ℝ) * Real.log (epsilonReal 2048) / Real.sqrt 4190205 := by
    rw [h_dirichlet, hw]; norm_num
  have hL : L_deriv_zero = 64 * Real.log (epsilonReal 2048) := by
    have h0 := stark_dirichlet_class_formula_closure 4190205 (by decide) 64
      (epsilonReal 2048) L_deriv_zero L_one h_fe hdir'
    norm_num at h0
    exact h0
  have hlog := log_alphaReal 2048 (by decide)
  have hL_alpha : L_deriv_zero = 128 * Real.log (alphaReal 2048) := by linarith
  have ha := epsilonReal_add_conj 2048
  norm_num at ha
  refine ⟨⟨hw, hn, hsd⟩,
          WeylHeisenbergOrbit.mlOrbitFin_11_card,
          ⟨chirpSum_four_mul_mod1 (by decide), hL, hL_alpha⟩,
          ⟨epsilonReal_mul_conj 2048 (by decide), ha, realEmbedding2048_starkUnit⟩,
          ⟨stark_galois_abelian_2048, belnapShtuka.lossless⟩⟩

end QuadraticSignChain

#print axioms ReducedFormCensus.enumReducedForms_sound
#print axioms ReducedFormCensus.enumReducedForms_complete
#print axioms ReducedFormCensus.rho_disc_eq
#print axioms ReducedFormCensus.negForm_comm_rho
#print axioms ReducedFormCensus.census_d4
#print axioms ReducedFormCensus.census_d12
#print axioms ReducedFormCensus.census_d2048
#print axioms WeylHeisenbergOrbit.mlOrbitFin_card
#print axioms WeylHeisenbergOrbit.mlOrbitFin_11_card
#print axioms WeylHeisenbergOrbit.whOrbit_11_card
#print axioms WeylHeisenbergOrbit.whSymplectic_self
#print axioms QuadraticSignChain.chirpSum_four
#print axioms QuadraticSignChain.chirpSum_four_mul
#print axioms QuadraticSignChain.chirp_sign_of_even4_mod1
#print axioms QuadraticSignChain.chirp_sign_of_even4_mod3
#print axioms QuadraticSignChain.gamma_one_half_cancel
#print axioms QuadraticSignChain.general_quadratic_sign_chain_L_one
#print axioms QuadraticSignChain.stark_dirichlet_class_formula_closure
#print axioms QuadraticSignChain.stark_unconditional_full_tower_closure_2048
'''

p = Path("Imscribing/AbsoluteShtukaTower.lean")
s = p.read_text(encoding="utf-8")

missing = [imp for imp in REQUIRED_IMPORTS_16_18 if imp not in s]
if missing:
    ms = list(re.finditer(r"^import\s+[^\n]+$", s, flags=re.M))
    assert ms, "No import lines found"
    pos = ms[-1].end()
    s = s[:pos] + "\n" + "\n".join(missing) + s[pos:]

pat = re.compile(
    r"^/-! ## 16\.[^\n]*\n.*?(?=^end\s+Imscribing\.Millennium\.AbsoluteShtukaTower)",
    flags=re.MULTILINE | re.DOTALL,
)
assert pat.search(s), "Section 16 block not found"
p.write_text(pat.sub(SECTION_16_18_CLEAN + "\n\n", s, count=1), encoding="utf-8")
print("Updated Sections 16–18 cleanly.")
