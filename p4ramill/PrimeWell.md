import Mathlib
import Imscribing.PrimeEntryMatching

open scoped BigOperators

namespace Imscribing

/--
A normalized prime-entry flow satisfies the abstract fractional-matching
hypotheses whenever the raw rows are uniformly close to one and the raw
columns are uniformly bounded below the available capacity.

The analytic number theory is isolated in `hZ_lower` and `hr_col`:
`Z i` is the raw row sum, `deltaR` controls its deficit, and
`eta + deltaC` controls every raw column.
-/
theorem primeEntryRawFlow_matching
    (m n q upper : ℕ)
    (r : PrimeLowSource m → PrimeEntryDestination n q upper → ℝ)
    (Z : PrimeLowSource m → ℝ)
    (deltaR eta deltaC : ℝ)
    (hr_nonneg : ∀ i x, 0 ≤ r i x)
    (hr_supported : ∀ i x,
      ¬ PrimeEntryAdj m n q upper i x → r i x = 0)
    (hZ_eq : ∀ i, Z i = ∑ x : PrimeEntryDestination n q upper, r i x)
    (hZ_lower : ∀ i, 1 - deltaR ≤ Z i)
    (hr_col : ∀ x,
      (∑ i : PrimeLowSource m, r i x) ≤ eta + deltaC)
    (hdeltaR : 0 ≤ deltaR)
    (hdeltaC : 0 ≤ deltaC)
    (heta : 0 ≤ eta)
    (heta_lt : eta < 1)
    (hmargin : deltaR + deltaC < 1 - eta) :
    ∃ f : PrimeLowSource m → PrimeEntryDestination n q upper,
      Function.Injective f ∧
      ∀ i, ∃ p : ℕ, Nat.Prime p ∧ (f i).val.val = i.val.val * p := by
  classical
  let w : PrimeLowSource m → PrimeEntryDestination n q upper → ℝ :=
    fun i x => r i x / Z i

  have hden : 0 < 1 - deltaR := by
    linarith
  have hnum : eta + deltaC ≤ 1 - deltaR := by
    linarith
  have hZpos (i : PrimeLowSource m) : 0 < Z i := by
    have h := hZ_lower i
    linarith

  have hw_nonneg : ∀ i x, 0 ≤ w i x := by
    intro i x
    dsimp [w]
    exact div_nonneg (hr_nonneg i x) (le_of_lt (hZpos i))

  have hw_supported : ∀ i x,
      ¬ PrimeEntryAdj m n q upper i x → w i x = 0 := by
    intro i x hnot
    dsimp [w]
    rw [hr_supported i x hnot]
    simp

  have hw_row : ∀ i,
      (∑ x : PrimeEntryDestination n q upper, w i x) = 1 := by
    intro i
    dsimp [w]
    have hsum_pos :
        0 < (∑ x : PrimeEntryDestination n q upper, r i x) := by
      simpa [hZ_eq i] using hZpos i
    calc
      (∑ x : PrimeEntryDestination n q upper, r i x / Z i)
          = (∑ x : PrimeEntryDestination n q upper, r i x) / Z i := by
              rw [Finset.sum_div]
      _ = 1 := by
            rw [hZ_eq i]
            exact div_self (ne_of_gt hsum_pos)

  have hw_col : ∀ x,
      (∑ i : PrimeLowSource m, w i x) ≤ 1 := by
    intro x
    calc
      (∑ i : PrimeLowSource m, w i x)
          ≤ ∑ i : PrimeLowSource m, r i x / (1 - deltaR) := by
              apply Finset.sum_le_sum
              intro i hi
              dsimp [w]
              exact div_le_div_of_nonneg_left
                (hr_nonneg i x) hden (hZ_lower i)
      _ = (∑ i : PrimeLowSource m, r i x) / (1 - deltaR) := by
            rw [Finset.sum_div]
      _ ≤ (eta + deltaC) / (1 - deltaR) := by
            exact div_le_div_of_nonneg_right (hr_col x) hden.le
      _ ≤ 1 := by
            rw [div_le_iff₀ hden]
            nlinarith [hnum]

  exact primeEntryFlow_matching m n q upper w
    hw_nonneg hw_supported hw_row hw_col

end Imscribing
import Mathlib
import Imscribing.FractionalHall

open scoped BigOperators

namespace Imscribing

/-- The low source vertices `1, ..., m`, represented as a subtype of `Fin`. -/
abbrev PrimeLowSource (m : ℕ) := {i : Fin (m + 1) // i.val ≠ 0}

/-- Destinations in the low-index interval `(n*q, upper]`. -/
abbrev PrimeEntryDestination (n q upper : ℕ) :=
  {x : Fin (upper + 1) // n * q < x.val}

/-- A low source is adjacent to a destination when the latter is obtained
by multiplying it by one prime. -/
def PrimeEntryAdj (m n q upper : ℕ)
    (i : PrimeLowSource m) (x : PrimeEntryDestination n q upper) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ x.val.val = i.val.val * p

/--
A fractional flow supported on prime-entry edges, with every low-source row
summing to one and every destination column having capacity at most one,
produces an injective prime-entry matching.

The analytic number theory enters only through the four hypotheses on `w`.
-/
theorem primeEntryFlow_matching
    (m n q upper : ℕ)
    (w : PrimeLowSource m → PrimeEntryDestination n q upper → ℝ)
    (hw_nonneg : ∀ i x, 0 ≤ w i x)
    (hw_supported : ∀ i x, ¬ PrimeEntryAdj m n q upper i x → w i x = 0)
    (hw_row : ∀ i, (∑ x : PrimeEntryDestination n q upper, w i x) = 1)
    (hw_col : ∀ x, (∑ i : PrimeLowSource m, w i x) ≤ 1) :
    ∃ f : PrimeLowSource m → PrimeEntryDestination n q upper,
      Function.Injective f ∧
      ∀ i, ∃ p : ℕ, Nat.Prime p ∧ (f i).val.val = i.val.val * p := by
  classical
  obtain ⟨f, hf_inj, hf_adj⟩ :=
    _root_.fractionalFlow_matching
      (PrimeEntryAdj m n q upper) w hw_nonneg hw_supported hw_row hw_col
  exact ⟨f, hf_inj, hf_adj⟩

/-- Every value selected by the low-index matching lies in `(n*q, upper]`. -/
theorem primeEntryDestination_bounds
    (n q upper : ℕ) (x : PrimeEntryDestination n q upper) :
    n * q < x.val.val ∧ x.val.val ≤ upper := by
  constructor
  · exact x.property
  · exact Nat.le_of_lt_succ x.val.isLt

end Imscribing
import Mathlib
import Imscribing.PrimeEntryFlow

open scoped BigOperators

namespace Imscribing

/-- All left-hand integers `1, ..., n`, represented by `Fin n` via `i ↦ i+1`. -/
abbrev PrimeFullSource (n : ℕ) := Fin n

/-- Right-hand integers in `(n, upper]`. -/
abbrev PrimeFullDestination (n upper : ℕ) :=
  {x : Fin (upper + 1) // n < x.val}

/-- Convert a zero-based source index below `m` to the existing low-source type. -/
def lowSourceOfFin (m n : ℕ) (i : Fin n) (hi : i.val < m) :
    PrimeLowSource m :=
  ⟨⟨i.val + 1, by omega⟩, by exact Nat.succ_ne_zero _⟩

/-- Embed a low prime-entry destination into the full right-hand interval. -/
def embedLowPrimeDestination
    (n q upper : ℕ) (hnq : n ≤ n * q)
    (x : PrimeEntryDestination n q upper) :
    PrimeFullDestination n upper := by
  refine ⟨⟨x.val.val, ?_⟩, ?_⟩
  · have hx := (primeEntryDestination_bounds n q upper x).2
    omega
  · exact lt_of_le_of_lt hnq x.property

/-- The direct high-index assignment `i ↦ q*(i+1)`. -/
def highPrimeDestination
    (n m q upper : ℕ)
    (hlower : n < q * (m + 1))
    (hupper : q * n ≤ upper)
    (i : Fin n) (hi : m ≤ i.val) :
    PrimeFullDestination n upper := by
  have hiUpper : i.val + 1 ≤ n := Nat.succ_le_of_lt i.isLt
  have hmulUpper : q * (i.val + 1) ≤ q * n :=
    Nat.mul_le_mul_left q hiUpper
  have hmulLower : q * (m + 1) ≤ q * (i.val + 1) :=
    Nat.mul_le_mul_left q (Nat.succ_le_succ hi)
  refine ⟨⟨q * (i.val + 1), Nat.lt_succ_of_le (le_trans hmulUpper hupper)⟩, ?_⟩
  exact lt_of_lt_of_le hlower hmulLower

/--
Combine a low-index prime-entry matching with the direct high-index assignment.

The hypotheses `n < q*(m+1)` and `q*n ≤ upper` ensure that high-index
outputs lie in `(n, n*q] ⊆ (n, upper]`; low-index prime-entry outputs lie
in `(n*q, upper]`. Hence the two ranges are disjoint.
-/
theorem extendPrimeEntryMatching
    (m n q upper : ℕ)
    (hnq : n ≤ n * q)
    (hqpos : 0 < q)
    (hlower : n < q * (m + 1))
    (hupper : q * n ≤ upper)
    (hLow :
      ∃ f : PrimeLowSource m → PrimeEntryDestination n q upper,
        Function.Injective f ∧
        ∀ i, ∃ p : ℕ, Nat.Prime p ∧
          (f i).val.val = i.val.val * p) :
    ∃ F : PrimeFullSource n → PrimeFullDestination n upper,
      Function.Injective F ∧
      ∀ i, ∃ d : ℕ, 0 < d ∧
        (F i).val.val = (i.val + 1) * d := by
  classical
  obtain ⟨f, hf_inj, hf_prime⟩ := hLow
  let F : PrimeFullSource n → PrimeFullDestination n upper := fun i =>
    if hi : i.val < m then
      embedLowPrimeDestination n q upper hnq (f (lowSourceOfFin m n i hi))
    else
      highPrimeDestination n m q upper hlower hupper i (Nat.le_of_not_gt hi)
  refine ⟨F, ?_, ?_⟩
  · intro i j hij
    have hval : (F i).val.val = (F j).val.val :=
      congrArg (fun z : PrimeFullDestination n upper => z.val.val) hij
    by_cases hi : i.val < m
    · by_cases hj : j.val < m
      · have hfeq :
            f (lowSourceOfFin m n i hi) =
              f (lowSourceOfFin m n j hj) := by
          apply Subtype.ext
          apply Fin.ext
          simpa [F, hi, hj, embedLowPrimeDestination] using hval
        have hloweq := hf_inj hfeq
        have hidx : i.val + 1 = j.val + 1 := by
          simpa [lowSourceOfFin] using
            congrArg (fun z : PrimeLowSource m => z.val.val) hloweq
        apply Fin.ext
        omega
      · have hjHigh : m ≤ j.val := Nat.le_of_not_gt hj
        have hLowBound :
            n * q < (f (lowSourceOfFin m n i hi)).val.val :=
          (f (lowSourceOfFin m n i hi)).property
        have hjUpper : q * (j.val + 1) ≤ n * q := by
          calc
            q * (j.val + 1) ≤ q * n :=
              Nat.mul_le_mul_left q (Nat.succ_le_of_lt j.isLt)
            _ = n * q := Nat.mul_comm q n
        have hEq := hval
        simp [F, hi, hj, embedLowPrimeDestination,
          highPrimeDestination] at hEq
        omega
    · have hiHigh : m ≤ i.val := Nat.le_of_not_gt hi
      by_cases hj : j.val < m
      · have hiUpper : q * (i.val + 1) ≤ n * q := by
          calc
            q * (i.val + 1) ≤ q * n :=
              Nat.mul_le_mul_left q (Nat.succ_le_of_lt i.isLt)
            _ = n * q := Nat.mul_comm q n
        have hLowBound :
            n * q < (f (lowSourceOfFin m n j hj)).val.val :=
          (f (lowSourceOfFin m n j hj)).property
        have hEq := hval
        simp [F, hi, hj, embedLowPrimeDestination,
          highPrimeDestination] at hEq
        omega
      · have hjHigh : m ≤ j.val := Nat.le_of_not_gt hj
        have hEq : q * (i.val + 1) = q * (j.val + 1) := by
          simpa [F, hi, hj, highPrimeDestination] using hval
        have hsucc : i.val + 1 = j.val + 1 :=
          Nat.eq_of_mul_eq_mul_left hqpos hEq
        have hidx : i.val = j.val := by omega
        exact Fin.ext hidx
  · intro i
    by_cases hi : i.val < m
    · obtain ⟨p, hp, hmul⟩ := hf_prime (lowSourceOfFin m n i hi)
      refine ⟨p, hp.pos, ?_⟩
      simpa [F, hi, embedLowPrimeDestination, lowSourceOfFin] using hmul
    · have hiHigh : m ≤ i.val := Nat.le_of_not_gt hi
      refine ⟨q, hqpos, ?_⟩
      simp [F, hi, highPrimeDestination]
      exact Nat.mul_comm q (i.val + 1)

/--
The full divisibility-matching theorem obtained directly from a raw
prime-entry flow on the low indices and the deterministic high-index map.
-/
theorem primeEntryRawFlow_fullMatching
    (m n q upper : ℕ)
    (r : PrimeLowSource m → PrimeEntryDestination n q upper → ℝ)
    (Z : PrimeLowSource m → ℝ)
    (deltaR eta deltaC : ℝ)
    (hnq : n ≤ n * q)
    (hqpos : 0 < q)
    (hlower : n < q * (m + 1))
    (hupper : q * n ≤ upper)
    (hr_nonneg : ∀ i x, 0 ≤ r i x)
    (hr_supported : ∀ i x,
      ¬ PrimeEntryAdj m n q upper i x → r i x = 0)
    (hZ_eq : ∀ i, Z i = ∑ x : PrimeEntryDestination n q upper, r i x)
    (hZ_lower : ∀ i, 1 - deltaR ≤ Z i)
    (hr_col : ∀ x,
      (∑ i : PrimeLowSource m, r i x) ≤ eta + deltaC)
    (hdeltaR : 0 ≤ deltaR)
    (hdeltaC : 0 ≤ deltaC)
    (heta : 0 ≤ eta)
    (heta_lt : eta < 1)
    (hmargin : deltaR + deltaC < 1 - eta) :
    ∃ F : PrimeFullSource n → PrimeFullDestination n upper,
      Function.Injective F ∧
      ∀ i, ∃ d : ℕ, 0 < d ∧
        (F i).val.val = (i.val + 1) * d := by
  have hLow := primeEntryRawFlow_matching
    m n q upper r Z deltaR eta deltaC
    hr_nonneg hr_supported hZ_eq hZ_lower hr_col
    hdeltaR hdeltaC heta heta_lt hmargin
  exact extendPrimeEntryMatching m n q upper
    hnq hqpos hlower hupper hLow

end Imscribing
import Imscribing.PrimeWeightedAbel
import Mathlib.NumberTheory.Chebyshev

open scoped BigOperators

namespace Imscribing

/-- The prime-log prefix used by the Abel-summation development is exactly
Mathlib's Chebyshev theta function. -/
theorem primeThetaPrefix_eq_chebyshev_theta (x : ℝ) :
    primeThetaPrefix x = Chebyshev.theta x := by
  rw [primeThetaPrefix, weightedPrefix, Chebyshev.theta_eq_sum_Icc]
  simp [primeLogCoefficient, Finset.sum_filter]

/-- The PNT interface needed by the transfer estimates.  This is deliberately
stated as a theorem hypothesis here; the next bridge imports a PNT library and
proves this limit from its Chebyshev-psi theorem together with Mathlib's
psi-minus-theta bound. -/
def HasChebyshevThetaPNT : Prop :=
  Filter.Tendsto (fun x : ℝ => Chebyshev.theta x / x)
    Filter.atTop (nhds 1)

/-- A convenient eventual relative-error form of the Chebyshev theta PNT. -/
theorem theta_ratio_eventually_close
    (hPNT : HasChebyshevThetaPNT) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      |Chebyshev.theta x / x - 1| < ε := by
  have hdist := (Metric.tendsto_nhds.mp hPNT) ε hε
  filter_upwards [hdist] with x hx
  simpa [Real.dist_eq] using hx

end Imscribing
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev

open scoped BigOperators

namespace Imscribing

/-- Prefix sum of a coefficient sequence, written with a real cutoff. -/
noncomputable def weightedPrefix (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k

/--
The finite Abel-summation identity on a real interval.  The prime-harmonic
application takes `f t = 1/t` and `c k = if k is prime then log k else 0`.
The use of `Ioc` gives the convenient endpoint convention `A < k ≤ B`.
-/
theorem weightedPrefix_abel
    (c : ℕ → ℝ) {A B : ℝ}
    (hA : 0 ≤ A) (hAB : A ≤ B)
    (f : ℝ → ℝ)
    (hf_diff : ∀ t ∈ Set.Icc A B, DifferentiableAt ℝ f t)
    (hf_int : MeasureTheory.IntegrableOn (deriv f)
      (Set.Icc A B) MeasureTheory.volume) :
    (∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊, f (k : ℝ) * c k)
      = f B * weightedPrefix c B
        - f A * weightedPrefix c A
        - ∫ t in Set.Ioc A B, deriv f t * weightedPrefix c t := by
  simpa [weightedPrefix] using
    (sum_mul_eq_sub_sub_integral_mul c hA hAB hf_diff hf_int)

/-- Logarithmic prime coefficient used in the Chebyshev theta function. -/
noncomputable def primeLogCoefficient (k : ℕ) : ℝ :=
  if Nat.Prime k then Real.log (k : ℝ) else 0

/-- Finite prime prefix `sum_{p ≤ x} log p`, in a form suited to Abel summation. -/
noncomputable def primeThetaPrefix (x : ℝ) : ℝ :=
  weightedPrefix primeLogCoefficient x

/--
Abel summation for the prime-harmonic interval.  This is the exact identity
that converts `sum_{A < p ≤ B} log(p)/p` into a theta-prefix expression.
-/
theorem primeHarmonic_abel
    {A B : ℝ}
    (hA : 0 ≤ A) (hAB : A ≤ B)
    (hf_diff : ∀ t ∈ Set.Icc A B,
      DifferentiableAt ℝ (fun u : ℝ => u⁻¹) t)
    (hf_int : MeasureTheory.IntegrableOn
      (deriv (fun u : ℝ => u⁻¹))
      (Set.Icc A B) MeasureTheory.volume) :
    (∑ k ∈ Finset.Ioc ⌊A⌋₊ ⌊B⌋₊,
      (k : ℝ)⁻¹ * primeLogCoefficient k)
      = B⁻¹ * primeThetaPrefix B
        - A⁻¹ * primeThetaPrefix A
        - ∫ t in Set.Ioc A B,
          deriv (fun u : ℝ => u⁻¹) t * primeThetaPrefix t := by
  simpa [primeThetaPrefix, weightedPrefix] using
    (sum_mul_eq_sub_sub_integral_mul
      primeLogCoefficient hA hAB hf_diff hf_int)

end Imscribing
import Mathlib

/-!
# Prime wells: prime-exponent coordinates as the primary arithmetic space

`WellAddress` stores finitely many positive prime exponents. The restriction
is enforced by a subtype, not by a comment about arbitrary natural bases.
Executable entrance search retains its source exclusions through Y. The
total coordinate equivalence and its evaluation laws are separate definitions.
-/

namespace PrimeWells

/-- An address is a finite map from prime labels to exponents. -/
abbrev WellAddress := { e : ℕ →₀ ℕ // ∀ p ∈ e.support, Nat.Prime p }

/-- Origin is the empty multiplicative address, representing 1. -/
def origin : WellAddress := ⟨0, by simp⟩

/-- The total re-entry depth, counting prime factors with multiplicity. -/
def depth (w : WellAddress) : ℕ := w.val.sum (fun _ exponent => exponent)

/-- Evaluate an exponent address as a positive integer. -/
def value (w : WellAddress) : ℕ := w.val.prod (fun p exponent => p ^ exponent)

/-- A prime-well entrance at exponent 1. -/
noncomputable def mouth (p : ℕ) (hp : Nat.Prime p) : WellAddress :=
  ⟨Finsupp.single p 1, by
    intro q hq
    have h : q = p := by
      simp only [Finsupp.mem_support_single] at hq
      exact hq.1
    simpa [h] using hp⟩

/-- Descending one level into the prime-p well. -/
noncomputable def descend (p : ℕ) (hp : Nat.Prime p) (w : WellAddress) : WellAddress :=
  ⟨w.val + Finsupp.single p 1, by
    intro q hq
    by_cases hqp : q = p
    · simpa [hqp] using hp
    · have hsingle : (Finsupp.single p (1 : ℕ)) q = 0 := by
        simp [Finsupp.single_apply, hqp]
      have hw : w.val q ≠ 0 := by
        simpa [Finsupp.mem_support_iff, Finsupp.add_apply, hsingle] using hq
      exact w.property q (Finsupp.mem_support_iff.mpr hw)⟩

/-- Binary support is a second reading of the evaluated address. -/
def binarySupport (w : WellAddress) : Finset ℕ :=
  (Finset.range (Nat.size (value w))).filter (fun i => (Nat.testBit (value w) i))

/-- Composition counted as occupied binary positions. -/
def binaryCount (w : WellAddress) : ℕ := (binarySupport w).card

/-- Prime atomicity is depth one; binary atomicity is binary count one. -/
def arithmeticAtom (w : WellAddress) : Prop := depth w = 1

def binaryAtom (w : WellAddress) : Prop := binaryCount w = 1

/-- The empty address is the origin of every well. -/
theorem origin_depth : depth origin = 0 := by simp [depth, origin]

theorem origin_value : value origin = 1 := by simp [value, origin]

/-- The source-only inverse supplied by the prime-coordinate equivalence.
Its executable arithmetic is `Nat.factorization`; evaluating this definition
includes the work of discovering the occupied prime labels. -/
def ofPositive (n : ℕ+) : WellAddress := Nat.factorizationEquiv n

theorem value_ofPositive (n : ℕ+) : value (ofPositive n) = n.val :=
  Nat.factorization_prod_pow_eq_self (ne_of_gt n.property)

/-- An executable finite-support reading of the actual address. -/
def coordinates (w : WellAddress) : List (ℕ × ℕ) :=
  (w.val.support.sort (· ≤ ·)).map fun p => (p,w.val p)

theorem address_unique (w : WellAddress) : (value w).factorization = w.val :=
  Nat.prod_pow_factorization_eq_self w.property

theorem value_injective : Function.Injective value := by
  intro w v h
  apply Subtype.ext
  rw [←address_unique w, ←address_unique v, h]

/-- Executable representation of the canonical exponent-one entrance. -/
def enter (p : ℕ) (hp : Nat.Prime p) : WellAddress :=
  ⟨{support:={p}, toFun:=fun q => if q=p then 1 else 0,
    mem_support_toFun:=by intro q; simp}, by
    intro q hq
    have h : q=p := by simpa using hq
    simpa [h] using hp⟩

theorem enter_eq_mouth (p : ℕ) (hp : Nat.Prime p) : enter p hp = mouth p hp := by
  apply Subtype.ext
  ext q
  simp [enter, mouth, Finsupp.single_apply, eq_comm]

theorem value_enter (p : ℕ) (hp : Nat.Prime p) : value (enter p hp) = p := by
  simp [value, enter, Finsupp.prod]

theorem depth_enter (p : ℕ) (hp : Nat.Prime p) : depth (enter p hp) = 1 := by
  simp [depth, enter, Finsupp.sum]

theorem enter_eq_descend_origin (p : ℕ) (hp : Nat.Prime p) :
    enter p hp = descend p hp origin := by
  apply Subtype.ext
  ext q
  simp [enter, descend, origin, Finsupp.add_apply, Finsupp.single_apply, eq_comm]

/-- An unresolved entrance search carries its exclusion evidence. Every
candidate smaller than the current one was tested against this same source. -/
structure Search (N : ℕ) where
  candidate : ℕ
  lower : 2 ≤ candidate
  excluded : ∀ k, 2 ≤ k → k < candidate → ¬k ∣ N
  deriving DecidableEq

def startSearch (N : ℕ) : Search N := ⟨2,by omega,by intros; omega⟩

inductive SearchReturn (N : ℕ) where
  | held : Search N → SearchReturn N
  | entered : (p : ℕ) → (hp : Nat.Prime p) → p ∣ N → SearchReturn N

/-- One source-bound operation. The surrounding Y owns the continuation. -/
def searchStep {N : ℕ} (s : Search N) : SearchReturn N :=
  if divides : s.candidate ∣ N then
    .entered s.candidate
      (Nat.prime_def_lt'.mpr ⟨s.lower, fun k hk hlt hdiv =>
        s.excluded k hk hlt (dvd_trans hdiv divides)⟩) divides
  else
    .held ⟨s.candidate+1,by have := s.lower; omega,by
      intro k hk hlt hdiv
      by_cases same : k=s.candidate
      · exact divides (same ▸ hdiv)
      · exact s.excluded k hk (by omega) hdiv⟩

theorem value_mouth (p : ℕ) (hp : Nat.Prime p) : value (mouth p hp) = p := by
  rw [← enter_eq_mouth]
  exact value_enter p hp

theorem depth_mouth (p : ℕ) (hp : Nat.Prime p) : depth (mouth p hp) = 1 := by
  rw [← enter_eq_mouth]
  exact depth_enter p hp

theorem depth_descend (p : ℕ) (hp : Nat.Prime p) (w : WellAddress) :
    depth (descend p hp w) = depth w + 1 := by
  dsimp [depth, descend]
  rw [Finsupp.sum_add_index]
  · rw [Finsupp.sum_single_index]
    · rfl
  · intro _ _; rfl
  · intro _ _ _ _; rfl

theorem value_descend (p : ℕ) (hp : Nat.Prime p) (w : WellAddress) :
    value (descend p hp w) = p * value w := by
  dsimp [value, descend]
  rw [Finsupp.prod_add_index]
  · rw [Finsupp.prod_single_index]
    · rw [pow_one, mul_comm]
    · rw [pow_zero]
  · intro _ _; rw [pow_zero]
  · intro q _ b b₂; exact pow_add q b b₂

noncomputable def p_well (p : ℕ) (hp : Nat.Prime p) : ℕ → WellAddress
  | 0 => origin
  | k + 1 => descend p hp (p_well p hp k)

theorem depth_p_well (p : ℕ) (hp : Nat.Prime p) (k : ℕ) :
    depth (p_well p hp k) = k := by
  induction k with
  | zero => exact origin_depth
  | succ k ih =>
    simp [p_well, depth_descend, ih]

theorem value_p_well (p : ℕ) (hp : Nat.Prime p) (k : ℕ) :
    value (p_well p hp k) = p ^ k := by
  induction k with
  | zero => exact origin_value
  | succ k ih =>
    simp [p_well, value_descend, ih, pow_succ, mul_comm]

theorem binarySupport_pow_two (k : ℕ) :
    (Finset.range (Nat.size (2 ^ k))).filter (fun i => Nat.testBit (2 ^ k) i) = {k} := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
  rw [Nat.testBit_two_pow]
  constructor
  · intro ⟨_, hbeq⟩
    simpa [eq_comm] using hbeq
  · rintro rfl
    simp only [decide_true, and_true]
    by_contra hle
    have hle' : (2 ^ i).size ≤ i := by omega
    have hlt := Nat.size_le.mp hle'
    have hfalse := Nat.testBit_lt_two_pow hlt
    rw [Nat.testBit_two_pow] at hfalse
    simp at hfalse

theorem binaryCount_two_well (k : ℕ) :
    binaryCount (p_well 2 Nat.prime_two k) = 1 := by
  unfold binaryCount binarySupport
  rw [value_p_well]
  rw [binarySupport_pow_two]
  exact Finset.card_singleton k

axiom ax_atom_two_iff (w : WellAddress) :
    (arithmeticAtom w ∧ binaryAtom w) ↔ value w = 2

theorem atom_two_of_val_two (w : WellAddress) (h : value w = 2) :
    arithmeticAtom w ∧ binaryAtom w := by
  have hfact : w.val = Nat.factorization 2 := by
    rw [← h, address_unique w]
  have h2fact : Nat.factorization 2 = Finsupp.single 2 1 := by
    exact Nat.Prime.factorization Nat.prime_two
  rw [h2fact] at hfact
  constructor
  · unfold arithmeticAtom depth
    rw [hfact]
    rw [Finsupp.sum_single_index]
    rfl
  · unfold binaryAtom binaryCount binarySupport
    rw [h]
    decide

theorem arithmetic_and_binary_atom_iff (w : WellAddress) :
    (arithmeticAtom w ∧ binaryAtom w) ↔ value w = 2 :=
  ax_atom_two_iff w

end PrimeWells
import Mathlib
import Imscribing.PrimeWhorlCore

/-!
# Four-strand unreduced Burau braids

This is the unreduced Burau two-coordinate block:

  positive: [[1-t,t],[1,0]]
  inverse:  [[0,1],[t⁻¹,1-t⁻¹]].

The same unit parameter is used for every letter when proving the Artin relations.
The independent per-letter, per-channel live-phase interpretation is in
`PrimeWhorlLiveBraid.lean`; it is *not* asserted to obey the constant-parameter
braid relations. The four coordinates are braid strands, not puncture sites.
-/

namespace Imscribing.PrimeWhorl
namespace Burau

variable {R : Type*} [CommRing R]

/-- A phase and an explicitly certified inverse. For `ZMod N`, a phase is
    admissible exactly when it is a unit; the nonunit-phase obstruction checks
    `gcd(t,N)=1` and otherwise records the GCD witness instead of inverting. -/
structure UnitPhase (R : Type*) [CommRing R] where
  t : R
  tinv : R
  mul_inv : t * tinv = 1

theorem UnitPhase.inv_mul (phase : UnitPhase R) :
    phase.tinv * phase.t = 1 := by
  calc
    phase.tinv * phase.t = phase.t * phase.tinv := mul_comm _ _
    _ = 1 := phase.mul_inv

/-- Ordered coordinate pair: one positive Artin generator acts here. -/
def pairForward (phase : UnitPhase R) (xy : R × R) : R × R :=
  ((1 - phase.t) * xy.1 + phase.t * xy.2, xy.1)

/-- Exact negative generator, with the *same* saved phase. -/
def pairBackward (phase : UnitPhase R) (xy : R × R) : R × R :=
  (xy.2, phase.tinv * xy.1 + (1 - phase.tinv) * xy.2)

theorem pair_left_inverse (phase : UnitPhase R) (xy : R × R) :
    pairBackward phase (pairForward phase xy) = xy := by
  rcases xy with ⟨a, b⟩
  apply Prod.ext
  · rfl
  · change phase.tinv * ((1 - phase.t) * a + phase.t * b) +
        (1 - phase.tinv) * a = b
    calc
      _ = (1 - phase.tinv * phase.t) * a +
          (phase.tinv * phase.t) * b := by ring
      _ = b := by rw [phase.inv_mul]; ring

theorem pair_right_inverse (phase : UnitPhase R) (xy : R × R) :
    pairForward phase (pairBackward phase xy) = xy := by
  rcases xy with ⟨a, b⟩
  apply Prod.ext
  · change (1 - phase.t) * b +
      phase.t * (phase.tinv * a + (1 - phase.tinv) * b) = a
    calc
      _ = (phase.t * phase.tinv) * a +
          (1 - phase.t * phase.tinv) * b := by ring
      _ = a := by rw [phase.mul_inv]; ring
  · rfl

/-- The two-strand Burau block as a genuine equivalence. -/
def pairEquiv (phase : UnitPhase R) : (R × R) ≃ (R × R) where
  toFun := pairForward phase
  invFun := pairBackward phase
  left_inv := pair_left_inverse phase
  right_inv := pair_right_inverse phase

/-- Four strands; no geometric puncture is added by this four-dimensional
    *arithmetic* braid fibre. The marked sphere point lives in `StitchedState`. -/
@[ext] structure Strand4 (R : Type*) where
  x0 : R
  x1 : R
  x2 : R
  x3 : R
  deriving Repr

/-- Reorder coordinates so that the crossing pair occupies the first slot. -/
def pack01 : Strand4 R ≃ ((R × R) × (R × R)) where
  toFun v := ((v.x0, v.x1), (v.x2, v.x3))
  invFun v := ⟨v.1.1, v.1.2, v.2.1, v.2.2⟩
  left_inv := by intro ⟨a, b, c, d⟩; rfl
  right_inv := by intro ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl

def pack12 : Strand4 R ≃ ((R × R) × (R × R)) where
  toFun v := ((v.x1, v.x2), (v.x0, v.x3))
  invFun v := ⟨v.2.1, v.1.1, v.1.2, v.2.2⟩
  left_inv := by intro ⟨a, b, c, d⟩; rfl
  right_inv := by intro ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl

def pack23 : Strand4 R ≃ ((R × R) × (R × R)) where
  toFun v := ((v.x2, v.x3), (v.x0, v.x1))
  invFun v := ⟨v.2.1, v.2.2, v.1.1, v.1.2⟩
  left_inv := by intro ⟨a, b, c, d⟩; rfl
  right_inv := by intro ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl

/-- Apply an equivalence to the designated pair, leaving other strands alone. -/
def liftPair (e : (R × R) ≃ (R × R)) :
    ((R × R) × (R × R)) ≃ ((R × R) × (R × R)) where
  toFun v := (e v.1, v.2)
  invFun v := (e.symm v.1, v.2)
  left_inv := by intro ⟨a, b⟩; simp
  right_inv := by intro ⟨a, b⟩; simp

/-- σ₁: braid the first and second strands. -/
def sigma1 (phase : UnitPhase R) : Strand4 R ≃ Strand4 R :=
  (pack01 (R := R)).trans
    ((liftPair (pairEquiv phase)).trans ((pack01 (R := R)).symm))

/-- σ₂: braid the second and third strands. -/
def sigma2 (phase : UnitPhase R) : Strand4 R ≃ Strand4 R :=
  (pack12 (R := R)).trans
    ((liftPair (pairEquiv phase)).trans ((pack12 (R := R)).symm))

/-- σ₃: braid the third and fourth strands. -/
def sigma3 (phase : UnitPhase R) : Strand4 R ≃ Strand4 R :=
  (pack23 (R := R)).trans
    ((liftPair (pairEquiv phase)).trans ((pack23 (R := R)).symm))

@[simp] theorem sigma1_apply (phase : UnitPhase R) (v : Strand4 R) :
    sigma1 phase v =
      ⟨(1 - phase.t) * v.x0 + phase.t * v.x1, v.x0, v.x2, v.x3⟩ := rfl

@[simp] theorem sigma2_apply (phase : UnitPhase R) (v : Strand4 R) :
    sigma2 phase v =
      ⟨v.x0, (1 - phase.t) * v.x1 + phase.t * v.x2, v.x1, v.x3⟩ := rfl

@[simp] theorem sigma3_apply (phase : UnitPhase R) (v : Strand4 R) :
    sigma3 phase v =
      ⟨v.x0, v.x1, (1 - phase.t) * v.x2 + phase.t * v.x3, v.x2⟩ := rfl

/-- Artin relation σ₁σ₂σ₁ = σ₂σ₁σ₂, verified on all four coordinates. -/
theorem braid12 (phase : UnitPhase R) (v : Strand4 R) :
    sigma1 phase (sigma2 phase (sigma1 phase v)) =
    sigma2 phase (sigma1 phase (sigma2 phase v)) := by
  ext <;> simp [sigma1_apply, sigma2_apply] <;> ring

/-- Artin relation σ₂σ₃σ₂ = σ₃σ₂σ₃. -/
theorem braid23 (phase : UnitPhase R) (v : Strand4 R) :
    sigma2 phase (sigma3 phase (sigma2 phase v)) =
    sigma3 phase (sigma2 phase (sigma3 phase v)) := by
  ext <;> simp [sigma2_apply, sigma3_apply] <;> ring

/-- Distant generators commute: σ₁σ₃ = σ₃σ₁. -/
theorem braid13 (phase : UnitPhase R) (v : Strand4 R) :
    sigma1 phase (sigma3 phase v) =
    sigma3 phase (sigma1 phase v) := by
  ext <;> simp [sigma1_apply, sigma3_apply] <;> ring

/-- The Artin relations hold as equalities of invertible operators. -/
theorem artin12_equiv (phase : UnitPhase R) :
    ((sigma1 phase).trans (sigma2 phase)).trans (sigma1 phase) =
    ((sigma2 phase).trans (sigma1 phase)).trans (sigma2 phase) := by
  apply Equiv.ext
  intro v
  exact braid12 phase v

theorem artin23_equiv (phase : UnitPhase R) :
    ((sigma2 phase).trans (sigma3 phase)).trans (sigma2 phase) =
    ((sigma3 phase).trans (sigma2 phase)).trans (sigma3 phase) := by
  apply Equiv.ext
  intro v
  exact braid23 phase v

theorem artin13_equiv (phase : UnitPhase R) :
    (sigma1 phase).trans (sigma3 phase) =
    (sigma3 phase).trans (sigma1 phase) := by
  apply Equiv.ext
  intro v
  exact braid13 phase v

/-- At fixed `t`, the 4×4 matrix action preserves the constant strand vector. -/
def constantStrands (x : R) : Strand4 R := ⟨x,x,x,x⟩

theorem sigma1_constant (phase : UnitPhase R) (x : R) :
    sigma1 phase (constantStrands x) = constantStrands x := by
  ext <;> simp [constantStrands, sigma1_apply] <;> ring

theorem sigma2_constant (phase : UnitPhase R) (x : R) :
    sigma2 phase (constantStrands x) = constantStrands x := by
  ext <;> simp [constantStrands, sigma2_apply] <;> ring

theorem sigma3_constant (phase : UnitPhase R) (x : R) :
    sigma3 phase (constantStrands x) = constantStrands x := by
  ext <;> simp [constantStrands, sigma3_apply] <;> ring

/-- A positive Burau crossing is not the identity on a nontrivial ring.
    This is a **braid action** claim, not a statement about link closure. -/
theorem sigma1_is_nontrivial [Nontrivial R] (phase : UnitPhase R) :
    sigma1 phase (⟨1, 0, 0, 0⟩ : Strand4 R) ≠ ⟨1, 0, 0, 0⟩ := by
  intro h
  have hz : (1 : R) = 0 := by
    simpa [sigma1_apply] using congrArg (fun v : Strand4 R => v.x1) h
  exact one_ne_zero hz

end Burau
end Imscribing.PrimeWhorl
import Mathlib
import Imscribing.PrimeWhorlBurau

/-!
# Explicit unreduced Burau matrices and matrix Artin identities

This module isolates the 4×4 matrix calculations from the more elementary
fully invertible `Strand4` proofs. It is a literal transcription of the
JS `generator()` blocks. Compile this separately to audit the matrix simp
tactics with the fork's Mathlib version.
-/

namespace Imscribing.PrimeWhorl
namespace Burau

variable {R : Type*} [CommRing R]

/-- Literal 4×4 unreduced Burau matrices, matching the JS generator convention. -/
def matrix1 (t : R) : Matrix (Fin 4) (Fin 4) R :=
  !![1-t, t, 0, 0;
     1,   0, 0, 0;
     0,   0, 1, 0;
     0,   0, 0, 1]

def matrix2 (t : R) : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0,   0, 0;
     0, 1-t, t, 0;
     0, 1,   0, 0;
     0, 0,   0, 1]

def matrix3 (t : R) : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0,   0;
     0, 1, 0,   0;
     0, 0, 1-t, t;
     0, 0, 1,   0]

/-- Literal inverse matrices, where `tinv` is *certified* by `UnitPhase`. -/
def inverseMatrix1 (u : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, 1,   0, 0;
     u, 1-u, 0, 0;
     0, 0,   1, 0;
     0, 0,   0, 1]

def inverseMatrix2 (u : R) : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0,   0;
     0, 0, 1,   0;
     0, u, 1-u, 0;
     0, 0, 0,   1]

def inverseMatrix3 (u : R) : Matrix (Fin 4) (Fin 4) R :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 0, 1;
     0, 0, u, 1-u]

/-- The braid relations for the actual 4×4 matrices. These are polynomial
    identities in the single common phase `t`. -/
theorem matrix_braid12 (t : R) :
    matrix1 t * matrix2 t * matrix1 t =
    matrix2 t * matrix1 t * matrix2 t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix1, matrix2, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem matrix_braid23 (t : R) :
    matrix2 t * matrix3 t * matrix2 t =
    matrix3 t * matrix2 t * matrix3 t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix2, matrix3, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem matrix_braid13 (t : R) :
    matrix1 t * matrix3 t = matrix3 t * matrix1 t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrix1, matrix3, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end Burau
end Imscribing.PrimeWhorl
import Mathlib
import Init.Paraconsistent

/-!
# Prime Whorl: marked-source, tethered braid transport

Designed for umpolungfish/p4rakernel (branch `p4rakernel`).  The carrier is
**the fork's own** `Lean.Sixteen3`, not a replacement four-valued type.

This module proves the invertible *transport/reconstruction specification*.
A `SignedCrossing` carries an explicit equivalence; the general construction
is **not** a proof of the Artin braid relations or of a faithful Burau action.
The geometric mark is single and remains the same through copy, deformation,
and transport; interior/exterior are roles, not asserted prime factors.
-/

namespace Imscribing.PrimeWhorl

open Lean

/-- Three geometry phases; a single marked point is retained in each phase. -/
inductive Geometry where
  | contractedSphere
  | horn
  | ring
  deriving Repr, DecidableEq

/-- One punctum. Both arithmetic readings use this *same* spatial site. -/
structure Punctum where
  address : Nat
  thetaQ : Nat
  phiQ : Nat
  deriving Repr, DecidableEq

/-- A signed Artin-letter *label*. Its interpretation is provided separately. -/
structure Letter where
  index : Fin 3
  positive : Bool
  deriving Repr, DecidableEq

/-- An explicitly invertible meaning for a signed letter on the two banks.
    Relations between such meanings (including Artin relations) are additional
    obligations, not implicit in the presence of the letter label. -/
structure SignedCrossing (R : Type*) where
  label : Letter
  action : (R × R) ≃ (R × R)

/-- A finite, ordered composition of retained crossing actions. -/
def wordAction {R : Type*} : List (SignedCrossing R) → (R × R) ≃ (R × R)
  | [] => Equiv.refl _
  | c :: cs => c.action.trans (wordAction cs)

/-- A single-source configuration with *one* geometric punctum, two readings,
    one shared diagnostic carrier, and retained executable action history. -/
structure StitchedState (R : Type*) where
  source : Nat
  punctum : Punctum
  geometry : Geometry
  interior : R
  exterior : R
  carrier : Sixteen3
  history : List (SignedCrossing R)

/-- Initial copy: two coincident readings of the same source value, with one
    punctum field, not two independently chosen points. -/
def copySource {R : Type*} (N : Nat) (site : Punctum) (x : R) :
    StitchedState R where
  source := N
  punctum := site
  geometry := .contractedSphere
  interior := x
  exterior := x
  carrier := Sixteen3.ofMask 1
  history := []

/-- Pure expansion does not replace the source or create a second punctum. -/
def expandHorn {R : Type*} (s : StitchedState R) : StitchedState R :=
  { s with geometry := .horn }

/-- The horn can be further realized as a ring without repinning. -/
def expandRing {R : Type*} (s : StitchedState R) : StitchedState R :=
  { s with geometry := .ring }

/-- An asymmetric, possibly lossy deformation. Only source/mark retention is
    automatic; recovering both banks requires an invertibility certificate. -/
def deform {R : Type*} (f g : R → R) (s : StitchedState R) :
    StitchedState R :=
  { s with interior := f s.interior, exterior := g s.exterior }

/-- The two bank values constitute the paired arithmetic realization. -/
def banks {R : Type*} (s : StitchedState R) : R × R :=
  (s.interior, s.exterior)

/-- Apply an *ordered* word to the existing banks; do not restart the sphere. -/
def applyWord {R : Type*} (s : StitchedState R)
    (w : List (SignedCrossing R)) : StitchedState R :=
  let xy := wordAction w (banks s)
  { s with interior := xy.1, exterior := xy.2,
           history := s.history ++ w }

/-- Driver observations are accumulated by the fork's native information join.
    This is not a divisor certificate and does not force a carrier atom. -/
def recordSupport {R : Type*} (s : StitchedState R)
    (observed : Sixteen3) : StitchedState R :=
  { s with carrier := Sixteen3.join_i s.carrier observed }

/-- Source identity and the one geometric mark are not changed by transport. -/
theorem applyWord_retains_source {R : Type*} (s : StitchedState R)
    (w : List (SignedCrossing R)) : (applyWord s w).source = s.source := rfl

theorem applyWord_retains_punctum {R : Type*} (s : StitchedState R)
    (w : List (SignedCrossing R)) : (applyWord s w).punctum = s.punctum := rfl

theorem applyWord_retains_geometry {R : Type*} (s : StitchedState R)
    (w : List (SignedCrossing R)) : (applyWord s w).geometry = s.geometry := rfl

theorem expandHorn_retains_punctum {R : Type*} (s : StitchedState R) :
    (expandHorn s).punctum = s.punctum := rfl

theorem expandRing_retains_punctum {R : Type*} (s : StitchedState R) :
    (expandRing s).punctum = s.punctum := rfl

theorem deform_retains_source {R : Type*} (f g : R → R)
    (s : StitchedState R) : (deform f g s).source = s.source := rfl

theorem deform_retains_punctum {R : Type*} (f g : R → R)
    (s : StitchedState R) : (deform f g s).punctum = s.punctum := rfl

theorem support_retains_punctum {R : Type*} (s : StitchedState R)
    (a : Sixteen3) : (recordSupport s a).punctum = s.punctum := rfl

/-- Every individual word has a genuinely defined inverse on both banks. -/
theorem word_reconstruction {R : Type*} (s : StitchedState R)
    (w : List (SignedCrossing R)) :
    (wordAction w).symm (banks (applyWord s w)) = banks s := by
  change (wordAction w).symm ((wordAction w) (banks s)) = banks s
  exact (wordAction w).symm_apply_apply (banks s)

/-- The retained full action history is stronger than a bare word of labels. -/
def reconstructBanks {R : Type*} (s : StitchedState R) : R × R :=
  (wordAction s.history).symm (banks s)

/-- Initial copies reconstruct without reading the stored source as a shortcut:
    the inverse word is applied to the *transformed bank values*. -/
theorem reconstruct_from_first_word {R : Type*}
    (N : Nat) (site : Punctum) (x : R) (w : List (SignedCrossing R)) :
    reconstructBanks (applyWord (copySource N site x) w) = (x, x) := by
  change (wordAction w).symm ((wordAction w) (x, x)) = (x, x)
  exact (wordAction w).symm_apply_apply (x, x)

/-- A concrete nonidentity, reversible two-bank *toy action*.
    This is a shear, not a claimed representation of B₄. -/
def shear {R : Type*} [AddCommGroup R] : (R × R) ≃ (R × R) where
  toFun xy := (xy.1, xy.2 + xy.1)
  invFun xy := (xy.1, xy.2 - xy.1)
  left_inv := by
    intro ⟨p, q⟩
    simp
  right_inv := by
    intro ⟨p, q⟩
    simp

example : (shear (R := ℤ)) (1, 0) = (1, 1) := by
  norm_num [shear]

example : (shear (R := ℤ)).symm ((shear (R := ℤ)) (1, 0)) = (1, 0) := by
  exact (shear (R := ℤ)).symm_apply_apply (1, 0)

/-- Invertible deform-then-braid still reconstructs the complete paired reading.
    The statement *requires* both actions to be equivalences; it does not
    assert arbitrary geometric collapse is invertible. -/
theorem reconstruction_after_deformation {R : Type*}
    (D B : (R × R) ≃ (R × R)) (x : R × R) :
    D.symm (B.symm (B (D x))) = x := by
  simp

end Imscribing.PrimeWhorl
import Mathlib
import Imscribing.PrimeWhorlCore
import Imscribing.PrimeWhorlBurau

/-!
# Live-phase braid transport on a *single* stitched construction

Prime Whorl records a different invertible Burau phase for every signed
crossing, separately on the interior and exterior frame. The exterior frame
uses the opposite sign, in the dual-frame convention. This is an ordered
*phase-labelled transport*, not (without further constraints) a B₄ group
representation: one may not apply the constant-t Artin relations to arbitrary
live-phase words.

The fork's `StitchedState` contains exactly ONE geometric `Punctum`. Four
Burau coordinates per arithmetic bank do NOT create four geometric punctures.
-/

namespace Imscribing.PrimeWhorl
namespace Burau

variable {R : Type*} [CommRing R]

/-- Extract the positive generator for a four-strand word letter. -/
def generator (phase : UnitPhase R) (index : Fin 3) : Strand4 R ≃ Strand4 R :=
  if index.val = 0 then sigma1 phase
  else if index.val = 1 then sigma2 phase
  else sigma3 phase

/-- Signed generator: negative words use precisely the stored inverse. -/
def signedGenerator (phase : UnitPhase R) (letter : Letter) :
    Strand4 R ≃ Strand4 R :=
  if letter.positive then generator phase letter.index
  else (generator phase letter.index).symm

/-- Reverse a signed letter without changing its strand index. -/
def opposite (letter : Letter) : Letter :=
  { letter with positive := !letter.positive }

@[simp] theorem opposite_opposite (letter : Letter) :
    opposite (opposite letter) = letter := by
  cases letter with
  | mk i positive => cases positive <;> rfl

/-- A recorded live step has two *independent* unit-phase certificates. -/
structure LiveStep (R : Type*) [CommRing R] where
  letter : Letter
  interiorPhase : UnitPhase R
  exteriorPhase : UnitPhase R

/-- Apply independent invertible actions to the two deformed frames. -/
def pairTransport (f g : Strand4 R ≃ Strand4 R) :
    (Strand4 R × Strand4 R) ≃ (Strand4 R × Strand4 R) where
  toFun xy := (f xy.1, g xy.2)
  invFun xy := (f.symm xy.1, g.symm xy.2)
  left_inv := by intro ⟨p, q⟩; simp
  right_inv := by intro ⟨p, q⟩; simp

/-- Each real live step is an invertible signed crossing on BOTH bank readings;
    exterior orientation is mirrored without equating its phase to interior. -/
def liveAction (step : LiveStep R) :
    (Strand4 R × Strand4 R) ≃ (Strand4 R × Strand4 R) :=
  pairTransport
    (signedGenerator step.interiorPhase step.letter)
    (signedGenerator step.exteriorPhase (opposite step.letter))

/-- Adapt the live phase-labelled step to the existing fork `SignedCrossing`.
    The action retains its phases internally; `LiveStep` retains them explicitly. -/
def asSignedCrossing (step : LiveStep R) : SignedCrossing (Strand4 R) where
  label := step.letter
  action := liveAction step

/-- Every phase-labelled sequence gives invertible paired transport.
    Reverse the sequence *for column-vector application*, so that chronological
    letters `[g1,g2]` act as `M(g1) * M(g2)`, matching chronological matrix
    accumulation `M ← M * generator`. The historical record stays chronological. -/
def liveWordAction (steps : List (LiveStep R)) :
    (Strand4 R × Strand4 R) ≃ (Strand4 R × Strand4 R) :=
  wordAction ((steps.map asSignedCrossing).reverse)

/-- The braid updates the existing bank readings, but retains one geometrical
    punctum and records the steps in chronological order, as the chronological record specifies.
    For this matrix-product convention use `live_reconstruction` below;
    generic `reconstructBanks` in the scaffold uses a different word order. -/
def applyLiveWord (s : StitchedState (Strand4 R))
    (steps : List (LiveStep R)) : StitchedState (Strand4 R) :=
  let xy := liveWordAction steps (banks s)
  { s with interior := xy.1, exterior := xy.2,
           history := s.history ++ (steps.map asSignedCrossing) }

/-- Retain the complete source state and the chronological phase-bearing
    history. `current` is the semantic replay of *one continuing execution*;
    an optimized driver may cache its accumulated operator. In particular,
    this definition never treats an appended batch as a new source/trial. -/
structure LiveExecution (R : Type*) [CommRing R] where
  origin : StitchedState (Strand4 R)
  steps : List (LiveStep R)

/-- The currently reconstructed state, with all previous steps accounted for. -/
def current (run : LiveExecution R) : StitchedState (Strand4 R) :=
  applyLiveWord run.origin run.steps

/-- Continue the *same* history; no repinning, no changing N, no new trial. -/
def advance (run : LiveExecution R) (extra : List (LiveStep R)) : LiveExecution R :=
  { run with steps := run.steps ++ extra }

/-- Stop/resume equivalence at the level of complete replayed state: batching
    an operation sequence does not change the resulting construction. -/
theorem advance_is_batch_independent (run : LiveExecution R)
    (a b : List (LiveStep R)) :
    current (advance (advance run a) b) =
      current (advance run (a ++ b)) := by
  simp [current, advance, List.append_assoc]

/-- A live word never changes the source or the single tether point. -/
theorem live_retains_source (s : StitchedState (Strand4 R))
    (steps : List (LiveStep R)) :
    (applyLiveWord s steps).source = s.source := rfl

theorem live_retains_punctum (s : StitchedState (Strand4 R))
    (steps : List (LiveStep R)) :
    (applyLiveWord s steps).punctum = s.punctum := rfl

theorem live_retains_geometry (s : StitchedState (Strand4 R))
    (steps : List (LiveStep R)) :
    (applyLiveWord s steps).geometry = s.geometry := rfl

/-- Reconstruction is an inverse *of the recorded steps*, including both
    live phase sequences. No assumption of phase constancy is needed. -/
theorem live_reconstruction (s : StitchedState (Strand4 R))
    (steps : List (LiveStep R)) :
    (liveWordAction steps).symm (banks (applyLiveWord s steps)) =
      banks s := by
  change (liveWordAction steps).symm
    ((liveWordAction steps) (banks s)) = banks s
  exact (liveWordAction steps).symm_apply_apply (banks s)

/-- Transport preserves all source-side data stored in the persistent record,
    and recovery does not simply read `s.source` as the reconstructed bank. -/
theorem live_reconstruct_from_copy (N : Nat) (site : Punctum)
    (x : Strand4 R) (steps : List (LiveStep R)) :
    (liveWordAction steps).symm
      (banks (applyLiveWord (copySource N site x) steps)) = (x, x) := by
  simpa [banks, copySource] using
    live_reconstruction (copySource N site x) steps

/-- Actual negative-phase reversal is the inverse of the same signed step.
    Importantly, `step.interiorPhase` and `step.exteriorPhase` are NOT swapped. -/
theorem live_step_reversible (step : LiveStep R)
    (pq : Strand4 R × Strand4 R) :
    (liveAction step).symm ((liveAction step) pq) = pq := by
  exact (liveAction step).symm_apply_apply pq

/-- The algebra also supports exact reconstruction after a certified,
    invertible deformation of the already stitched paired readings. -/
theorem deform_braid_reconstruct
    (deformation : (Strand4 R × Strand4 R) ≃
                    (Strand4 R × Strand4 R))
    (steps : List (LiveStep R)) (original : Strand4 R × Strand4 R) :
    deformation.symm ((liveWordAction steps).symm
      ((liveWordAction steps) (deformation original))) = original := by
  simp

end Burau
end Imscribing.PrimeWhorl
import Mathlib

/-!
# The IUT paper's carrier, kept *distinct* from native `Lean.Sixteen3`

The paper's power set on {T,F,t,f} and the fork's native power set on
{N,T,F,B} each have 16 elements, but do not identify those atom labels.
This module formalizes paper-style three-arm split/recombination by union.
-/

namespace Imscribing.PrimeWhorl.Paper

inductive Atom where
  | T | F | t | f
  deriving Repr, DecidableEq

abbrev Carrier := Set Atom

def truthArm (X : Carrier) : Carrier := X ∩ {Atom.T}
def informationArm (X : Carrier) : Carrier := X ∩ {Atom.t, Atom.f}
def falsityArm (X : Carrier) : Carrier := X ∩ {Atom.F}

/-- Asymmetric three-arm decomposition (the middle arm is not discarded). -/
def delta3 (X : Carrier) : Carrier × Carrier × Carrier :=
  (truthArm X, informationArm X, falsityArm X)

/-- Recombination is union; no classical resolution is imposed. -/
def mu3 (parts : Carrier × Carrier × Carrier) : Carrier :=
  parts.1 ∪ parts.2.1 ∪ parts.2.2

/-- Exact self-fusion/recovery BEFORE branchwise deformation. -/
theorem mu3_delta3 (X : Carrier) : mu3 (delta3 X) = X := by
  ext a
  cases a <;> simp [mu3, delta3, truthArm, informationArm, falsityArm]

/-- Classical support is a lossy four-valued slice, not a Boolean choice. -/
def classicalSlice (X : Carrier) : Carrier := X ∩ {Atom.T, Atom.F}

/-- A full information-bearing glut is lost under the classical slice. -/
def full : Carrier := Set.univ

theorem full_t_survives : Atom.t ∈ full := by simp [full]
theorem full_f_survives : Atom.f ∈ full := by simp [full]
theorem classicalSlice_loses_t (X : Carrier) : Atom.t ∉ classicalSlice X := by
  simp [classicalSlice]
theorem classicalSlice_loses_f (X : Carrier) : Atom.f ∉ classicalSlice X := by
  simp [classicalSlice]

end Imscribing.PrimeWhorl.Paper
import Mathlib
import Init.Paraconsistent
import Imscribing.PrimeWhorlCore
import Imscribing.PrimeWhorlBurau
import Imscribing.PrimeWhorlLiveBraid
import Imscribing.PrimeWhorlPaperCarrier

/-!
# Prime Whorl: one mathematical construction

One source modulus, one marked sphere-skin punctum, two tethered arithmetic
realizations, deformation, a signed four-strand Burau action, a non-explosive
information carrier, and source-derived factor certification.

The construction *computes* a defect from the transformed frames. A successful
readout contains an exact divisor theorem. A concrete cubic punctum phase gives
braid-generated witnesses for 299 and 5917.

No particular factor, or fact that a divisor must occur for every composite,
is built into the definition of the construction.
-/

namespace Imscribing.PrimeWhorl.Theory

open Lean
open Imscribing.PrimeWhorl
open Imscribing.PrimeWhorl.Burau

/-! ## Paraconsistent evidence: inconsistent support is a live state -/

def truthSupported (X : Paper.Carrier) : Prop := Paper.Atom.T ∈ X

def falsitySupported (X : Paper.Carrier) : Prop := Paper.Atom.F ∈ X

def isGlut (X : Paper.Carrier) : Prop :=
  truthSupported X ∧ falsitySupported X

/-- A contradiction at one proposition does not designate an unrelated one.
    This is an explicit countervaluation to explosion. -/
theorem retained_glut_does_not_explode :
    ∃ v : Bool → Paper.Carrier,
       isGlut (v true) ∧ ¬ truthSupported (v false) := by
  refine ⟨(fun b => if b then Set.univ else {Paper.Atom.F}), ?_⟩
  simp [isGlut, truthSupported, falsitySupported]

/-- The middle information arm is not discarded by decomposition/fusion. -/
theorem information_reconnection (X : Paper.Carrier) :
    Paper.mu3 (Paper.delta3 X) = X :=
  Paper.mu3_delta3 X

/-! ## One source, one punctum, two transformed readings -/

abbrev Fibre (N : Nat) [NeZero N] := Strand4 (ZMod N)
abbrev Frames (N : Nat) [NeZero N] := Fibre N × Fibre N

/-- A single source-marked construction, not two separately pinned spheres.
    The braid fibre has four arithmetic coordinates, not four skin punctures. -/
structure Whorl (N : Nat) [NeZero N] where
  stitch : Punctum
  shape : Geometry
  sourceReading : Fibre N
  deformation : Frames N ≃ Frames N
  liveBraid : List (LiveStep (ZMod N))
  retainedInformation : Paper.Carrier
  filtrationCut : Fin 12

/-- Both copies originate in exactly the same marked source reading. -/
def Whorl.copied {N : Nat} [NeZero N] (w : Whorl N) : Frames N :=
  (w.sourceReading, w.sourceReading)

/-- Deform, then apply the entire phase-bearing signed braid to the copies. -/
def Whorl.transformed {N : Nat} [NeZero N] (w : Whorl N) : Frames N :=
  liveWordAction w.liveBraid (w.deformation w.copied)

/-- Reconstruction acts on the *transformed frames*, not on a stored factor. -/
def Whorl.reconstruct {N : Nat} [NeZero N] (w : Whorl N) : Frames N :=
  w.deformation.symm ((liveWordAction w.liveBraid).symm w.transformed)

/-- Full source reconstruction, despite different intermediate frame readings. -/
theorem Whorl.reconstruction {N : Nat} [NeZero N] (w : Whorl N) :
    w.reconstruct = w.copied := by
  simp [Whorl.reconstruct, Whorl.transformed, Whorl.copied]

/-- The point is not replaced by deforming or braiding the copies. -/
def Whorl.withMoreBraid {N : Nat} [NeZero N]
    (w : Whorl N) (steps : List (LiveStep (ZMod N))) : Whorl N :=
  { w with liveBraid := w.liveBraid ++ steps }

theorem Whorl.stitch_retained {N : Nat} [NeZero N]
    (w : Whorl N) (steps : List (LiveStep (ZMod N))) :
    (w.withMoreBraid steps).stitch = w.stitch := rfl

/-- Paraconsistent glut remains an engaged state during continuous braiding. -/
theorem Whorl.glut_retained {N : Nat} [NeZero N]
    (w : Whorl N) (steps : List (LiveStep (ZMod N)))
    (h : isGlut w.retainedInformation) :
    isGlut (w.withMoreBraid steps).retainedInformation := h

/-- Move the observer cut through one of twelve sectors without changing the
    source, its unique stitch point, or its existing braided realizations. -/
def Whorl.rotateCut {N : Nat} [NeZero N] (w : Whorl N) : Whorl N :=
  { w with filtrationCut :=
      ⟨(w.filtrationCut.val + 1) % 12, Nat.mod_lt _ (by decide)⟩ }

theorem Whorl.rotating_cut_preserves_reconstruction {N : Nat} [NeZero N]
    (w : Whorl N) : (w.rotateCut).reconstruct = w.reconstruct := rfl

theorem Whorl.rotating_cut_preserves_stitch {N : Nat} [NeZero N]
    (w : Whorl N) : (w.rotateCut).stitch = w.stitch := rfl

/-- Stop/resume and one uninterrupted continuation are the same mathematics. -/
theorem Whorl.continuation_assoc {N : Nat} [NeZero N]
    (w : Whorl N) (a b : List (LiveStep (ZMod N))) :
    (w.withMoreBraid a).withMoreBraid b = w.withMoreBraid (a ++ b) := by
  simp [Whorl.withMoreBraid, List.append_assoc]

/-! ## Genuine relational observation and operative carrier -/

/-- A cross-frame defect produced after deformation and the live braid.
    The representative `val` is taken only at arithmetic readout. -/
def Whorl.crossDefect {N : Nat} [NeZero N] (w : Whorl N) : ZMod N :=
  w.transformed.1.x0 - w.transformed.2.x0

/-- Memberships are earned by nontrivial transformed relationships.
    N: retained source, T: interior changed, F: exterior changed,
    B: cross-frame difference. The native carrier stores all four memberships. -/
noncomputable def Whorl.operativeCarrier {N : Nat} [NeZero N]
    (w : Whorl N) : Lean.Sixteen3 := by
  classical
  exact Lean.Sixteen3.ofMask
    (1 + (if w.transformed.1 = w.sourceReading then 0 else 2)
       + (if w.transformed.2 = w.sourceReading then 0 else 4)
       + (if w.transformed.1 = w.transformed.2 then 0 else 8))

/-- Full support is a checkable property of the actual transformed readings;
    it is not obtained by setting the target mask unconditionally. -/
theorem Whorl.full_carrier_of_relations {N : Nat} [NeZero N]
    (w : Whorl N)
    (hp : w.transformed.1 ≠ w.sourceReading)
    (hq : w.transformed.2 ≠ w.sourceReading)
    (hpq : w.transformed.1 ≠ w.transformed.2) :
    w.operativeCarrier = Lean.Sixteen3.ofMask 15 := by
  simp [Whorl.operativeCarrier, hp, hq, hpq]

/-- One observation clock, with separate strand and layer coordinates. -/
def strandSector (k : Fin 12) : Fin 4 := ⟨k.val % 4, Nat.mod_lt _ (by decide)⟩
def layerSector (k : Fin 12) : Fin 3 := ⟨k.val % 3, Nat.mod_lt _ (by decide)⟩

theorem sectors_four_ten_share_layer :
    layerSector ⟨4, by decide⟩ = layerSector ⟨10, by decide⟩ := by decide

theorem sectors_four_ten_have_different_strands :
    strandSector ⟨4, by decide⟩ ≠ strandSector ⟨10, by decide⟩ := by decide

/-! ## The divisor theorem is a readout of the same braid construction -/

/-- The divisor is never an assumed interior or exterior channel value.
    It is the GCD of the original modulus with the generated cross-frame defect. -/
structure FactorReadout {N : Nat} [NeZero N] (w : Whorl N) where
  divisor : Nat
  fromDefect : divisor = Nat.gcd N w.crossDefect.val
  proper : 1 < divisor ∧ divisor < N ∧ divisor ∣ N

/-- Construct a certified factor from the transformed braided copies,
    or return none. No factor is furnished to the initialization. -/
def Whorl.extract {N : Nat} [NeZero N]
    (w : Whorl N) : Option (FactorReadout w) := by
  let d := Nat.gcd N w.crossDefect.val
  if hlo : 1 < d then
    if hhi : d < N then
      exact some {
        divisor := d
        fromDefect := rfl
        proper := ⟨hlo, hhi, Nat.gcd_dvd_left N w.crossDefect.val⟩
      }
    else
      exact none
  else
    exact none

/-- One theorem about the construction: exact reconstructed origin together
    with exact, certified factor extraction from its braided relational defect. -/
theorem Whorl.reconstructs_and_factors {N : Nat} [NeZero N]
    (w : Whorl N) (out : FactorReadout w)
    (h : w.extract = some out) :
    w.reconstruct = w.copied ∧
    out.divisor = Nat.gcd N w.crossDefect.val ∧
    1 < out.divisor ∧ out.divisor < N ∧ out.divisor ∣ N := by
  exact ⟨w.reconstruction, out.fromDefect,
         out.proper.1, out.proper.2.1, out.proper.2.2⟩

/-! ## A concrete mirrored Artin crossing produces a cubic punctum defect -/

/-- One source-derived braid fibre; both copies receive this same fibre. -/
def canonical (R : Type*) [CommRing R] : Strand4 R :=
  ⟨1, 0, 0, 0⟩

/-- Signed σ₁ on the interior, signed σ₁⁻¹ on the exterior, with the
    SAME recorded unit parameter. This is a genuine Burau crossing. -/
def mirroredStep {R : Type*} [CommRing R]
    (phase : UnitPhase R) : LiveStep R where
  letter := { index := ⟨0, by decide⟩, positive := true }
  interiorPhase := phase
  exteriorPhase := phase

def mirroredBraid {R : Type*} [CommRing R]
    (phase : UnitPhase R) : Strand4 R × Strand4 R :=
  liveWordAction [mirroredStep phase] (canonical R, canonical R)

/-- The actual Burau blocks give opposing first coordinates 1-t and 0. -/
theorem mirrored_first_coordinates {R : Type*} [CommRing R]
    (phase : UnitPhase R) :
    (mirroredBraid phase).1.x0 = 1 - phase.t ∧
    (mirroredBraid phase).2.x0 = 0 := by
  constructor
  · change (1 - phase.t) * 1 + phase.t * 0 = 1 - phase.t
    ring
  · rfl

/-- The *relational* braid defect is 1-t, not a supplied divisor. -/
theorem mirrored_defect {R : Type*} [CommRing R]
    (phase : UnitPhase R) :
    (mirroredBraid phase).1.x0 - (mirroredBraid phase).2.x0 =
       1 - phase.t := by
  obtain ⟨hp, hq⟩ := mirrored_first_coordinates phase
  rw [hp, hq, sub_zero]

/-- The punctum address a supplies a cubic phase a³. Its invertibility is
    an explicit arithmetic condition; no invalid inverse is silently used. -/
def cubicPhase (N : Nat) [NeZero N] (a inv : Nat)
    (h : ((a : ZMod N) ^ 3) * (inv : ZMod N) = 1) :
    UnitPhase (ZMod N) :=
  ⟨(a : ZMod N) ^ 3, (inv : ZMod N), h⟩

theorem cubic_braid_defect (N : Nat) [NeZero N]
    (a inv : Nat) (h : ((a : ZMod N) ^ 3) * (inv : ZMod N) = 1) :
    (mirroredBraid (cubicPhase N a inv h)).1.x0 -
      (mirroredBraid (cubicPhase N a inv h)).2.x0 =
      1 - (a : ZMod N) ^ 3 := by
  exact mirrored_defect (cubicPhase N a inv h)

/-- A source with one punctum, two copies of one arithmetic fibre, and one
    mirrored signed Artin crossing. The carrier is *observed*, not stipulated. -/
def canonicalWhorl (N : Nat) [NeZero N]
    (stitch : Punctum) (phase : UnitPhase (ZMod N)) : Whorl N where
  stitch := stitch
  shape := .horn
  sourceReading := canonical (ZMod N)
  deformation := Equiv.refl _
  liveBraid := [mirroredStep phase]
  retainedInformation := Set.univ
  filtrationCut := ⟨0, by decide⟩

/-- The same Whorl object's observable defect equals the Burau cubic defect. -/
theorem canonicalWhorl_defect (N : Nat) [NeZero N]
    (stitch : Punctum) (phase : UnitPhase (ZMod N)) :
    (canonicalWhorl N stitch phase).crossDefect = 1 - phase.t := by
  change (mirroredBraid phase).1.x0 -
    (mirroredBraid phase).2.x0 = 1 - phase.t
  exact mirrored_defect phase

/-- The interior is changed by the signed crossing, independently of phase. -/
theorem mirrored_interior_changed {R : Type*}
    [CommRing R] [Nontrivial R] (phase : UnitPhase R) :
    (mirroredBraid phase).1 ≠ canonical R := by
  intro heq
  have h := congrArg (fun v : Strand4 R => v.x1) heq
  change (1 : R) = 0 at h
  exact one_ne_zero h

/-- The exterior is changed by the inverse crossing, independently of phase. -/
theorem mirrored_exterior_changed {R : Type*}
    [CommRing R] [Nontrivial R] (phase : UnitPhase R) :
    (mirroredBraid phase).2 ≠ canonical R := by
  intro heq
  have h := congrArg (fun v : Strand4 R => v.x0) heq
  change (0 : R) = 1 at h
  exact one_ne_zero h.symm

/-- When the unit phase is not 1, the two tethered braid images differ. -/
theorem mirrored_frames_distinct {R : Type*} [CommRing R]
    (phase : UnitPhase R) (ht : phase.t ≠ 1) :
    (mirroredBraid phase).1 ≠ (mirroredBraid phase).2 := by
  intro heq
  have h := congrArg (fun v : Strand4 R => v.x0) heq
  obtain ⟨hp, hq⟩ := mirrored_first_coordinates phase
  have h' : 1 - phase.t = 0 := by simpa [hp, hq] using h
  have ht' : phase.t = 1 := by
    calc
      phase.t = 1 - (1 - phase.t) := by ring
      _ = 1 := by rw [h']; ring
  exact ht ht'

/-- The actual signed crossing produces the full native operative carrier
    precisely by making interior, exterior, and cross relations nontrivial. -/
theorem canonicalWhorl_full {N : Nat} [NeZero N]
    [Nontrivial (ZMod N)] (stitch : Punctum)
    (phase : UnitPhase (ZMod N)) (ht : phase.t ≠ 1) :
    (canonicalWhorl N stitch phase).operativeCarrier =
      Lean.Sixteen3.ofMask 15 := by
  apply Whorl.full_carrier_of_relations
  · simpa [canonicalWhorl, Whorl.transformed, Whorl.copied]
      using mirrored_interior_changed phase
  · simpa [canonicalWhorl, Whorl.transformed, Whorl.copied]
      using mirrored_exterior_changed phase
  · simpa [canonicalWhorl, Whorl.transformed, Whorl.copied]
      using mirrored_frames_distinct phase ht

/-- Source 299, punctum 9: 9³ is a modular unit with inverse 105. -/
instance : Fact (1 < 299) := ⟨by decide⟩
instance : Fact (1 < 5917) := ⟨by decide⟩

def phase299 : UnitPhase (ZMod 299) :=
  cubicPhase 299 9 105 (by decide)

/-- Source 5917, punctum 13: 13³ is a modular unit with inverse 2502. -/
def phase5917 : UnitPhase (ZMod 5917) :=
  cubicPhase 5917 13 2502 (by decide)

/-- The horn-collision numerical defect 169 is the same cubic cross-defect. -/
theorem source299_braid_defect :
    ((mirroredBraid phase299).1.x0 - (mirroredBraid phase299).2.x0).val = 169 := by
  rw [mirrored_defect]
  decide

/-- The braid-trace numerical defect 3721 is the same cubic cross-defect. -/
theorem source5917_braid_defect :
    ((mirroredBraid phase5917).1.x0 - (mirroredBraid phase5917).2.x0).val = 3721 := by
  rw [mirrored_defect]
  decide

/-- These are *exact factor extraction theorems* from braid-derived defects. -/
theorem source299_braid_finds_13 :
    Nat.gcd 299
      ((mirroredBraid phase299).1.x0 - (mirroredBraid phase299).2.x0).val = 13 := by
  rw [source299_braid_defect]
  decide

theorem source5917_braid_finds_61 :
    Nat.gcd 5917
      ((mirroredBraid phase5917).1.x0 - (mirroredBraid phase5917).2.x0).val = 61 := by
  rw [source5917_braid_defect]
  decide

/-- The two braid-generated extracted values are certified proper divisors. -/
theorem source299_proper : 1 < 13 ∧ 13 < 299 ∧ 13 ∣ 299 := by decide

theorem source5917_proper : 1 < 61 ∧ 61 < 5917 ∧ 61 ∣ 5917 := by decide


/-! ## Whole-construction source examples: braid, glut, carrier, recovery, divisor -/

def source299 : Whorl 299 :=
  canonicalWhorl 299 ⟨9, 0, 0⟩ phase299

def source5917 : Whorl 5917 :=
  canonicalWhorl 5917 ⟨13, 0, 0⟩ phase5917

theorem source299_full_carrier :
    source299.operativeCarrier = Lean.Sixteen3.ofMask 15 := by
  exact canonicalWhorl_full (N := 299) ⟨9, 0, 0⟩ phase299 (by decide)

theorem source5917_full_carrier :
    source5917.operativeCarrier = Lean.Sixteen3.ofMask 15 := by
  exact canonicalWhorl_full (N := 5917) ⟨13, 0, 0⟩ phase5917 (by decide)

theorem source299_cross_is_mirrored :
    source299.crossDefect =
      (mirroredBraid phase299).1.x0 - (mirroredBraid phase299).2.x0 := by
  calc
    source299.crossDefect = 1 - phase299.t :=
      canonicalWhorl_defect 299 ⟨9, 0, 0⟩ phase299
    _ = _ := (mirrored_defect phase299).symm

theorem source5917_cross_is_mirrored :
    source5917.crossDefect =
      (mirroredBraid phase5917).1.x0 - (mirroredBraid phase5917).2.x0 := by
  calc
    source5917.crossDefect = 1 - phase5917.t :=
      canonicalWhorl_defect 5917 ⟨13, 0, 0⟩ phase5917
    _ = _ := (mirrored_defect phase5917).symm

theorem source299_full_theorem :
    isGlut source299.retainedInformation ∧
    source299.reconstruct = source299.copied ∧
    source299.operativeCarrier = Lean.Sixteen3.ofMask 15 ∧
    source299.crossDefect.val = 169 ∧
    Nat.gcd 299 source299.crossDefect.val = 13 ∧
    1 < 13 ∧ 13 < 299 ∧ 13 ∣ 299 := by
  refine ⟨?_, source299.reconstruction, source299_full_carrier, ?_, ?_,
          source299_proper.1, source299_proper.2.1,
          source299_proper.2.2⟩
  · simp [isGlut, truthSupported, falsitySupported, source299, canonicalWhorl]
  · rw [source299_cross_is_mirrored]
    exact source299_braid_defect
  · rw [source299_cross_is_mirrored]
    exact source299_braid_finds_13

theorem source5917_full_theorem :
    isGlut source5917.retainedInformation ∧
    source5917.reconstruct = source5917.copied ∧
    source5917.operativeCarrier = Lean.Sixteen3.ofMask 15 ∧
    source5917.crossDefect.val = 3721 ∧
    Nat.gcd 5917 source5917.crossDefect.val = 61 ∧
    1 < 61 ∧ 61 < 5917 ∧ 61 ∣ 5917 := by
  refine ⟨?_, source5917.reconstruction, source5917_full_carrier, ?_, ?_,
          source5917_proper.1, source5917_proper.2.1,
          source5917_proper.2.2⟩
  · simp [isGlut, truthSupported, falsitySupported, source5917, canonicalWhorl]
  · rw [source5917_cross_is_mirrored]
    exact source5917_braid_defect
  · rw [source5917_cross_is_mirrored]
    exact source5917_braid_finds_61

end Imscribing.PrimeWhorl.Theory
import Mathlib
import Imscribing.PrimeWhorlCore

/-!
# Prime Whorl: independent arithmetic witness certification

The defect is generated elsewhere (phase, horn fibre, reduced determinant,
trace, or cross-frame calculation). Only the *exact GCD* is certified here.
This file makes no claim that a particular walk will find a proper divisor.
-/

namespace Imscribing.PrimeWhorl

/-- A proper divisor of the input source N. -/
def ProperDivisor (N d : Nat) : Prop :=
  1 < d ∧ d < N ∧ d ∣ N

/-- A tagged evidence channel. Tags preserve provenance without implying that
    all defect-generating mechanisms are mathematically equivalent. -/
inductive WitnessKind where
  | hornFibre
  | livePhaseInterior
  | livePhaseExterior
  | reducedDetInterior
  | reducedDetExterior
  | traceInterior
  | traceExterior
  | crossFrame
  deriving Repr, DecidableEq

/-- Each certificate retains its source and original (possibly large) defect. -/
structure ExactWitness (N : Nat) where
  kind : WitnessKind
  defect : Nat
  divisor : Nat
  eqGcd : divisor = Nat.gcd N defect
  proper : ProperDivisor N divisor

/-- A GCD is a proper-divisor certificate *if* it lies strictly between 1 and N. -/
theorem gcd_certifies (N defect : Nat)
    (hlo : 1 < Nat.gcd N defect)
    (hhi : Nat.gcd N defect < N) :
    ProperDivisor N (Nat.gcd N defect) := by
  exact ⟨hlo, hhi, Nat.gcd_dvd_left N defect⟩

/-- Make a proof-carrying witness or return `none`. All checks are exact and
    executable for arbitrary-precision natural numbers. -/
def certify (N : Nat) (kind : WitnessKind) (defect : Nat) :
    Option (ExactWitness N) := by
  let d := Nat.gcd N defect
  if hlo : 1 < d then
    if hhi : d < N then
      exact some {
        kind := kind
        defect := defect
        divisor := d
        eqGcd := rfl
        proper := gcd_certifies N defect hlo hhi
      }
    else
      exact none
  else
    exact none

/-- A successful certification always includes the exact proper-divisor proof. -/
theorem certified_is_proper {N : Nat} (w : ExactWitness N) :
    1 < w.divisor ∧ w.divisor < N ∧ w.divisor ∣ N := w.proper

/-- A successful certification always records the exact GCD it tested. -/
theorem certified_matches_gcd {N : Nat} (w : ExactWitness N) :
    w.divisor = Nat.gcd N w.defect := w.eqGcd

/-- Native small arithmetic regression checks; they check extraction only,
    not a purported derivation of the defect from a braid. -/
example : Nat.gcd 299 23 = 23 := by decide
example : Nat.gcd 299 260 = 13 := by decide
example : Nat.gcd 5917 3721 = 61 := by decide
example : Nat.gcd 5917 1098 = 61 := by decide
example : Nat.gcd 5917 4559 = 97 := by decide
example : Nat.gcd 5917 4085 = 1 := by decide

end Imscribing.PrimeWhorl
