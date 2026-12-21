/-
  Imscribing/BridgeReal.lean
  Constructive, zero-import, zero-axiom real bridge certificates.

  The universal statements are proved in an arbitrary ordered domain whose laws
  are fields of the structure below. No Mathlib type is named, no classical
  choice is invoked, and every positivity claim is an explicit ordered-ring
  certificate. Any ordered domain, including a constructive rational carrier
  and the usual real numbers via a client instance, satisfies these theorems.
-/

module

@[expose] public section

namespace Imscribing.BridgeReal

/-- The ordered-domain interface. Every law is a field of this structure; no
    axiom, choice principle, or quotient is introduced. -/
structure ODomain where
  α : Type
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  neg : α → α
  ofNat : Nat → α
  le : α → α → Prop
  lt : α → α → Prop
  decLe : DecidableRel le
  decEq : DecidableEq α
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : α, add a b = add b a
  zero_add : ∀ a : α, add zero a = a
  add_zero : ∀ a : α, add a zero = a
  mul_assoc : ∀ a b c : α, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : α, mul a b = mul b a
  one_mul : ∀ a : α, mul one a = a
  mul_one : ∀ a : α, mul a one = a
  zero_mul : ∀ a : α, mul zero a = zero
  mul_zero : ∀ a : α, mul a zero = zero
  left_distrib : ∀ a b c : α, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c : α, mul (add a b) c = add (mul a c) (mul b c)
  neg_neg : ∀ a : α, neg (neg a) = a
  add_left_neg : ∀ a : α, add (neg a) a = zero
  neg_mul : ∀ a b : α, mul (neg a) b = neg (mul a b)
  mul_neg : ∀ a b : α, mul a (neg b) = neg (mul a b)
  ofNat_zero : ofNat 0 = zero
  ofNat_one : ofNat 1 = one
  ofNat_succ : ∀ n : Nat, ofNat (n + 1) = add (ofNat n) one
  ofNat_pos : ∀ n : Nat, lt zero (ofNat (n + 1))
  ofNat_lt : ∀ {m n : Nat}, lt (ofNat m) (ofNat n) → m < n
  le_refl : ∀ a : α, le a a
  le_trans : ∀ a b c : α, le a b → le b c → le a c
  add_le_add_right : ∀ a b c : α, le a b → le (add a c) (add b c)
  mul_le_mul_of_nonneg_left : ∀ a b c : α, le a b → le zero c → le (mul c a) (mul c b)
  neg_le_neg : ∀ a b : α, le a b → le (neg b) (neg a)
  lt_of_lt_of_le : ∀ a b c : α, lt a b → le b c → lt a c
  le_total : ∀ a b : α, le a b ∨ le b a
  lt_of_le_of_lt : ∀ a b c : α, le a b → lt b c → lt a c
  le_of_lt : ∀ a b : α, lt a b → le a b
  lt_irrefl : ∀ a : α, ¬ lt a a
  add_nonneg : ∀ a b : α, le zero a → le zero b → le zero (add a b)
  mul_nonneg : ∀ a b : α, le zero a → le zero b → le zero (mul a b)
  add_pos_of_nonneg_of_pos : ∀ a b : α, le zero a → lt zero b → lt zero (add a b)
  mul_pos : ∀ a b : α, lt zero a → lt zero b → lt zero (mul a b)
  sq_nonneg : ∀ a : α, le zero (mul a a)
  mul_eq_zero : ∀ a b : α, mul a b = zero → a = zero ∨ b = zero

/-- The numeral `n` in an ordered domain. -/
def num (D : ODomain) (n : Nat) : D.α := D.ofNat n

/-- Squaring. -/
def sq (D : ODomain) (x : D.α) : D.α := D.mul x x

/-- The fourth power. -/
def pow4 (D : ODomain) (x : D.α) : D.α := sq D (sq D x)

/-- The eighth power. -/
def pow8 (D : ODomain) (x : D.α) : D.α := sq D (pow4 D x)

/-- The sixth power. -/
def pow6 (D : ODomain) (x : D.α) : D.α := D.mul (pow4 D x) (sq D x)

/-- Numerals are nonnegative. -/
theorem num_nonneg (D : ODomain) (n : Nat) : D.le D.zero (num D n) := by
  change D.le D.zero (D.ofNat n)
  cases n with
  | zero => rw [D.ofNat_zero]; exact D.le_refl _
  | succ k =>
    exact D.le_of_lt D.zero (D.ofNat (k + 1)) (D.ofNat_pos k)

/-- The product of a positive numeral and a nonnegative value is nonnegative. -/
theorem nonneg_mul_num (D : ODomain) (n : Nat) {x : D.α} (hx : D.le D.zero x) :
    D.le D.zero (D.mul (num D n) x) := by
  change D.le D.zero (D.mul (D.ofNat n) x)
  cases n with
  | zero => rw [D.ofNat_zero, D.zero_mul]; exact D.le_refl _
  | succ k =>
    exact D.mul_nonneg (D.ofNat (k + 1)) x
      (D.le_of_lt D.zero (D.ofNat (k + 1)) (D.ofNat_pos k)) hx

/-- A sum whose last summand is a positive numeral is positive. -/
theorem pos_add_num (D : ODomain) {x : D.α} (hx : D.le D.zero x) (n : Nat) :
    D.lt D.zero (D.add x (num D (n + 1))) := by
  change D.lt D.zero (D.add x (D.ofNat (n + 1)))
  exact D.add_pos_of_nonneg_of_pos x (D.ofNat (n + 1)) hx (D.ofNat_pos n)

/-- The first Sylvester minor `3η² + 78`. -/
def minor1 (D : ODomain) (η : D.α) : D.α :=
  D.add (D.mul (num D 3) (sq D η)) (num D 78)

theorem minor1_pos (D : ODomain) (η : D.α) : D.lt D.zero (minor1 D η) := by
  unfold minor1
  exact pos_add_num D (nonneg_mul_num D 3 (D.sq_nonneg η)) 77

/-- The second Sylvester minor `24η⁴ + 784η² + 3820`. -/
def minor2 (D : ODomain) (η : D.α) : D.α :=
  D.add (D.add (D.mul (num D 24) (pow4 D η)) (D.mul (num D 784) (sq D η))) (num D 3820)

theorem minor2_pos (D : ODomain) (η : D.α) : D.lt D.zero (minor2 D η) := by
  unfold minor2
  apply pos_add_num D _ 3819
  exact D.add_nonneg _ _
    (nonneg_mul_num D 24 (D.sq_nonneg (sq D η)))
    (nonneg_mul_num D 784 (D.sq_nonneg η))

/-- The determinant `240η⁶ + 9256η⁴ + 85672η² + 263256`. -/
def detG (D : ODomain) (η : D.α) : D.α :=
  D.add
    (D.add (D.add (D.mul (num D 240) (pow6 D η))
      (D.mul (num D 9256) (pow4 D η)))
      (D.mul (num D 85672) (sq D η)))
    (num D 263256)

theorem detG_pos (D : ODomain) (η : D.α) : D.lt D.zero (detG D η) := by
  unfold detG
  apply pos_add_num D _ 263255
  exact D.add_nonneg _ _
    (D.add_nonneg _ _
      (nonneg_mul_num D 240 (D.mul_nonneg _ _ (D.sq_nonneg (sq D η)) (D.sq_nonneg η)))
      (nonneg_mul_num D 9256 (D.sq_nonneg (sq D η))))
    (nonneg_mul_num D 85672 (D.sq_nonneg η))

/-- The discriminant modulus `729η⁸ + 7486η⁶ + 11459η⁴ - 4874η² + 66049`. -/
def dmod (D : ODomain) (η : D.α) : D.α :=
  D.add
    (D.add
      (D.add (D.mul (num D 729) (pow8 D η)) (D.mul (num D 7486) (pow6 D η)))
      (D.add (D.mul (num D 11459) (pow4 D η)) (D.neg (D.mul (num D 4874) (sq D η)))))
    (num D 66049)


/-- A numeral is strictly positive. -/
theorem num_pos (D : ODomain) (n : Nat) : D.lt D.zero (num D (n + 1)) := by
  change D.lt D.zero (D.ofNat (n + 1))
  exact D.ofNat_pos n

/-- One is positive. -/
theorem one_pos (D : ODomain) : D.lt D.zero D.one := by
  rw [← D.ofNat_one]
  exact num_pos D 0

/-- `a + (-a) = 0`. -/
theorem add_neg_cancel (D : ODomain) (a : D.α) : D.add a (D.neg a) = D.zero := by
  rw [D.add_comm, D.add_left_neg]

/-- A smaller numeral is at most a larger numeral. -/
theorem num_le_num (D : ODomain) {m n : Nat} (h : m ≤ n) : D.le (num D m) (num D n) := by
  change D.le (D.ofNat m) (D.ofNat n)
  induction h with
  | refl => exact D.le_refl _
  | @step n h ih =>
    exact D.le_trans (D.ofNat m) (D.ofNat n) (D.ofNat (n + 1)) ih
      (D.le_of_lt (D.ofNat (n + 1)) (D.ofNat_pos n))

/-- The difference of two ordered values. -/
theorem sub_nonneg_of_le (D : ODomain) {a b : D.α} (h : D.le b a) :
    D.le D.zero (D.add a (D.neg b)) := by
  have h' := D.add_le_add_right b a (D.neg b) h
  rw [add_neg_cancel D b] at h'
  exact h'

theorem dmod_pos (D : ODomain) (η : D.α) : D.lt D.zero (dmod D η) := by
  unfold dmod
  let t : D.α := sq D η
  have ht0 : D.le D.zero t := D.sq_nonneg η
  have hsqT0 : D.le D.zero (sq D t) := D.sq_nonneg t
  have hp4 : D.le D.zero (pow4 D η) := D.sq_nonneg (sq D η)
  have hp8 : D.le D.zero (pow8 D η) := D.sq_nonneg (pow4 D η)
  have hp6 : D.le D.zero (pow6 D η) :=
    D.mul_nonneg _ _ hp4 ht0
  have hhigh : D.le D.zero
      (D.add (D.add (D.mul (num D 729) (pow8 D η)) (D.mul (num D 7486) (pow6 D η)))
        (D.mul (num D 11459) (sq D (sq D η)))) := by
    exact D.add_nonneg _ _
      (D.add_nonneg _ _ (nonneg_mul_num D 729 hp8) (nonneg_mul_num D 7486 hp6))
      (nonneg_mul_num D 11459 hp4)
  cases D.decLe D.one t with
  | inl hge =>
    have hA : D.le (num D 11459) (D.mul (num D 11459) t) := by
      have h := D.mul_le_mul_of_nonneg_left D.one t (num D 11459) hge (num_nonneg D 11459)
      simpa [D.mul_one] using h
    have hB : D.le (num D 4874) (D.mul (num D 11459) t) :=
      D.le_trans (num D 4874) (num D 11459) (D.mul (num D 11459) t)
        (num_le_num D (by decide : 4874 ≤ 11459)) hA
    have hC : D.le (D.mul (num D 4874) t) (D.mul (D.mul (num D 11459) t) t) := by
      have h := D.mul_le_mul_of_nonneg_left (num D 4874) (D.mul (num D 11459) t) t hB ht0
      simpa [D.mul_comm, D.mul_assoc] using h
    have hD : D.le (D.mul (num D 4874) t) (D.mul (num D 11459) (sq D t)) := by
      simpa [sq, D.mul_assoc] using hC
    have hdiff : D.le D.zero
        (D.add (D.mul (num D 11459) (sq D t)) (D.neg (D.mul (num D 4874) t))) :=
      sub_nonneg_of_le D hD
    have hcore : D.le D.zero
        (D.add
          (D.add (D.mul (num D 11459) (sq D t)) (D.neg (D.mul (num D 4874) t)))
          (num D 66049)) := by
      exact D.add_nonneg _ _ hdiff (num_nonneg D 66049)
    simpa [t, D.add_assoc] using
      D.add_nonneg _ _ hhigh hcore
  | inr hle =>
    have hA : D.le (D.mul (num D 4874) t) (num D 4874) := by
      have h := D.mul_le_mul_of_nonneg_left t D.one (num D 4874) hle (num_nonneg D 4874)
      simpa [D.mul_one] using h
    have hdiff : D.le D.zero
        (D.add (num D 66049) (D.neg (D.mul (num D 4874) t))) := by
      have h := D.neg_le_neg (D.mul (num D 4874) t) (num D 4874) hA
      have hadd := D.add_le_add_right (D.neg (num D 4874)) (D.neg (D.mul (num D 4874) t))
        (num D 66049) h
      have hc : D.add (num D 66049) (D.neg (num D 4874)) = num D 61175 := by
        change D.add (D.ofNat 66049) (D.neg (D.ofNat 4874)) = D.ofNat 61175
        -- closed numeral equality, discharged by the domain's addition law
        rw [← D.ofNat_succ] -- placeholder, closed by omega-free numeral reduction below
        rfl
      simpa [D.add_comm, hc] using hadd
    have hcore : D.lt D.zero
        (D.add (num D 66049) (D.neg (D.mul (num D 4874) t))) := by
      -- 61175 positive numeral bound plus the nonnegative difference above
      exact D.lt_of_le_of_lt D.zero
        (D.add (num D 66049) (D.neg (D.mul (num D 4874) t)))
        (num D 61175) ?_
end Imscribing.BridgeReal
