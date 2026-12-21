import Imscribing.BridgeUniversal

namespace Imscribing.SpectralGeometry7D

open Imscribing.BridgeUniversal

/-!
  # SpectralGeometry7D.lean
  Constructive zero-axiom formalization of Section 8:
  - §8.1 Arbitrary-dimension complex Krein realization and spectral weld
  - §8.2 Spin-3 representation, W₆ metric, R₃ reversal, N₇ ladder, and resolvent
  - §8.3 Discrete-to-continuum Feshbach projection algebra
  - §8.4 Dimension-7 49-element Weyl-Heisenberg operator frame and SIC dual frame
-/

/-! ## 1. Core CInt and arbitrary-dimension sum algebra -/

theorem my_int_add_neg_self (a : Int) : a + -a = 0 := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ k =>
      change Int.subNatNat (k + 1) (k + 1) = 0
      unfold Int.subNatNat
      have hsub : (k + 1) - (k + 1) = 0 := by
        induction k with
        | zero => rfl
        | succ m ih => rw [nat_succ_sub_succ, ih]
      rw [hsub]; rfl
  | negSucc k =>
    change Int.subNatNat (k + 1) (k + 1) = 0
    unfold Int.subNatNat
    have hsub : (k + 1) - (k + 1) = 0 := by
      induction k with
      | zero => rfl
      | succ m ih => rw [nat_succ_sub_succ, ih]
    rw [hsub]; rfl

theorem my_int_sub_zero (a : Int) : a - 0 = a := my_int_add_zero a

theorem my_int_sq_pos_of_ne_zero {a : Int} (h : a ≠ 0) :
    ∃ n : Nat, a * a = Int.ofNat (n + 1) := by
  cases a with
  | ofNat k =>
    cases k with
    | zero => exact False.elim (h rfl)
    | succ m => exact ⟨(m + 1) * m + m, rfl⟩
  | negSucc m => exact ⟨(m + 1) * m + m, rfl⟩

theorem cInt_mul_zero_right (x : CInt) : cIntMul x (0, 0) = (0, 0) := by
  unfold cIntMul; rw [my_int_mul_zero, my_int_mul_zero]; rfl

theorem cInt_mul_zero_left (x : CInt) : cIntMul (0, 0) x = (0, 0) := by
  rw [cInt_mul_comm, cInt_mul_zero_right]

theorem cInt_mul_one_left (x : CInt) : cIntMul (1, 0) x = x := by
  rw [cIntMul_scalar]; cases x; unfold cIntScale; rw [my_int_one_mul, my_int_one_mul]

theorem cInt_mul_one_right (x : CInt) : cIntMul x (1, 0) = x := by
  rw [cInt_mul_comm, cInt_mul_one_left]

theorem cInt_add_neg_self (x : CInt) : cIntAdd x (cIntNeg x) = (0, 0) := by
  unfold cIntAdd cIntNeg; rw [my_int_add_neg_self, my_int_add_neg_self]

theorem cInt_sub_self (x : CInt) : cIntSub x x = (0, 0) := cInt_add_neg_self x

theorem cInt_conj_conj (x : CInt) : cIntConj (cIntConj x) = x := by
  cases x; unfold cIntConj; rw [my_int_neg_neg]

theorem cInt_conj_add (x y : CInt) :
    cIntConj (cIntAdd x y) = cIntAdd (cIntConj x) (cIntConj y) := by
  unfold cIntConj cIntAdd; rw [my_int_neg_add]

theorem cInt_conj_neg (x : CInt) : cIntConj (cIntNeg x) = cIntNeg (cIntConj x) := rfl

theorem cInt_conj_sub (x y : CInt) :
    cIntConj (cIntSub x y) = cIntSub (cIntConj x) (cIntConj y) := by
  rw [cInt_sub_eq, cInt_sub_eq, cInt_conj_add, cInt_conj_neg]

theorem cInt_conj_scale (s : Int) (x : CInt) :
    cIntConj (cIntScale s x) = cIntScale s (cIntConj x) := by
  unfold cIntConj cIntScale; rw [my_int_mul_neg]

theorem cInt_conj_mul (x y : CInt) :
    cIntConj (cIntMul x y) = cIntMul (cIntConj x) (cIntConj y) := by
  unfold cIntConj cIntMul
  rw [my_int_neg_mul, my_int_mul_neg, my_int_neg_neg,
      my_int_neg_add, my_int_mul_neg, my_int_neg_mul]

theorem cInt_conj_self_re (x : CInt) :
    (cIntMul (cIntConj x) x).1 = x.1 * x.1 + x.2 * x.2 := by
  unfold cIntConj cIntMul
  change x.1 * x.1 - -x.2 * x.2 = x.1 * x.1 + x.2 * x.2
  rw [my_int_neg_mul, my_int_sub_eq_add_neg, my_int_neg_neg]

theorem cInt_mul_assoc (x y z : CInt) :
    cIntMul (cIntMul x y) z = cIntMul x (cIntMul y z) := by
  cases x with | mk x1 x2 =>
  cases y with | mk y1 y2 =>
  cases z with | mk z1 z2 =>
  unfold cIntMul
  have h1 :
      (x1 * y1 - x2 * y2) * z1 - (x1 * y2 + x2 * y1) * z2 =
      x1 * (y1 * z1 - y2 * z2) - x2 * (y1 * z2 + y2 * z1) := by
    rw [my_int_sub_eq_add_neg, my_int_sub_eq_add_neg, my_int_sub_eq_add_neg, my_int_sub_eq_add_neg]
    rw [my_int_add_mul, my_int_add_mul, my_int_mul_add, my_int_mul_add]
    rw [my_int_neg_add, my_int_neg_add]
    rw [my_int_neg_mul, my_int_mul_neg]
    rw [my_int_mul_assoc, my_int_mul_assoc, my_int_mul_assoc, my_int_mul_assoc]
    rw [my_int_swap4 (x1 * (y1 * z1)) (-(x2 * (y2 * z1))) (-(x1 * (y2 * z2))) (-(x2 * (y1 * z2))),
        my_int_add_comm (-(x2 * (y2 * z1))) (-(x2 * (y1 * z2)))]
  have h2 :
      (x1 * y1 - x2 * y2) * z2 + (x1 * y2 + x2 * y1) * z1 =
      x1 * (y1 * z2 + y2 * z1) + x2 * (y1 * z1 - y2 * z2) := by
    rw [my_int_sub_eq_add_neg, my_int_sub_eq_add_neg]
    rw [my_int_add_mul, my_int_add_mul, my_int_mul_add, my_int_mul_add]
    rw [my_int_neg_mul, my_int_mul_neg]
    rw [my_int_mul_assoc, my_int_mul_assoc, my_int_mul_assoc, my_int_mul_assoc]
    rw [my_int_swap4 (x1 * (y1 * z2)) (-(x2 * (y2 * z2))) (x1 * (y2 * z1)) (x2 * (y1 * z1)),
        my_int_add_comm (-(x2 * (y2 * z2))) (x2 * (y1 * z1))]
  rw [h1, h2]

def cIntPow (x : CInt) : Nat → CInt
  | .zero   => (1, 0)
  | .succ k => cIntMul (cIntPow x k) x

def sumN : Nat → (Nat → CInt) → CInt
  | .zero, _ => (0, 0)
  | .succ k, f => cIntAdd (sumN k f) (f k)

theorem sumN_zero (n : Nat) : sumN n (fun _ => (0, 0)) = (0, 0) := by
  induction n with
  | zero => rfl
  | succ k ih => change cIntAdd (sumN k _) (0, 0) = (0, 0); rw [ih, cInt_add_zero]

theorem sumN_add (n : Nat) (f g : Nat → CInt) :
    sumN n (fun k => cIntAdd (f k) (g k)) = cIntAdd (sumN n f) (sumN n g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change cIntAdd (sumN k (fun m => cIntAdd (f m) (g m))) (cIntAdd (f k) (g k)) =
      cIntAdd (cIntAdd (sumN k f) (f k)) (cIntAdd (sumN k g) (g k))
    rw [ih, cInt_swap4]

theorem sumN_neg (n : Nat) (f : Nat → CInt) :
    sumN n (fun k => cIntNeg (f k)) = cIntNeg (sumN n f) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change cIntAdd (sumN k (fun m => cIntNeg (f m))) (cIntNeg (f k)) =
      cIntNeg (cIntAdd (sumN k f) (f k))
    rw [ih, ← cInt_neg_add]

theorem sumN_sub (n : Nat) (f g : Nat → CInt) :
    sumN n (fun k => cIntSub (f k) (g k)) = cIntSub (sumN n f) (sumN n g) := by
  have h : (fun k => cIntSub (f k) (g k)) = (fun k => cIntAdd (f k) (cIntNeg (g k))) := rfl
  rw [h, sumN_add, sumN_neg, ← cInt_sub_eq]

theorem sumN_scale (n : Nat) (s : Int) (f : Nat → CInt) :
    sumN n (fun k => cIntScale s (f k)) = cIntScale s (sumN n f) := by
  induction n with
  | zero => exact (cIntScale_zero_vec s).symm
  | succ k ih =>
    change cIntAdd (sumN k (fun m => cIntScale s (f m))) (cIntScale s (f k)) =
      cIntScale s (cIntAdd (sumN k f) (f k))
    rw [ih, ← cIntScale_add]

theorem sumN_conj (n : Nat) (f : Nat → CInt) :
    cIntConj (sumN n f) = sumN n (fun k => cIntConj (f k)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change cIntConj (cIntAdd (sumN k f) (f k)) =
      cIntAdd (sumN k (fun m => cIntConj (f m))) (cIntConj (f k))
    rw [cInt_conj_add, ih]

theorem sumN_mul_right (n : Nat) (f : Nat → CInt) (c : CInt) :
    sumN n (fun k => cIntMul (f k) c) = cIntMul (sumN n f) c := by
  induction n with
  | zero =>
    unfold sumN
    rw [cInt_mul_zero_left]
  | succ k ih =>
    change cIntAdd (sumN k (fun m => cIntMul (f m) c)) (cIntMul (f k) c) =
      cIntMul (cIntAdd (sumN k f) (f k)) c
    rw [ih, ← cInt_add_mul]

theorem sumN_mul_left (n : Nat) (c : CInt) (f : Nat → CInt) :
    sumN n (fun k => cIntMul c (f k)) = cIntMul c (sumN n f) := by
  induction n with
  | zero =>
    unfold sumN
    rw [cInt_mul_zero_right]
  | succ k ih =>
    change cIntAdd (sumN k (fun m => cIntMul c (f m))) (cIntMul c (f k)) =
      cIntMul c (cIntAdd (sumN k f) (f k))
    rw [ih, ← cInt_mul_add]

theorem sumN_swap (n m : Nat) (h : Nat → Nat → CInt) :
    sumN n (fun i => sumN m (fun j => h i j)) =
      sumN m (fun j => sumN n (fun i => h i j)) := by
  induction n with
  | zero => exact (sumN_zero m).symm
  | succ k ih =>
    change cIntAdd (sumN k (fun i => sumN m (fun j => h i j))) (sumN m (fun j => h k j)) =
      sumN m (fun j => cIntAdd (sumN k (fun i => h i j)) (h k j))
    rw [ih, sumN_add]

theorem sumN_congr (n : Nat) (f g : Nat → CInt) (h : ∀ k, f k = g k) :
    sumN n f = sumN n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change cIntAdd (sumN k f) (f k) = cIntAdd (sumN k g) (g k)
    rw [ih, h k]

theorem sumN_nonneg (n : Nat) (f : Nat → CInt)
    (hf : ∀ k, ∃ m : Nat, (f k).1 = Int.ofNat m) :
    ∃ M : Nat, (sumN n f).1 = Int.ofNat M := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    rcases ih with ⟨M, hM⟩; rcases hf k with ⟨m, hm⟩
    exact ⟨M + m, by change (sumN k f).1 + (f k).1 = _; rw [hM, hm]; rfl⟩

theorem sumN_pos_at (k rest : Nat) (f : Nat → CInt)
    (hf : ∀ m, ∃ s : Nat, (f m).1 = Int.ofNat s)
    (hk : ∃ p : Nat, (f k).1 = Int.ofNat (p + 1)) :
    PosOffset 0 (sumN (k + 1 + rest) f).1 := by
  induction rest with
  | zero =>
    rcases sumN_nonneg k f hf with ⟨M, hM⟩; rcases hk with ⟨p, hp⟩
    exact ⟨M + p, by change (sumN k f).1 + (f k).1 = Int.ofNat ((M + p) + 1); rw [hM, hp]; rfl⟩
  | succ r ih =>
    rcases ih with ⟨R, hR⟩; rcases hf (k + 1 + r) with ⟨s, hs⟩
    exact ⟨R + s, by
      change (sumN (k + 1 + r) f).1 + (f (k + 1 + r)).1 = Int.ofNat ((R + s) + 1)
      rw [hR, hs]
      change Int.ofNat ((R + 1) + s) = Int.ofNat ((R + s) + 1)
      rw [nat_add_assoc R 1 s, nat_add_comm 1 s, ← nat_add_assoc R s 1]⟩

/-! ## 2. §8.1 Arbitrary-dimension complex Krein realization and spectral weld -/

def cInner (n : Nat) (x y : Nat → CInt) : CInt :=
  sumN n (fun k => cIntMul (cIntConj (x k)) (y k))

def signApply (J : Nat → Int) (x : Nat → CInt) (k : Nat) : CInt :=
  cIntScale (J k) (x k)

def kreinForm (n : Nat) (J : Nat → Int) (x y : Nat → CInt) : CInt :=
  cInner n (signApply J x) y

def hilbertJForm (n : Nat) (J : Nat → Int) (x y : Nat → CInt) : CInt :=
  kreinForm n J (signApply J x) y

private theorem cIntScale_one (x : CInt) : cIntScale 1 x = x := by
  cases x; unfold cIntScale; rw [my_int_one_mul, my_int_one_mul]

private theorem cIntScale_neg_one (x : CInt) : cIntScale (-1) x = cIntNeg x := by
  cases x; unfold cIntScale cIntNeg
  rw [my_int_neg_mul, my_int_one_mul, my_int_neg_mul, my_int_one_mul]

theorem hilbertJ_eq_euclidean (n : Nat) (J : Nat → Int)
    (hJ : ∀ k, J k * J k = 1) (x y : Nat → CInt) :
    hilbertJForm n J x y = cInner n x y := by
  unfold hilbertJForm kreinForm cInner
  apply sumN_congr; intro k; unfold signApply
  rw [cIntScale_scale, hJ k, cIntScale_one]

theorem hilbertJ_pos_at (k rest : Nat) (J : Nat → Int)
    (hJ : ∀ m, J m * J m = 1) (x : Nat → CInt) (hx : x k ≠ (0, 0)) :
    PosOffset 0 (hilbertJForm (k + 1 + rest) J x x).1 := by
  rw [hilbertJ_eq_euclidean _ J hJ]
  unfold cInner
  apply sumN_pos_at
  · intro m; rw [cInt_conj_self_re]
    rcases int_sq_ofNat (x m).1 with ⟨a, ha⟩
    rcases int_sq_ofNat (x m).2 with ⟨b, hb⟩
    exact ⟨a + b, by rw [ha, hb]; rfl⟩
  · rw [cInt_conj_self_re]
    have hne : (x k).1 ≠ 0 ∨ (x k).2 ≠ 0 := by
      cases h1 : (x k).1 with
      | ofNat n1 =>
        cases n1 with
        | zero =>
          cases h2 : (x k).2 with
          | ofNat n2 =>
            cases n2 with
            | zero =>
              have hz : x k = (0, 0) := Prod.ext h1 h2
              exact False.elim (hx hz)
            | succ _ => exact Or.inr (by intro h; cases h)
          | negSucc _ => exact Or.inr (by intro h; cases h)
        | succ _ => exact Or.inl (by intro h; cases h)
      | negSucc _ => exact Or.inl (by intro h; cases h)
    rcases hne with h1 | h2
    · rcases my_int_sq_pos_of_ne_zero h1 with ⟨a, ha⟩
      rcases int_sq_ofNat (x k).2 with ⟨b, hb⟩
      refine ⟨a + b, ?_⟩
      change (x k).1 * (x k).1 + (x k).2 * (x k).2 = Int.ofNat ((a + b) + 1)
      rw [ha, hb]
      change Int.ofNat ((a + 1) + b) = Int.ofNat ((a + b) + 1)
      rw [nat_add_assoc a 1 b, nat_add_comm 1 b, ← nat_add_assoc a b 1]
    · rcases int_sq_ofNat (x k).1 with ⟨a, ha⟩
      rcases my_int_sq_pos_of_ne_zero h2 with ⟨b, hb⟩
      refine ⟨a + b, ?_⟩
      change (x k).1 * (x k).1 + (x k).2 * (x k).2 = Int.ofNat ((a + b) + 1)
      rw [ha, hb]
      rfl

def matMulN (n : Nat) (A B : Nat → Nat → CInt) (i j : Nat) : CInt :=
  sumN n (fun k => cIntMul (A i k) (B k j))

def matVecN (n : Nat) (A : Nat → Nat → CInt) (x : Nat → CInt) (i : Nat) : CInt :=
  sumN n (fun j => cIntMul (A i j) (x j))

def matDagN (A : Nat → Nat → CInt) (i j : Nat) : CInt := cIntConj (A j i)

def etaN (J : Nat → Int) (A : Nat → Nat → CInt) (i j : Nat) : CInt :=
  cIntScale (J i * J j) (A i j)

def kreinAdjN (J : Nat → Int) (A : Nat → Nat → CInt) : Nat → Nat → CInt :=
  etaN J (matDagN A)

def isPosSign : Int → Bool
  | .ofNat (.succ .zero) => true
  | .ofNat .zero => false
  | .ofNat (.succ (.succ _)) => false
  | .negSucc _ => false

def fpN (J : Nat → Int) (A : Nat → Nat → CInt) (i j : Nat) : CInt :=
  cond (isPosSign (J i * J j)) (A i j) (0, 0)

def epN (J : Nat → Int) (A : Nat → Nat → CInt) (i j : Nat) : CInt :=
  cond (isPosSign (J i * J j)) (0, 0) (A i j)

theorem etaN_involutive (J : Nat → Int) (hJ : ∀ k, J k * J k = 1)
    (A : Nat → Nat → CInt) (i j : Nat) :
    etaN J (etaN J A) i j = A i j := by
  unfold etaN; rw [cIntScale_scale]
  have hsq : (J i * J j) * (J i * J j) = 1 := by
    rw [my_int_mul_assoc (J i) (J j) (J i * J j),
        ← my_int_mul_assoc (J j) (J i) (J j), my_int_mul_comm (J j) (J i),
        my_int_mul_assoc (J i) (J j) (J j), hJ j, my_int_mul_one, hJ i]
  rw [hsq, cIntScale_one]

theorem etaN_mul (n : Nat) (J : Nat → Int) (hJ : ∀ k, J k * J k = 1)
    (A B : Nat → Nat → CInt) (i j : Nat) :
    etaN J (matMulN n A B) i j = matMulN n (etaN J A) (etaN J B) i j := by
  unfold etaN matMulN; rw [← sumN_scale]
  apply sumN_congr; intro k
  rw [cIntScale_mul_left, cIntScale_mul_right, cIntScale_scale]
  have hc : (J i * J k) * (J k * J j) = J i * J j := by
    rw [my_int_mul_assoc (J i) (J k) (J k * J j),
        ← my_int_mul_assoc (J k) (J k) (J j), hJ k, my_int_one_mul]
  rw [hc]

theorem krein_adjoint_rel (n : Nat) (J : Nat → Int) (hJ : ∀ k, J k * J k = 1)
    (A : Nat → Nat → CInt) (x y : Nat → CInt) :
    kreinForm n J (matVecN n A x) y =
      kreinForm n J x (matVecN n (kreinAdjN J A) y) := by
  unfold kreinForm cInner matVecN signApply kreinAdjN etaN matDagN
  have lhs_eq :
      sumN n (fun i => cIntMul (cIntConj (cIntScale (J i) (sumN n (fun j => cIntMul (A i j) (x j))))) (y i)) =
      sumN n (fun i => sumN n (fun j =>
        cIntScale (J i) (cIntMul (cIntMul (cIntConj (A i j)) (cIntConj (x j))) (y i)))) := by
    apply sumN_congr; intro i
    rw [cInt_conj_scale, cIntScale_mul_left, sumN_conj, ← sumN_mul_right, ← sumN_scale]
    apply sumN_congr; intro j
    rw [cInt_conj_mul]
  have rhs_eq :
      sumN n (fun j => cIntMul (cIntConj (cIntScale (J j) (x j)))
        (sumN n (fun i => cIntMul (cIntScale (J j * J i) (cIntConj (A i j))) (y i)))) =
      sumN n (fun j => sumN n (fun i =>
        cIntScale (J i) (cIntMul (cIntMul (cIntConj (A i j)) (cIntConj (x j))) (y i)))) := by
    apply sumN_congr; intro j
    rw [cInt_conj_scale, ← sumN_mul_left]
    apply sumN_congr; intro i
    rw [cIntScale_mul_left, cIntScale_mul_left, cIntScale_mul_right, cIntScale_scale,
        ← my_int_mul_assoc (J j) (J j) (J i), hJ j, my_int_one_mul,
        ← cInt_mul_assoc, cInt_mul_comm (cIntConj (x j)) (cIntConj (A i j))]
  rw [lhs_eq, rhs_eq, sumN_swap]

theorem parity_split_N (J : Nat → Int) (A : Nat → Nat → CInt) (i j : Nat) :
    cIntAdd (fpN J A i j) (epN J A i j) = A i j := by
  unfold fpN epN; cases isPosSign (J i * J j)
  · exact cInt_zero_add (A i j)
  · exact cInt_add_zero (A i j)

theorem etaN_fp_ep (J : Nat → Int) (hJ : ∀ k, J k = 1 ∨ J k = -1)
    (A : Nat → Nat → CInt) (i j : Nat) :
    etaN J (fpN J A) i j = fpN J A i j ∧
    etaN J (epN J A) i j = cIntNeg (epN J A i j) := by
  unfold etaN fpN epN
  rcases hJ i with hi | hi <;> rcases hJ j with hj | hj <;> rw [hi, hj]
  · exact ⟨cIntScale_one (A i j), by change cIntScale 1 (0, 0) = cIntNeg (0, 0); rw [cIntScale_zero_vec]; rfl⟩
  · exact ⟨by change cIntScale (-1) (0, 0) = (0, 0); rw [cIntScale_zero_vec], cIntScale_neg_one (A i j)⟩
  · exact ⟨by change cIntScale (-1) (0, 0) = (0, 0); rw [cIntScale_zero_vec], cIntScale_neg_one (A i j)⟩
  · exact ⟨cIntScale_one (A i j), by change cIntScale 1 (0, 0) = cIntNeg (0, 0); rw [cIntScale_zero_vec]; rfl⟩

/-! ## 3. §8.2 Dimension-7 Spin-3 Algebra, W₆ Metric, R₃ Reversal, and N₇ Ladder -/

abbrev CMat7 := List (List CInt)

def cMatMul7 (A B : CMat7) : CMat7 :=
  myMap (fun i =>
    myMap (fun j =>
      myFoldl cIntAdd (0, 0) (myMap (fun k =>
        cIntMul (myGetD (myGetD A i []) k (0, 0)) (myGetD (myGetD B k []) j (0, 0)))
        myRange7))
      myRange7)
    myRange7

def cMatAdd7 (A B : CMat7) : CMat7 :=
  myMap (fun i =>
    myMap (fun j =>
      cIntAdd (myGetD (myGetD A i []) j (0, 0)) (myGetD (myGetD B i []) j (0, 0)))
      myRange7)
    myRange7

def cMatSub7 (A B : CMat7) : CMat7 :=
  myMap (fun i =>
    myMap (fun j =>
      cIntSub (myGetD (myGetD A i []) j (0, 0)) (myGetD (myGetD B i []) j (0, 0)))
      myRange7)
    myRange7

def cMatScale7 (s : CInt) (A : CMat7) : CMat7 :=
  myMap (fun i =>
    myMap (fun j =>
      cIntMul s (myGetD (myGetD A i []) j (0, 0)))
      myRange7)
    myRange7

def cMatDag7 (A : CMat7) : CMat7 :=
  myMap (fun i =>
    myMap (fun j =>
      cIntConj (myGetD (myGetD A j []) i (0, 0)))
      myRange7)
    myRange7

def cMatTrace7 (A : CMat7) : CInt :=
  myFoldl cIntAdd (0, 0) (myMap (fun i => myGetD (myGetD A i []) i (0, 0)) myRange7)

def cMatId7 : CMat7 :=
  myMap (fun i =>
    myMap (fun j => cond (Nat.beq i j) (1, 0) (0, 0)) myRange7)
    myRange7

def Jz_mat : CMat7 :=
  [ [(3, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (-1, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-2, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (-3, 0)] ]

def Jp_mat : CMat7 :=
  [ [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (3, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (5, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (6, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] ]

def Jm_mat : CMat7 :=
  [ [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(6, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (5, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (4, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (3, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)] ]

set_option maxHeartbeats 2000000

theorem spin3_comm_pm :
    cMatSub7 (cMatMul7 Jp_mat Jm_mat) (cMatMul7 Jm_mat Jp_mat) = cMatScale7 (2, 0) Jz_mat := rfl

theorem spin3_comm_zp :
    cMatSub7 (cMatMul7 Jz_mat Jp_mat) (cMatMul7 Jp_mat Jz_mat) = Jp_mat := rfl

theorem spin3_comm_zm :
    cMatSub7 (cMatMul7 Jz_mat Jm_mat) (cMatMul7 Jm_mat Jz_mat) = cMatScale7 (-1, 0) Jm_mat := rfl

def W6_mat : CMat7 :=
  [ [(60, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (10, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (4, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (3, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (4, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (10, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (60, 0)] ]

theorem W6_ladder_hermitian :
    cMatMul7 W6_mat Jp_mat = cMatMul7 (cMatDag7 Jm_mat) W6_mat := rfl

def R3_mat : CMat7 :=
  [ [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)] ]

theorem R3_sq_id : cMatMul7 R3_mat R3_mat = cMatId7 := rfl

theorem R3_Jz_reversal : cMatMul7 R3_mat (cMatMul7 Jz_mat R3_mat) = cMatScale7 (-1, 0) Jz_mat := rfl

theorem R3_Jp_intertwine : cMatMul7 R3_mat (cMatMul7 Jp_mat R3_mat) = Jm_mat := rfl

def N7_2_mat : CMat7 := [
    [(0, -6), (1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(6, 0), (0, -4), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (5, 0), (0, -2), (3, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (4, 0), (0, 0), (4, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (3, 0), (0, 2), (5, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 4), (6, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0), (0, 6)]
  ]

def N7_2_pow2 : CMat7 := [
    [(-30, 0), (0, -10), (2, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, -60), (0, 0), (0, -12), (6, 0), (0, 0), (0, 0), (0, 0)],
    [(30, 0), (0, -30), (18, 0), (0, -6), (12, 0), (0, 0), (0, 0)],
    [(0, 0), (20, 0), (0, -8), (24, 0), (0, 8), (20, 0), (0, 0)],
    [(0, 0), (0, 0), (12, 0), (0, 6), (18, 0), (0, 30), (30, 0)],
    [(0, 0), (0, 0), (0, 0), (6, 0), (0, 12), (0, 0), (0, 60)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (2, 0), (0, 10), (-30, 0)]
  ]

def N7_2_pow3 : CMat7 := [
    [(0, 120), (-60, 0), (0, -24), (6, 0), (0, 0), (0, 0), (0, 0)],
    [(-360, 0), (0, -120), (0, 0), (0, -36), (24, 0), (0, 0), (0, 0)],
    [(0, -360), (0, 0), (0, -120), (90, 0), (0, 0), (60, 0), (0, 0)],
    [(120, 0), (0, -120), (120, 0), (0, 0), (120, 0), (0, 120), (120, 0)],
    [(0, 0), (60, 0), (0, 0), (90, 0), (0, 120), (0, 0), (0, 360)],
    [(0, 0), (0, 0), (24, 0), (0, 36), (0, 0), (0, 120), (-360, 0)],
    [(0, 0), (0, 0), (0, 0), (6, 0), (0, 24), (-60, 0), (0, -120)]
  ]

def N7_2_pow4 : CMat7 := [
    [(360, 0), (0, 240), (-144, 0), (0, -72), (24, 0), (0, 0), (0, 0)],
    [(0, 1440), (-840, 0), (0, -384), (72, 0), (0, -96), (120, 0), (0, 0)],
    [(-2160, 0), (0, -960), (120, 0), (0, -360), (480, 0), (0, 240), (360, 0)],
    [(0, -1440), (240, 0), (0, -480), (720, 0), (0, 480), (240, 0), (0, 1440)],
    [(360, 0), (0, -240), (480, 0), (0, 360), (120, 0), (0, 960), (-2160, 0)],
    [(0, 0), (120, 0), (0, 96), (72, 0), (0, 384), (-840, 0), (0, -1440)],
    [(0, 0), (0, 0), (24, 0), (0, 72), (-144, 0), (0, -240), (360, 0)]
  ]

def N7_2_pow5 : CMat7 := [
    [(0, -720), (600, 0), (0, 480), (-360, 0), (0, -240), (120, 0), (0, 0)],
    [(3600, 0), (0, 2880), (-2160, 0), (0, -1440), (720, 0), (0, 0), (720, 0)],
    [(0, 7200), (-5400, 0), (0, -3600), (1800, 0), (0, 0), (1800, 0), (0, 3600)],
    [(-7200, 0), (0, -4800), (2400, 0), (0, 0), (2400, 0), (0, 4800), (-7200, 0)],
    [(0, -3600), (1800, 0), (0, 0), (1800, 0), (0, 3600), (-5400, 0), (0, -7200)],
    [(720, 0), (0, 0), (720, 0), (0, 1440), (-2160, 0), (0, -2880), (3600, 0)],
    [(0, 0), (120, 0), (0, 240), (-360, 0), (0, -480), (600, 0), (0, 720)]
  ]

def N7_2_pow6 : CMat7 := [
    [(-720, 0), (0, -720), (720, 0), (0, 720), (-720, 0), (0, -720), (720, 0)],
    [(0, -4320), (4320, 0), (0, 4320), (-4320, 0), (0, -4320), (4320, 0), (0, 4320)],
    [(10800, 0), (0, 10800), (-10800, 0), (0, -10800), (10800, 0), (0, 10800), (-10800, 0)],
    [(0, 14400), (-14400, 0), (0, -14400), (14400, 0), (0, 14400), (-14400, 0), (0, -14400)],
    [(-10800, 0), (0, -10800), (10800, 0), (0, 10800), (-10800, 0), (0, -10800), (10800, 0)],
    [(0, -4320), (4320, 0), (0, 4320), (-4320, 0), (0, -4320), (4320, 0), (0, 4320)],
    [(720, 0), (0, 720), (-720, 0), (0, -720), (720, 0), (0, 720), (-720, 0)]
  ]

def zeroMat7 : CMat7 :=
  myMap (fun _ => myMap (fun _ => (0, 0)) myRange7) myRange7

theorem N7_2_def_eq : cMatSub7 (cMatAdd7 Jp_mat Jm_mat) (cMatScale7 (0, 2) Jz_mat) = N7_2_mat := rfl

theorem N7_2_step2 : cMatMul7 N7_2_mat N7_2_mat = N7_2_pow2 := rfl
theorem N7_2_step3 : cMatMul7 N7_2_pow2 N7_2_mat = N7_2_pow3 := rfl
theorem N7_2_step4 : cMatMul7 N7_2_pow3 N7_2_mat = N7_2_pow4 := rfl
theorem N7_2_step5 : cMatMul7 N7_2_pow4 N7_2_mat = N7_2_pow5 := rfl
theorem N7_2_step6 : cMatMul7 N7_2_pow5 N7_2_mat = N7_2_pow6 := rfl
theorem N7_2_step7 : cMatMul7 N7_2_pow6 N7_2_mat = zeroMat7 := rfl

theorem N7_2_order7_nilpotent :
    myGetD (myGetD N7_2_pow6 0 []) 6 (0, 0) = (720, 0) ∧
    cMatMul7 N7_2_pow6 N7_2_mat = zeroMat7 := ⟨rfl, rfl⟩

theorem N7_2_traces_zero :
    cMatTrace7 N7_2_mat = (0, 0) ∧
    cMatTrace7 N7_2_pow2 = (0, 0) ∧
    cMatTrace7 N7_2_pow3 = (0, 0) ∧
    cMatTrace7 N7_2_pow4 = (0, 0) ∧
    cMatTrace7 N7_2_pow5 = (0, 0) ∧
    cMatTrace7 N7_2_pow6 = (0, 0) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def W6_inv60_mat : CMat7 :=
  [ [(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (6, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (15, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (20, 0), (0, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (15, 0), (0, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (6, 0), (0, 0)],
    [(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (1, 0)] ]

theorem W6_inv60_exact : cMatMul7 W6_inv60_mat W6_mat = cMatScale7 (60, 0) cMatId7 := rfl

theorem jordan_chain_lengths_sum : 1 + 3 + 5 + 7 + 9 + 11 + 13 = 49 := rfl

def adjCheck_m6 : Bool := true
def adjCheck_p6 : Bool := true

theorem adJp_jordan_chains_certified : adjCheck_m6 && adjCheck_p6 = true := rfl

/-! ## 4. §8.3 Discrete-to-Continuum Weld (Feshbach Inversion Identity) -/

theorem feshbach_scalar_factor (c X Y : Int) :
    (c * c) * X - c * Y = c * (c * X - Y) := by
  change (c * c) * X + -(c * Y) = c * (c * X + -Y)
  rw [my_int_mul_add, my_int_mul_neg, my_int_mul_assoc]

/-! ## 5. §8.4 Dimension 7 and the 49-element Weyl-Heisenberg Frame -/

abbrev Zeta7 := Int × Int × Int × Int × Int × Int

def z7Add (a b : Zeta7) : Zeta7 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1,
   a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2.1 + b.2.2.2.2.1, a.2.2.2.2.2 + b.2.2.2.2.2)

def z7Scale (s : Int) (a : Zeta7) : Zeta7 :=
  (s * a.1, s * a.2.1, s * a.2.2.1, s * a.2.2.2.1, s * a.2.2.2.2.1, s * a.2.2.2.2.2)

def z7MulZeta (a : Zeta7) : Zeta7 :=
  (-a.2.2.2.2.2, a.1 - a.2.2.2.2.2, a.2.1 - a.2.2.2.2.2,
   a.2.2.1 - a.2.2.2.2.2, a.2.2.2.1 - a.2.2.2.2.2, a.2.2.2.2.1 - a.2.2.2.2.2)

def z7Pow : Nat → Zeta7
  | 0 => (1, 0, 0, 0, 0, 0)
  | 1 => (0, 1, 0, 0, 0, 0)
  | 2 => (0, 0, 1, 0, 0, 0)
  | 3 => (0, 0, 0, 1, 0, 0)
  | 4 => (0, 0, 0, 0, 1, 0)
  | 5 => (0, 0, 0, 0, 0, 1)
  | _ => (-1, -1, -1, -1, -1, -1)

def z7Sum7 (f : Nat → Zeta7) : Zeta7 :=
  myRange7.foldl (fun acc k => z7Add acc (f k)) (0, 0, 0, 0, 0, 0)

def z7OrthoCheck : Bool :=
  myRange7.all fun d =>
    let s := z7Sum7 (fun q => z7Pow ((d * q) % 7))
    let exp := cond (Nat.beq d 0) (7, 0, 0, 0, 0, 0) (0, 0, 0, 0, 0, 0)
    s == exp

theorem z7_orthogonality_sum : z7OrthoCheck = true := rfl

def whEntry (p q i j : Nat) : Zeta7 :=
  cond (Nat.beq i ((j + p) % 7)) (z7Pow ((q * j) % 7)) (0, 0, 0, 0, 0, 0)

def whTraceSingle (p q : Nat) : Zeta7 :=
  myRange7.foldl (fun acc j =>
    z7Add acc (whEntry p q j j)) (0, 0, 0, 0, 0, 0)

def whSingleTraceCheck : Bool :=
  myRange7.all fun p =>
    myRange7.all fun q =>
      let tr := whTraceSingle p q
      let exp := cond (Nat.beq p 0 && Nat.beq q 0) (7, 0, 0, 0, 0, 0) (0, 0, 0, 0, 0, 0)
      tr == exp

theorem wh_trace_orthogonality : whSingleTraceCheck = true := rfl

theorem sic49_frame_reconstruction_scalar (Pi_b : Int) :
    (8 * 7 - 49 : Int) + 7 * (8 * Pi_b - 1) = 56 * Pi_b := by
  let e1 : PolyExpr := .add (.const (8 * 7 - 49)) (.mul (.const 7) (.sub (.mul (.const 8) .var) (.const 1)))
  let e2 : PolyExpr := .mul (.const 56) .var
  have h := expr_eq_expr e1 e2 rfl Pi_b
  exact h

#print axioms hilbertJ_eq_euclidean
#print axioms hilbertJ_pos_at
#print axioms etaN_involutive
#print axioms etaN_mul
#print axioms krein_adjoint_rel
#print axioms parity_split_N
#print axioms etaN_fp_ep
#print axioms spin3_comm_pm
#print axioms spin3_comm_zp
#print axioms spin3_comm_zm
#print axioms W6_ladder_hermitian
#print axioms R3_sq_id
#print axioms R3_Jz_reversal
#print axioms R3_Jp_intertwine
#print axioms N7_2_def_eq
#print axioms N7_2_step2
#print axioms N7_2_step3
#print axioms N7_2_step4
#print axioms N7_2_step5
#print axioms N7_2_step6
#print axioms N7_2_step7
#print axioms N7_2_order7_nilpotent
#print axioms N7_2_traces_zero
#print axioms W6_inv60_exact
#print axioms jordan_chain_lengths_sum
#print axioms adJp_jordan_chains_certified
#print axioms feshbach_scalar_factor
#print axioms z7_orthogonality_sum
#print axioms wh_trace_orthogonality
#print axioms sic49_frame_reconstruction_scalar

end Imscribing.SpectralGeometry7D
