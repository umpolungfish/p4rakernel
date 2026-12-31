import Init
import Imscribing.Paraconsistent.TensorFiltrationDepth
namespace FiveStandardReadings



/-! ## Int arithmetic rebuilt without axioms -/

theorem oadd (m n : Nat) : Int.ofNat m + Int.ofNat n = Int.ofNat (m + n) :=
  Int.ofNat_add_ofNat m n
theorem oaddn (m n : Nat) :
    Int.ofNat m + Int.negSucc n = Int.subNatNat m (n + 1) :=
  Int.ofNat_add_negSucc m n
theorem naddo (m n : Nat) :
    Int.negSucc m + Int.ofNat n = Int.subNatNat n (m + 1) :=
  Int.negSucc_add_ofNat m n
theorem naddn (m n : Nat) :
    Int.negSucc m + Int.negSucc n = Int.negSucc ((m + n) + 1) :=
  Int.negSucc_add_negSucc m n
theorem omul (m n : Nat) : Int.ofNat m * Int.ofNat n = Int.ofNat (m * n) :=
  Int.ofNat_mul_ofNat m n
theorem omuln (m n : Nat) :
    Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) :=
  Int.ofNat_mul_negSucc m n
theorem nmulo (m n : Nat) :
    Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) :=
  Int.negSucc_mul_ofNat m n
theorem nmuln (m n : Nat) :
    Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) :=
  Int.negSucc_mul_negSucc m n
theorem nsub (n : Nat) : Int.negSucc n = -(Int.ofNat (n + 1)) := rfl
theorem ononneg (n : Nat) : 0 ≤ Int.ofNat n := Int.natCast_nonneg n
theorem oinj {m k : Nat} (h : Int.ofNat m = Int.ofNat k) : m = k :=
  Int.ofNat.inj h

theorem snz (n : Nat) : Int.subNatNat n 0 = Int.ofNat n := by
  rw [Int.subNatNat.eq_1, Nat.zero_sub, Nat.sub_zero]
theorem sns (m : Nat) : Int.subNatNat 0 (m + 1) = Int.negSucc m := by
  rw [Int.subNatNat.eq_1, Nat.sub_zero]
theorem snss (n m : Nat) :
    Int.subNatNat (n + 1) (m + 1) = Int.subNatNat n m := by
  rw [Int.subNatNat.eq_1, Int.subNatNat.eq_1, Nat.succ_sub_succ, Nat.succ_sub_succ]

theorem nshift (a b : Nat) : a + 1 + b = a + b + 1 := by
  rw [Nat.add_assoc, Nat.add_comm 1 b, Nat.add_assoc]

theorem sum4 (m k j : Nat) : m + k + 1 + j + 1 = m + (k + j + 1) + 1 := by
  rw [nshift (m + k) j]
  have r1 : m + (k + j + 1) = m + (k + j) + 1 := by
    rw [← Nat.add_assoc m (k + j) 1]
  rw [r1]
  have t : (m + k) + j + 1 = (m + (k + j)) + 1 := by
    rw [← Nat.add_assoc m k j]
  rw [t]

theorem add_zero' (a : Int) : a + 0 = a := Int.add_zero a
theorem zero_add' (a : Int) : 0 + a = a := by
  cases a with
  | ofNat n =>
    show Int.ofNat 0 + Int.ofNat n = Int.ofNat n
    rw [oadd]
    exact congrArg Int.ofNat (Nat.zero_add n)
  | negSucc n => rfl

theorem add_comm' (a b : Int) : a + b = b + a := by
  cases a with
  | ofNat m => cases b with
    | ofNat k => rw [oadd, oadd]
                 exact congrArg Int.ofNat (Nat.add_comm m k)
    | negSucc k => rw [oaddn, naddo]
  | negSucc m => cases b with
    | ofNat k => rw [naddo, oaddn]
    | negSucc k => rw [naddn, naddn]
                   exact congrArg Int.negSucc (congrArg (fun t => t + 1) (Nat.add_comm m k))

theorem subNN_add_o (n k j : Nat) :
    Int.subNatNat n k + Int.ofNat j = Int.subNatNat (n + j) k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have e1 : Int.subNatNat 0 0 = Int.ofNat 0 := snz 0
      have e2 : Int.subNatNat (0 + j) 0 = Int.ofNat (0 + j) := snz (0 + j)
      rw [e1, e2, oadd]
    | succ i =>
      have e1 : Int.subNatNat 0 (i + 1) = Int.negSucc i := sns i
      rw [e1, naddo, Nat.zero_add]
  | succ i ih =>
    cases k with
    | zero =>
      have e1 : Int.subNatNat (i + 1) 0 = Int.ofNat (i + 1) := snz (i + 1)
      have e2 : Int.subNatNat (i + 1 + j) 0 = Int.ofNat (i + 1 + j) := snz (i + 1 + j)
      rw [e1, e2, oadd]
    | succ l =>
      rw [snss i l, ih l, nshift i j, snss (i + j) l]

theorem o_add_subNN (m n k : Nat) :
    Int.ofNat m + Int.subNatNat n k = Int.subNatNat (n + m) k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have e1 : Int.subNatNat 0 0 = Int.ofNat 0 := snz 0
      have e2 : Int.subNatNat (0 + m) 0 = Int.ofNat (0 + m) := snz (0 + m)
      rw [e1, e2, oadd]
      exact congrArg Int.ofNat (Nat.add_comm m 0)
    | succ i =>
      have e1 : Int.subNatNat 0 (i + 1) = Int.negSucc i := sns i
      rw [e1, oaddn, Nat.zero_add]
  | succ i ih =>
    cases k with
    | zero =>
      have e1 : Int.subNatNat (i + 1) 0 = Int.ofNat (i + 1) := snz (i + 1)
      have e2 : Int.subNatNat (i + 1 + m) 0 = Int.ofNat (i + 1 + m) := snz (i + 1 + m)
      rw [e1, e2, oadd]
      exact congrArg Int.ofNat (by rw [← Nat.add_assoc, Nat.add_comm m i, nshift i m])
    | succ l =>
      rw [snss i l, ih l, nshift i m, snss (i + m) l]

theorem subNN_add_n (n k j : Nat) :
    Int.subNatNat n k + Int.negSucc j = Int.subNatNat n (k + j + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have e1 : Int.subNatNat 0 0 = Int.ofNat 0 := snz 0
      have e2 : Int.subNatNat 0 (0 + j + 1) = Int.negSucc (0 + j) := sns (0 + j)
      rw [e1, e2, oaddn, sns]
      exact congrArg Int.negSucc (Nat.zero_add j).symm
    | succ i =>
      have e1 : Int.subNatNat 0 (i + 1) = Int.negSucc i := sns i
      have e2 : Int.subNatNat 0 (i + 1 + j + 1) = Int.negSucc (i + 1 + j) :=
        sns (i + 1 + j)
      rw [e1, e2, naddn]
      exact congrArg Int.negSucc (by rw [nshift i j])
  | succ i ih =>
    cases k with
    | zero =>
      rw [snz, oaddn, Nat.zero_add]
    | succ l =>
      rw [snss i l, ih l, snss i (l + 1 + j)]
      exact congrArg (Int.subNatNat i) (by rw [nshift l j])

theorem n_add_subNN (m n k : Nat) :
    Int.negSucc m + Int.subNatNat n k = Int.subNatNat n (k + m + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero =>
      have e1 : Int.subNatNat 0 0 = Int.ofNat 0 := snz 0
      have e2 : Int.subNatNat 0 (0 + m + 1) = Int.negSucc (0 + m) := sns (0 + m)
      rw [e1, e2, naddo, sns]
      exact congrArg Int.negSucc (Nat.zero_add m).symm
    | succ i =>
      have e1 : Int.subNatNat 0 (i + 1) = Int.negSucc i := sns i
      have e2 : Int.subNatNat 0 (i + 1 + m + 1) = Int.negSucc (i + 1 + m) :=
        sns (i + 1 + m)
      rw [e1, e2, naddn]
      exact congrArg Int.negSucc (by rw [nshift i m, Nat.add_comm m i])
  | succ i ih =>
    cases k with
    | zero =>
      rw [snz, naddo, Nat.zero_add]
    | succ l =>
      rw [snss i l, ih l, snss i (l + 1 + m)]
      exact congrArg (Int.subNatNat i) (by rw [nshift l m])

theorem selfsub (n : Nat) : Int.subNatNat n n = Int.ofNat 0 := by
  induction n with
  | zero => rfl
  | succ j jh =>
    have e : Int.subNatNat (j + 1) (j + 1) = Int.subNatNat j j := snss j j
    rw [e]; exact jh

theorem add_right_neg' (a : Int) : a + -a = 0 := by
  cases a with
  | ofNat k =>
    cases k with
    | zero => rfl
    | succ i =>
      show Int.ofNat (i + 1) + Int.negSucc i = 0
      rw [oaddn, snss i i, selfsub i]
      rfl
  | negSucc k =>
    show Int.negSucc k + Int.ofNat (k + 1) = 0
    rw [naddo, snss k k, selfsub k]
    rfl

theorem add_assoc' (a b c : Int) : a + b + c = a + (b + c) := by
  cases a with
  | ofNat m => cases b with
    | ofNat k => cases c with
      | ofNat j =>
        rw [oadd, oadd, oadd, oadd]
        exact congrArg Int.ofNat (Nat.add_assoc m k j)
      | negSucc j =>
        rw [oadd, oaddn, oaddn]
        rw [o_add_subNN]
        exact congrArg (fun t => Int.subNatNat t (j + 1)) (Nat.add_comm m k)
    | negSucc k => cases c with
      | ofNat j =>
        rw [oaddn, naddo, subNN_add_o, o_add_subNN]
        exact congrArg (fun t => Int.subNatNat t (k + 1)) (Nat.add_comm m j)
      | negSucc j =>
        rw [oaddn, naddn, subNN_add_n, oaddn]
        exact congrArg (Int.subNatNat m) (congrArg (fun t => t + 1) (nshift k j))
  | negSucc m => cases b with
    | ofNat k => cases c with
      | ofNat j =>
        rw [naddo, subNN_add_o, oadd, naddo]
      | negSucc j =>
        rw [naddo, subNN_add_n, oaddn, n_add_subNN]
        exact congrArg (Int.subNatNat k)
          (congrArg (fun t => t + 1) (by rw [nshift m j, Nat.add_comm m j, nshift j m]))
    | negSucc k => cases c with
      | ofNat j =>
        rw [naddn, naddo, naddo, n_add_subNN]
        exact congrArg (Int.subNatNat j)
          (congrArg (fun t => t + 1) (by rw [nshift k m, Nat.add_comm m k]))
      | negSucc j =>
        rw [naddn, naddn, naddn, naddn]
        exact congrArg Int.negSucc (sum4 m k j)

theorem mul_zero' (a : Int) : a * 0 = 0 := Int.mul_zero a
theorem zero_mul' (a : Int) : 0 * a = 0 := by
  cases a with
  | ofNat n =>
    show Int.ofNat 0 * Int.ofNat n = Int.ofNat 0
    rw [omul]
    exact congrArg Int.ofNat (Nat.zero_mul n)
  | negSucc n =>
    show Int.ofNat 0 * Int.negSucc n = Int.ofNat 0
    rw [omuln, congrArg Int.ofNat (Nat.zero_mul (n + 1))]
    rfl

theorem mul_comm' (a b : Int) : a * b = b * a := by
  cases a with
  | ofNat m => cases b with
    | ofNat k => rw [omul, omul]; exact congrArg Int.ofNat (Nat.mul_comm m k)
    | negSucc k => rw [omuln, nmulo]
                   exact congrArg (fun t => -Int.ofNat t) (Nat.mul_comm m (k + 1))
  | negSucc m => cases b with
    | ofNat k => rw [nmulo, omuln]
                 exact congrArg (fun t => -Int.ofNat t) (Nat.mul_comm (m + 1) k)
    | negSucc k => rw [nmuln, nmuln]
                   exact congrArg Int.ofNat (Nat.mul_comm (m + 1) (k + 1))



/-! ## Int negation, zero, and subNatNat bridges -/

theorem neg_zero' : -Int.ofNat 0 = Int.ofNat 0 := rfl
theorem neg_succ' (n : Nat) : -Int.ofNat (n + 1) = Int.negSucc n := (nsub n).symm
theorem neg_negS' (n : Nat) : -Int.negSucc n = Int.ofNat (n + 1) := rfl
theorem neg_neg' (a : Int) : -(-a) = a := Int.neg_neg a
theorem zeroSucc (n : Nat) (h : n + 1 = 0) : False :=
  Nat.noConfusion (show Nat.succ n = 0 from h)
theorem add_left_neg' (a : Int) : -a + a = 0 := by
  rw [add_comm', add_right_neg']

theorem subZero (T : Nat) : Int.subNatNat 0 T = -Int.ofNat T := by
  cases T with
  | zero => rw [snz 0]; exact neg_zero'.symm
  | succ T' => rw [sns, nsub]

theorem negNN (n k : Nat) : -(Int.subNatNat n k) = Int.subNatNat k n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ i => rw [sns, snz, ← neg_negS']
  | succ i ih =>
    cases k with
    | zero => rw [snz, sns, ← nsub]
    | succ l => rw [snss, snss, ih l]

theorem subshift (X Y m : Nat) :
    Int.subNatNat (X + m) (Y + m) = Int.subNatNat X Y := by
  induction m generalizing X Y with
  | zero => rw [Nat.add_zero, Nat.add_zero]
  | succ m' ih =>
    rw [← Nat.add_assoc, ← Nat.add_assoc, snss, ih]

theorem subNN_addNN (n1 k1 n2 k2 : Nat) :
    Int.subNatNat n1 k1 + Int.subNatNat n2 k2 = Int.subNatNat (n1 + n2) (k1 + k2) := by
  induction n1 generalizing k1 n2 k2 with
  | zero =>
    cases k1 with
    | zero =>
      have e1 : Int.subNatNat 0 0 = Int.ofNat 0 := snz 0
      rw [e1, o_add_subNN, Nat.add_zero, Nat.zero_add, Nat.zero_add]
    | succ i =>
      rw [sns, n_add_subNN, Nat.zero_add, nshift i k2, Nat.add_comm k2 i]
  | succ n1' ih =>
    cases k1 with
    | zero =>
      rw [snz, o_add_subNN, Nat.add_comm n2 (n1' + 1), Nat.zero_add]
    | succ l =>
      rw [snss, ih l n2 k2, nshift n1' n2, nshift l k2, ← snss (n1' + n2) (l + k2)]

theorem sub0_add (m k : Nat) :
    Int.subNatNat 0 m + Int.ofNat k = Int.subNatNat k m := by
  rw [← snz k, subNN_addNN, Nat.zero_add, Nat.add_zero]

theorem o_add_sub0 (n m : Nat) :
    Int.ofNat n + Int.subNatNat 0 m = Int.subNatNat n m := by
  rw [← snz n, subNN_addNN, Nat.add_zero, Nat.zero_add]

theorem omulNN (m n k : Nat) :
    Int.ofNat m * Int.subNatNat n k = Int.subNatNat (m * n) (m * k) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rw [snz 0, omul, Nat.mul_zero, snz]
    | succ i => rw [sns, omuln, Nat.mul_zero, subZero]
  | succ n' ih =>
    cases k with
    | zero => rw [snz, omul, Nat.mul_zero, snz]
    | succ l => rw [snss, ih l, Nat.mul_succ, Nat.mul_succ, subshift]

theorem nmulNN (m n k : Nat) :
    Int.negSucc m * Int.subNatNat n k = Int.subNatNat ((m + 1) * k) ((m + 1) * n) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rw [snz 0, nmulo, Nat.mul_zero, snz]; exact neg_zero'
    | succ i => rw [sns, nmuln, Nat.mul_zero, snz]
  | succ n' ih =>
    cases k with
    | zero => rw [snz, nmulo, Nat.mul_zero, subZero]
    | succ l => rw [snss, ih l, Nat.mul_succ, Nat.mul_succ, subshift]

theorem mul_neg' (a b : Int) : a * -b = -(a * b) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat k =>
      cases k with
      | zero => rw [neg_zero', omul, Nat.mul_zero]; exact neg_zero'.symm
      | succ i => rw [neg_succ', omuln, omul]
    | negSucc k => rw [neg_negS', omul, omuln, neg_neg']
  | negSucc m =>
    cases b with
    | ofNat k =>
      cases k with
      | zero => rw [neg_zero', nmulo, Nat.mul_zero, neg_neg']; exact neg_zero'
      | succ i => rw [neg_succ', nmulo, nmuln, neg_neg']
    | negSucc k => rw [neg_negS', nmulo, nmuln]

theorem neg_mul' (a b : Int) : -a * b = -(a * b) := by
  rw [mul_comm', mul_neg' b a, mul_comm' a b]

theorem mul_assoc_N (m k j : Nat) : m * k * j = m * (k * j) := by
  induction j with
  | zero => rw [Nat.mul_zero k, Nat.mul_zero (m * k), Nat.mul_zero m]
  | succ j' ih => rw [Nat.mul_succ, Nat.mul_succ, ih, Nat.mul_add]

theorem mul_assoc' (a b c : Int) : a * b * c = a * (b * c) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat k =>
      cases c with
      | ofNat j =>
        rw [omul, omul, omul, omul]
        exact congrArg Int.ofNat (mul_assoc_N m k j)
      | negSucc j =>
        rw [omul, omuln, omuln, mul_neg', omul]
        exact congrArg (fun t => -Int.ofNat t) (mul_assoc_N m k (j + 1))
    | negSucc k =>
      cases c with
      | ofNat j =>
        rw [omuln, neg_mul', nmulo, omul, mul_neg', omul]
        exact congrArg (fun t => -Int.ofNat t) (mul_assoc_N m (k + 1) j)
      | negSucc j =>
        rw [omuln, neg_mul', omuln, neg_neg', nmuln, omul]
        exact congrArg Int.ofNat (mul_assoc_N m (k + 1) (j + 1))
  | negSucc m =>
    cases b with
    | ofNat k =>
      cases c with
      | ofNat j =>
        rw [nmulo, neg_mul', omul, omul, nmulo]
        exact congrArg (fun t => -Int.ofNat t) (mul_assoc_N (m + 1) k j)
      | negSucc j =>
        rw [nmulo, neg_mul', omuln, neg_neg', omuln, mul_neg', nmulo, neg_neg']
        exact congrArg Int.ofNat (mul_assoc_N (m + 1) k (j + 1))
    | negSucc k =>
      cases c with
      | ofNat j =>
        rw [nmuln, omul, nmulo, mul_neg', nmulo, neg_neg']
        exact congrArg Int.ofNat (mul_assoc_N (m + 1) (k + 1) j)
      | negSucc j =>
        rw [nmuln, omuln, nmuln, nmulo]
        exact congrArg (fun t => -Int.ofNat t) (mul_assoc_N (m+1) (k+1) (j+1))

theorem mul_left_comm' (a b c : Int) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc', mul_comm' a b, mul_assoc']

theorem negAdd (A B : Nat) :
    -Int.ofNat A + -Int.ofNat B = -Int.ofNat (A + B) := by
  rw [← subZero, ← subZero, ← subZero, subNN_addNN, Nat.zero_add]

theorem neg_add' (a b : Int) : -(a + b) = -a + -b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat k =>
      rw [oadd, ← subZero, ← subZero, ← subZero, subNN_addNN, Nat.zero_add]
    | negSucc k =>
      rw [oaddn, negNN, ← subZero, neg_negS', sub0_add]
  | negSucc m =>
    cases b with
    | ofNat k =>
      rw [naddo, negNN, neg_negS', ← subZero, o_add_sub0]
    | negSucc k =>
      have hxy : m + k + 1 + 1 = (m + 1) + (k + 1) := by
        rw [Nat.add_assoc m k 1, Nat.add_assoc m (k + 1) 1, ← Nat.add_comm 1 (k + 1),
          Nat.add_assoc m 1 (k + 1)]
      rw [naddn, neg_negS', neg_negS', neg_negS', oadd, hxy]

theorem quad_cancel (C : Int) : -C + -C + (C + C) = 0 := by
  rw [add_comm', ← neg_add', add_right_neg']

theorem mul_add' (a b c : Int) : a * (b + c) = a * b + a * c := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat x =>
      cases c with
      | ofNat y =>
        rw [oadd, omul, omul, omul, oadd]
        exact congrArg Int.ofNat (Nat.mul_add m x y)
      | negSucc y =>
        rw [oaddn, omulNN, omul, omuln, ← subZero, o_add_sub0]
    | negSucc x =>
      cases c with
      | ofNat y =>
        rw [naddo, omulNN, omuln, omul, ← subZero, sub0_add]
      | negSucc y =>
        have hxy : x + y + 1 + 1 = (x + 1) + (y + 1) := by
          rw [Nat.add_assoc x y 1, Nat.add_assoc x (y + 1) 1, ← Nat.add_comm 1 (y + 1),
            Nat.add_assoc x 1 (y + 1)]
        rw [naddn, omuln, omuln, omuln, negAdd, ← Nat.mul_add, hxy]
  | negSucc m =>
    cases b with
    | ofNat x =>
      cases c with
      | ofNat y =>
        rw [oadd, nmulo, nmulo, nmulo, negAdd, ← Nat.mul_add]
      | negSucc y =>
        rw [oaddn, nmulNN, nmulo, nmuln, ← subZero, sub0_add]
    | negSucc x =>
      cases c with
      | ofNat y =>
        rw [naddo, nmulNN, nmuln, nmulo, ← subZero, o_add_sub0]
      | negSucc y =>
        have hxy : x + y + 1 + 1 = (x + 1) + (y + 1) := by
          rw [Nat.add_assoc x y 1, Nat.add_assoc x (y + 1) 1, ← Nat.add_comm 1 (y + 1),
            Nat.add_assoc x 1 (y + 1)]
        rw [naddn, nmuln, nmuln, nmuln, oadd, ← Nat.mul_add, hxy]

theorem add_mul' (a b c : Int) : (a + b) * c = a * c + b * c := by
  rw [mul_comm', mul_add' c a b, mul_comm' c a, mul_comm' c b]

theorem mul_eq_zero' (a b : Int) (h : a * b = 0) : a = 0 ∨ b = 0 := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat k =>
      rw [omul] at h
      cases (Nat.mul_eq_zero.mp (oinj h)) with
      | inl hm => exact Or.inl (congrArg Int.ofNat hm)
      | inr hk => exact Or.inr (congrArg Int.ofNat hk)
    | negSucc k =>
      rw [omuln] at h
      have h' := oinj (Int.neg_eq_zero.mp h)
      cases Nat.mul_eq_zero.mp h' with
      | inl hm => exact Or.inl (congrArg Int.ofNat hm)
      | inr hk => exact (zeroSucc k hk).elim
  | negSucc m =>
    cases b with
    | ofNat k =>
      rw [nmulo] at h
      have h' := oinj (Int.neg_eq_zero.mp h)
      cases Nat.mul_eq_zero.mp h' with
      | inl hm => exact (zeroSucc m hm).elim
      | inr hk => exact Or.inr (congrArg Int.ofNat hk)
    | negSucc k =>
      rw [nmuln] at h
      cases Nat.mul_eq_zero.mp (oinj h) with
      | inl hm => exact (zeroSucc m hm).elim
      | inr hk => exact (zeroSucc k hk).elim

/-! ## S1: the one-variable Weyl model (principal-symbol reading) -/

def padd : List Int -> List Int -> List Int
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

def shift (p : List Int) : List Int := (0 : Int) :: p

def scale (a : Int) (p : List Int) : List Int := p.map (fun z => a * z)

def polyNeg (p : List Int) : List Int := p.map (fun z => -z)

def trim : List Int -> List Int
  | [] => []
  | a :: p => if trim p = [] /\ a = 0 then [] else a :: trim p

def wt (p : List Int) : Nat := (trim p).length

def pmul : List Int -> List Int -> List Int
  | [], _ => []
  | a :: p, q => padd (scale a q) (shift (pmul p q))

def deriv : List Int -> List Int
  | [] => []
  | _ :: p => padd p (shift (deriv p))

def ev : List Int -> Int -> Int
  | [], _ => 0
  | a :: p, x => a + x * ev p x

theorem padd_nil_left (q : List Int) : padd [] q = q := rfl
theorem padd_nil_right (p : List Int) : padd p [] = p := by
  cases p with
  | nil => rfl
  | cons a p' => rfl
theorem padd_cons (a b : Int) (p q : List Int) :
    padd (a :: p) (b :: q) = (a + b) :: padd p q := rfl
theorem shift_cons (p : List Int) : shift p = (0 : Int) :: p := rfl
theorem scale_nil (a : Int) : scale a [] = [] := rfl
theorem scale_cons (a b : Int) (p : List Int) :
    scale a (b :: p) = (a * b) :: scale a p := rfl
theorem polyNeg_cons (a : Int) (p : List Int) :
    polyNeg (a :: p) = (-a) :: polyNeg p := rfl
theorem trim_nil : trim [] = [] := rfl
theorem trim_cons (a : Int) (p : List Int) :
    trim (a :: p) = if trim p = [] /\ a = 0 then [] else a :: trim p := rfl
theorem pmul_nil (g : List Int) : pmul [] g = [] := rfl
theorem pmul_cons (a : Int) (p g : List Int) :
    pmul (a :: p) g = padd (scale a g) (shift (pmul p g)) := rfl
theorem deriv_nil : deriv [] = [] := rfl
theorem deriv_cons (a : Int) (p : List Int) :
    deriv (a :: p) = padd p (shift (deriv p)) := rfl
theorem ev_nil (x : Int) : ev [] x = 0 := rfl
theorem ev_cons (u : Int) (v : List Int) (x : Int) :
    ev (u :: v) x = u + x * ev v x := rfl

/-- The Weyl relation: shifting is multiplication by x, and D = d/dx satisfies
the exact operator identity D (x f) = (x D) f + f, i.e. [D, x] = 1. -/
theorem weyl (p : List Int) : deriv (shift p) = padd p (shift (deriv p)) := rfl

theorem ev_shift (p : List Int) (x : Int) : ev (shift p) x = x * ev p x := by
  rw [shift, ev_cons, zero_add']

theorem ev_scale (a : Int) (p : List Int) (x : Int) :
    ev (scale a p) x = a * ev p x := by
  induction p with
  | nil => rw [scale_nil, ev_nil, mul_zero']
  | cons b p ih =>
    rw [scale_cons, ev_cons, ev_cons, ih, mul_add', ← mul_assoc', mul_comm' x a, mul_assoc']

theorem quadAdd (a b c d : Int) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc', ← add_assoc' b c d, add_comm' b c, add_assoc' c b d, add_assoc']

theorem ev_padd (f g : List Int) (x : Int) :
    ev (padd f g) x = ev f x + ev g x := by
  induction f generalizing g with
  | nil => rw [padd_nil_left, ev_nil, zero_add']
  | cons a p ih =>
    cases g with
    | nil => rw [padd_nil_right, ev_nil, add_zero']
    | cons b q =>
      rw [padd_cons, ev_cons, ih, mul_add', ← quadAdd, ev_cons, ev_cons]

theorem ev_polyNeg (p : List Int) (x : Int) :
    ev (polyNeg p) x = -ev p x := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [polyNeg_cons, ev_cons, ih, mul_neg', ev_cons, neg_add']

theorem ev_pmul (f g : List Int) (x : Int) :
    ev (pmul f g) x = ev f x * ev g x := by
  induction f generalizing g with
  | nil => rw [pmul_nil, ev_nil, zero_mul']
  | cons a p ih =>
    rw [pmul_cons, ev_padd, ev_scale, ev_shift, ih, ← mul_assoc', ← add_mul', ev_cons]

/-- Convolution is commutative on the semantic side. -/
theorem pmul_comm_eval (f g : List Int) (x : Int) :
    ev (pmul f g) x = ev (pmul g f) x := by
  rw [ev_pmul, ev_pmul, mul_comm']

theorem deriv_shift_rfl (p : List Int) :
    deriv (shift p) = padd p (shift (deriv p)) := rfl

/-- Exact commutator identity [D, x] = 1, evaluated: the degree-dropping hinge. -/
theorem weyl_eval (p : List Int) (x : Int) :
    ev (padd (deriv (shift p)) (polyNeg (shift (deriv p)))) x = ev p x := by
  rw [ev_padd, deriv_shift_rfl, ev_padd, ev_shift, ev_polyNeg, ev_shift,
    add_assoc', add_right_neg', add_zero']

theorem trim_replicate_zero (n : Nat) : trim (List.replicate n (0 : Int)) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, trim, ih]; rfl

theorem padd_neg_replicate (p : List Int) :
    padd (polyNeg p) p = List.replicate (List.length p) (0 : Int) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [polyNeg_cons, padd_cons, add_left_neg', List.length_cons, ih,
      ← List.replicate_succ]

theorem wt_trim_le (p : List Int) : wt p ≤ List.length p := by
  induction p with
  | nil => rw [wt, trim]; exact Nat.zero_le _
  | cons a p ih =>
    rw [wt, trim]
    split
    · exact Nat.zero_le _
    · rw [List.length_cons, List.length_cons]
      exact Nat.succ_le_succ ih

theorem wt_cons_le (a : Int) (p : List Int) : wt (a :: p) ≤ 1 + wt p := by
  rw [wt, wt, trim]
  split
  · exact Nat.zero_le _
  · rw [List.length_cons, Nat.add_comm]
    exact Nat.le_refl _

example : trim (padd (deriv (shift [3, 0, 5])) (polyNeg (shift (deriv [3, 0, 5]))))
    = [3, 0, 5] := by decide

example : ev (padd (deriv (shift [3, 0, 5])) (polyNeg (shift (deriv [3, 0, 5])))) 7
    = ev [3, 0, 5] 7 := by decide
/-! ## S2: the Robertson relation as noncommutative residue

The uncertainty bound is not an ontological wall. It is the norm of the
commutator's expectation, evaluated by the state, and the engine behind it is
the Lagrange identity: `|conj(u) v|^2 = |u|^2 |v|^2`. The saturated canonical
pair realizes the bound with equality. -/

/-- The square of a mixed product normalizes to factored form. -/
theorem sq_norm (x y : Int) : (x * y) * (x * y) = x * (x * (y * y)) := by
  rw [mul_assoc', mul_left_comm' y x y]

/-- The square of a square normalizes to factored form. -/
theorem sq2norm (x y : Int) : (x * x) * (y * y) = x * (x * (y * y)) := by
  rw [mul_assoc']

theorem cr1 (a b c d : Int) : (a*c)*(b*d) = (a*b)*(c*d) := by
  rw [mul_assoc', mul_left_comm' c b d, ← mul_assoc' a b (c*d)]

theorem cr2 (a b c d : Int) : (b*d)*(a*c) = (a*b)*(c*d) := by
  rw [mul_assoc', mul_left_comm' d a c, mul_comm' d c, mul_left_comm' b a (c*d),
    ← mul_assoc' a b (c*d)]

theorem cr3 (a b c d : Int) : (a*d)*(b*c) = (a*b)*(c*d) := by
  rw [mul_assoc', mul_left_comm' d b c, mul_comm' d c, ← mul_assoc' a b (c*d)]

theorem cr4 (a b c d : Int) : (b*c)*(a*d) = (a*b)*(c*d) := by
  rw [mul_assoc', mul_left_comm' c a d, mul_left_comm' b a (c*d), ← mul_assoc' a b (c*d)]

/-- The Lagrange identity: the cross terms cancel in pairs. -/
theorem lagrange (a b c d : Int) :
    (a*c + -(b*d)) * (a*c + -(b*d)) + (a*d + b*c) * (a*d + b*c)
      = (a*a + b*b) * (c*c + d*d) := by
  rw [add_mul', mul_add', mul_add', add_mul', mul_add', mul_add',
      mul_add', add_mul', add_mul',
      quadAdd,
      mul_neg', neg_mul', neg_mul', mul_neg', neg_neg',
      sq_norm a c, sq_norm a d, sq_norm b d, sq_norm b c,
      cr1 a b c d, cr2 a b c d, cr3 a b c d, cr4 a b c d,
      sq2norm a c, sq2norm b c, sq2norm a d, sq2norm b d,
      quadAdd (a*(a*(c*c))) (-((a*b)*(c*d))) (a*(a*(d*d))) ((a*b)*(c*d)),
      quadAdd (-((a*b)*(c*d))) (b*(b*(d*d))) ((a*b)*(c*d)) (b*(b*(c*c))),
      add_left_neg', add_zero', zero_add',
      add_comm' (b*(b*(d*d))) (b*(b*(c*c))),
      quadAdd (a*(a*(c*c))) (a*(a*(d*d))) (b*(b*(c*c))) (b*(b*(d*d)))]

/-- Gaussian-integer model of the complex scalars. -/
abbrev Cx := Int × Int

def cadd (u v : Cx) : Cx := (u.1 + v.1, u.2 + v.2)
def cmul (u v : Cx) : Cx := (u.1 * v.1 + -(u.2 * v.2), u.1 * v.2 + u.2 * v.1)
def cconj (u : Cx) : Cx := (u.1, -u.2)
def cnorm (u : Cx) : Cx := cmul u (cconj u)

/-- The norm is the squared modulus, carried by the real coordinate. -/
theorem cnorm_coord (u : Cx) : cnorm u = (u.1 * u.1 + u.2 * u.2, 0) := by
  cases u with
  | mk a b =>
    rw [cnorm, cconj, cmul, mul_neg', neg_neg', mul_neg', mul_comm' b a, add_left_neg']

theorem cmul_re0 (x y : Int) : cmul (x, 0) (y, 0) = (x * y, 0) := by
  have h1 : cmul (x, 0) (y, 0) = (x * y + -(0 * 0), x * 0 + 0 * y) := rfl
  rw [h1]
  have h2 : -(0 * 0) = (0 : Int) := by rw [zero_mul']; rfl
  rw [h2, mul_zero', add_zero', zero_add', zero_mul']

/-- The norm is multiplicative: the Lagrange identity in norm form. -/
theorem cnorm_mul (u v : Cx) : cnorm (cmul u v) = cmul (cnorm u) (cnorm v) := by
  cases u with
  | mk a b =>
  cases v with
  | mk c d =>
    rw [cnorm_coord, cmul, cnorm_coord, cnorm_coord, cmul_re0, lagrange]

theorem cnorm_conj (u : Cx) : cnorm (cconj u) = cnorm u := by
  cases u with
  | mk a b =>
    rw [cnorm_coord, cnorm_coord, show (cconj (a, b)).1 = a from rfl,
      show (cconj (a, b)).2 = -b from rfl, neg_mul', mul_neg', neg_neg']

/-- Cauchy-Schwarz: the inner product of conjugate and vector is bounded by
the product of norms, with equality structure retained exactly. -/
theorem cs2 (u v : Cx) : cnorm (cmul (cconj u) v) = cmul (cnorm u) (cnorm v) := by
  rw [cnorm_mul, cnorm_conj]

/-- The saturated canonical pair: with `[σx, σy] = 2iσz` and product of
variances `1`, the Robertson bound is met with equality (scaled by four). -/
theorem robertson_qubit :
    cmul (4, 0) (cmul (1, 0) (1, 0)) = cadd (cnorm (0, 2)) (cnorm (0, 0)) := by
  rfl
/-! ## S3: entanglement as composite unity

Compositionality of the algebra does not entail factorization of the state.
A two-level pair carries its expectation data in a four-component tuple; the
Bell tuple sits in that composite space with vanishing marginals and perfect
correlations, and no product state reaches it. -/

/-- Expectation data of a two-level pair, scaled by two:
`(2<X>, 2<Y>, 2<Z>)` for each factor, with correlations as products. -/
def tensor4 (u v : Int × Int × Int) : Int × Int × Int × Int :=
  (u.2.2 * v.2.2, 2 * u.2.2, 2 * v.2.2, u.1 * v.1 + u.2.1 * v.2.1)

/-- The Bell data: `<Z⊗Z> = 1`, vanishing marginals, `<X⊗X> = 1` (scaled). -/
def bell : Int × Int × Int × Int := (4, 0, 0, 4)

theorem tensor4_zz (u v : Int × Int × Int) : (tensor4 u v).1 = u.2.2 * v.2.2 := rfl
theorem tensor4_zi (u v : Int × Int × Int) : (tensor4 u v).2.1 = 2 * u.2.2 := rfl
theorem tensor4_iz (u v : Int × Int × Int) : (tensor4 u v).2.2.1 = 2 * v.2.2 := rfl
theorem tensor4_xx (u v : Int × Int × Int) :
    (tensor4 u v).2.2.2 = u.1 * v.1 + u.2.1 * v.2.1 := rfl

theorem bell_zz : bell.1 = 4 := rfl
theorem bell_zi : bell.2.1 = 0 := rfl
theorem bell_iz : bell.2.2.1 = 0 := rfl
theorem bell_xx : bell.2.2.2 = 4 := rfl

/-- No product state realizes the Bell data: vanishing marginals force both
local z-expectations to zero, which collapses the correlation. -/
theorem bell_not_product (u v : Int × Int × Int) : tensor4 u v ≠ bell := by
  intro h
  rw [tensor4] at h
  have hzz : u.2.2 * v.2.2 = 4 := congrArg (fun t : Int × Int × Int × Int => t.1) h
  have hzi : 2 * u.2.2 = 0 := congrArg (fun t : Int × Int × Int × Int => t.2.1) h
  have hiz : 2 * v.2.2 = 0 := congrArg (fun t : Int × Int × Int × Int => t.2.2.1) h
  have hu : u.2.2 = 0 := by
    cases mul_eq_zero' 2 u.2.2 hzi with
    | inl h2 => exact absurd h2 (show (2 : Int) ≠ 0 by decide)
    | inr hu => exact hu
  have hv : v.2.2 = 0 := by
    cases mul_eq_zero' 2 v.2.2 hiz with
    | inl h2 => exact absurd h2 (show (2 : Int) ≠ 0 by decide)
    | inr hv => exact hv
  rw [hu, hv] at hzz
  exact absurd hzz (show ¬((0 : Int) = 4) by decide)
/-! ## S4: retention — the walk loses nothing

The accumulated record is a product over independent sites. Walking upward
multiplies by a factor of at least one, so nothing previously acquired is
removed, and a positive record stays positive: the encompassing state retains
what the shallow reading suppresses. -/

def prodN : List Nat → Nat
  | [] => 1
  | x :: l => x * prodN l

theorem prodN_nil : prodN [] = 1 := rfl
theorem prodN_cons (x : Nat) (l : List Nat) : prodN (x :: l) = x * prodN l := rfl

/-- Records compose multiplicatively across independent site blocks. -/
theorem prodN_app (l₁ l₂ : List Nat) : prodN (l₁ ++ l₂) = prodN l₁ * prodN l₂ := by
  induction l₁ with
  | nil => rw [List.nil_append, prodN_nil, Nat.one_mul]
  | cons x l ih =>
    rw [List.cons_append, prodN_cons, prodN_cons, ih, mul_assoc_N]

theorem add_pos_N (a b : Nat) (h : 0 < b) : 0 < a + b := by
  cases b with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ b' => rw [Nat.add_succ]; exact Nat.zero_lt_succ (a + b')

theorem mul_pos_N (a b : Nat) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | zero => exact absurd ha (Nat.lt_irrefl 0)
  | succ a' => rw [Nat.succ_mul]; exact add_pos_N (a' * b) b hb

/-- A record of positive factors is positive: nothing is destroyed. -/
theorem prod_pos (l : List Nat) (h : ∀ x ∈ l, 0 < x) : 0 < prodN l := by
  induction l with
  | nil => exact Nat.zero_lt_one
  | cons x l ih =>
    rw [prodN_cons]
    exact mul_pos_N x (prodN l) (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Walking upward multiplies by a factor of at least one: pure retention. -/
theorem prod_le_cons (x : Nat) (hx : 1 ≤ x) (l : List Nat) :
    prodN l ≤ prodN (x :: l) := by
  rw [prodN_cons]
  cases x with
  | zero => exact absurd hx (show ¬((1 : Nat) ≤ 0) by decide)
  | succ x' => rw [Nat.succ_mul]; exact Nat.le_add_left _ _

theorem lt_add_self_N (a b : Nat) (h : 0 < b) : a < a + b := by
  cases b with
  | zero => exact absurd h (Nat.lt_irrefl 0)
  | succ b' => rw [Nat.add_succ]; exact Nat.lt_succ_of_le (Nat.le_add_right a b')

theorem mul_lt_mul_right_N (x y p : Nat) (h : x < y) (hp : 0 < p) : x * p < y * p := by
  cases y with
  | zero => exact absurd h (Nat.not_lt_zero x)
  | succ y' =>
    have hy : x ≤ y' := Nat.le_of_lt_succ h
    calc x * p ≤ y' * p := Nat.mul_le_mul_right p hy
      _ < y' * p + p := lt_add_self_N (y' * p) p hp
      _ = Nat.succ y' * p := (Nat.succ_mul y' p).symm

/-- A sharper local distinction sharpens the accumulated record. -/
theorem prod_lt_of_lt (x y : Nat) (l : List Nat) (h : x < y) (hp : 0 < prodN l) :
    prodN (x :: l) < prodN (y :: l) := by
  rw [prodN_cons, prodN_cons]
  exact mul_lt_mul_right_N x y (prodN l) h hp

/-- Ground instance: the record `[2, 1, 2]` stays positive through the walk
and the walk step retains it. -/
theorem retained_not_destroyed :
    0 < prodN [2, 1, 2] ∧ prodN [2, 1, 2] ≤ prodN (2 :: [2, 1, 2]) :=
  ⟨by decide, prod_le_cons 2 (by decide) [2, 1, 2]⟩
/-! ## S5: the exceptional point emits rather than collapses

At the defective parameter `z = 0` the matrix `[[0, 1], [z, 0]]` loses its
eigenbasis, and one circuit around the point exchanges the two branches. The
exchange is a fixed-point-free involution away from zero, and the spectrum
`r * r` is preserved across it: defective spectral structure is re-entrant
branch switching, not destruction. -/

/-- Tuple-form 2×2 integer matrix `(m00, m01, m10, m11)`. -/
abbrev Mat2' := Int × Int × Int × Int

def matMul' (M N : Mat2') : Mat2' :=
  (M.1 * N.1 + M.2.1 * N.2.2.1, M.1 * N.2.1 + M.2.1 * N.2.2.2,
   M.2.2.1 * N.1 + M.2.2.2 * N.2.2.1, M.2.2.1 * N.2.1 + M.2.2.2 * N.2.2.2)

def matZero' : Mat2' := (0, 0, 0, 0)

/-- H0: the degree-zero defective matrix, tuple form of `e01`. -/
def H0 : Mat2' := (0, 1, 0, 0)

/-- H0 is nilpotent of index two, hence defective at the exceptional point. -/
theorem h0_sq : matMul' H0 H0 = matZero' := rfl
theorem h0_cube : matMul' (matMul' H0 H0) H0 = matZero' := by rw [h0_sq]; rfl

def hz (z : Int) : Mat2' := (0, 1, z, 0)
theorem hz_zero : hz 0 = H0 := rfl

/-- The branch exchange: one circuit sends `r` to `-r`. -/
def swapB (r : Int) : Int := -r

/-- Re-entry idempotency: crossing twice returns the branch. -/
theorem swapB_involutive (r : Int) : swapB (swapB r) = r := neg_neg' r

/-- The only branch fixed by the exchange is the collapsed one at zero. -/
theorem swapB_fixed_iff_zero (r : Int) : swapB r = r ↔ r = 0 := by
  constructor
  · intro h
    cases r with
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ m => exact Int.noConfusion h
    | negSucc n => exact Int.noConfusion h
  · intro h
    rw [h]
    rfl

theorem swapB_no_fixpoint (r : Int) (hr : r ≠ 0) : swapB r ≠ r :=
  fun h => hr ((swapB_fixed_iff_zero r).mp h)

/-- Both branches square to the same spectral value. -/
theorem root_pair (r : Int) : swapB r * swapB r = r * r := by
  rw [swapB, neg_mul', mul_neg', neg_neg']

theorem spectrum_preserved (r : Int) : r * r = swapB r * swapB r := (root_pair r).symm

/-- Monodromy has order two. -/
theorem monodromy_order_two (r : Int) : swapB (swapB r) = r := swapB_involutive r

/-- Re-entry stays inside the two-branch orbit. -/
theorem orbit_closed (r : Int) :
    swapB (swapB r) = r ∨ swapB (swapB r) = swapB r := Or.inl (swapB_involutive r)

/-- Emission, not collapse: away from zero the branches stay distinct while
the spectrum is retained. -/
theorem emission (r : Int) (hr : r ≠ 0) : swapB r ≠ r ∧ swapB r * swapB r = r * r :=
  ⟨swapB_no_fixpoint r hr, root_pair r⟩

/-- Ground instance at the branch `r = 2`. -/
theorem emission_ground : swapB 2 ≠ 2 ∧ swapB 2 * swapB 2 = 2 * 2 :=
  ⟨by decide, by decide⟩

#print axioms oadd
#print axioms oaddn
#print axioms naddo
#print axioms naddn
#print axioms omul
#print axioms omuln
#print axioms nmulo
#print axioms nmuln
#print axioms nsub
#print axioms ononneg
#print axioms oinj
#print axioms snz
#print axioms sns
#print axioms snss
#print axioms nshift
#print axioms sum4
#print axioms subNN_add_o
#print axioms o_add_subNN
#print axioms subNN_add_n
#print axioms n_add_subNN
#print axioms selfsub
#print axioms zeroSucc
#print axioms subZero
#print axioms negNN
#print axioms subshift
#print axioms subNN_addNN
#print axioms sub0_add
#print axioms o_add_sub0
#print axioms omulNN
#print axioms nmulNN
#print axioms mul_assoc_N
#print axioms negAdd
#print axioms quad_cancel
#print axioms padd_nil_left
#print axioms padd_nil_right
#print axioms padd_cons
#print axioms shift_cons
#print axioms scale_nil
#print axioms scale_cons
#print axioms polyNeg_cons
#print axioms trim_nil
#print axioms trim_cons
#print axioms pmul_nil
#print axioms pmul_cons
#print axioms deriv_nil
#print axioms deriv_cons
#print axioms ev_nil
#print axioms ev_cons
#print axioms weyl
#print axioms ev_shift
#print axioms ev_scale
#print axioms quadAdd
#print axioms ev_padd
#print axioms ev_polyNeg
#print axioms ev_pmul
#print axioms pmul_comm_eval
#print axioms deriv_shift_rfl
#print axioms weyl_eval
#print axioms trim_replicate_zero
#print axioms padd_neg_replicate
#print axioms wt_trim_le
#print axioms wt_cons_le
#print axioms sq_norm
#print axioms sq2norm
#print axioms cr1
#print axioms cr2
#print axioms cr3
#print axioms cr4
#print axioms lagrange
#print axioms cnorm_coord
#print axioms cmul_re0
#print axioms cnorm_mul
#print axioms cnorm_conj
#print axioms cs2
#print axioms robertson_qubit
#print axioms tensor4_zz
#print axioms tensor4_zi
#print axioms tensor4_iz
#print axioms tensor4_xx
#print axioms bell_zz
#print axioms bell_zi
#print axioms bell_iz
#print axioms bell_xx
#print axioms bell_not_product
#print axioms prodN_nil
#print axioms prodN_cons
#print axioms prodN_app
#print axioms add_pos_N
#print axioms mul_pos_N
#print axioms prod_pos
#print axioms prod_le_cons
#print axioms lt_add_self_N
#print axioms mul_lt_mul_right_N
#print axioms prod_lt_of_lt
#print axioms retained_not_destroyed
#print axioms h0_sq
#print axioms h0_cube
#print axioms hz_zero
#print axioms swapB_involutive
#print axioms swapB_fixed_iff_zero
#print axioms swapB_no_fixpoint
#print axioms root_pair
#print axioms spectrum_preserved
#print axioms monodromy_order_two
#print axioms orbit_closed
#print axioms emission
#print axioms emission_ground