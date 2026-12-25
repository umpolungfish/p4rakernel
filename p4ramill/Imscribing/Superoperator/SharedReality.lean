/-
  Imscribing/Superoperator/SharedReality.lean
  100% Constructive, Init-Only, Axiom-Free Formalization of Algebraic Superoperator
  Shared Reality:
    Part 0 : HalfStarRing + Inductive Vec / Mat Linear Algebra (no funext, no Quot)
    Part 1 : Linear Superoperators & Constructive Shared Reality Submodules
    Part 2 : Krein Spectral Weld η(A) = J A J, FP/EP Split & Commutant Theorems
    Part 3 : Universal Dual-Frame Reconstruction (Machian Holonomy) & Unit Frame
    Part 4 : Intersubjective Observer Transition Groupoid
    Part 5 : Bell Tensor Wire Theorem (Entanglement Without Collapse)
    Part 6 : Constructive F9 = 𝔽₃[i] Instance & Concrete Witnesses
-/

namespace AlgebraicSuperoperatorSharedReality

/-! =========================================================================
    PART 0A: CONSTRUCTIVE INVOLUTIVE RING WITH 1/2
    ========================================================================= -/

class HalfStarRing (R : Type) where
  zero           : R
  one            : R
  half           : R
  add            : R → R → R
  neg            : R → R
  mul            : R → R → R
  star           : R → R
  add_assoc      : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm       : ∀ a b : R, add a b = add b a
  zero_add       : ∀ a : R, add zero a = a
  neg_add_cancel : ∀ a : R, add (neg a) a = zero
  mul_assoc      : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm       : ∀ a b : R, mul a b = mul b a
  one_mul        : ∀ a : R, mul one a = a
  left_distrib   : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  two_mul_half   : add half half = one
  star_add       : ∀ a b : R, star (add a b) = add (star a) (star b)
  star_mul       : ∀ a b : R, star (mul a b) = mul (star b) (star a)
  star_star      : ∀ a : R, star (star a) = a

namespace HalfStarRing
section ScalarLaws
variable {R : Type} [HalfStarRing R]

def sub (a b : R) : R := add a (neg b)

theorem add_zero (a : R) : add a zero = a := by
  rw [add_comm, zero_add]

theorem mul_one (a : R) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : R) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem zero_mul (a : R) : mul zero a = zero := by
  have h : add (mul zero a) (mul zero a) = mul zero a := by
    calc add (mul zero a) (mul zero a)
        = mul (add zero zero) a := (right_distrib zero zero a).symm
      _ = mul zero a := by rw [zero_add]
  calc mul zero a
      = add (neg (mul zero a)) (add (mul zero a) (mul zero a)) := by
          rw [← add_assoc, neg_add_cancel, zero_add]
    _ = add (neg (mul zero a)) (mul zero a) := by rw [h]
    _ = zero := neg_add_cancel _

theorem mul_zero (a : R) : mul a zero = zero := by
  rw [mul_comm, zero_mul]

theorem add_neg_cancel (a : R) : add a (neg a) = zero := by
  rw [add_comm, neg_add_cancel]

theorem star_zero : star (zero : R) = zero := by
  have h : add (star (zero : R)) (star (zero : R)) = star (zero : R) := by
    calc add (star (zero : R)) (star (zero : R))
        = star (add (zero : R) zero) := (star_add zero zero).symm
      _ = star (zero : R) := by rw [zero_add]
  calc star (zero : R)
      = add (neg (star (zero : R))) (add (star (zero : R)) (star (zero : R))) := by
          rw [← add_assoc, neg_add_cancel, zero_add]
    _ = add (neg (star (zero : R))) (star (zero : R)) := by rw [h]
    _ = zero := neg_add_cancel _

theorem star_one : star (one : R) = one := by
  calc star (one : R)
      = mul (star (one : R)) one := (mul_one _).symm
    _ = mul (star (one : R)) (star (star (one : R))) := by rw [star_star]
    _ = mul (star (star (one : R))) (star (one : R)) := mul_comm _ _
    _ = star (mul (one : R) (star (one : R))) := (star_mul one (star one)).symm
    _ = star (star (one : R)) := by rw [one_mul]
    _ = one := star_star one

theorem neg_neg (a : R) : neg (neg a) = a := by
  calc neg (neg a)
      = add (neg (neg a)) zero := (add_zero _).symm
    _ = add (neg (neg a)) (add (neg a) a) := by rw [neg_add_cancel]
    _ = add (add (neg (neg a)) (neg a)) a := (add_assoc _ _ _).symm
    _ = add zero a := by rw [neg_add_cancel]
    _ = a := zero_add a

theorem neg_add (a b : R) : neg (add a b) = add (neg a) (neg b) := by
  have h : add (add a b) (add (neg a) (neg b)) = zero := by
    calc add (add a b) (add (neg a) (neg b))
        = add a (add b (add (neg a) (neg b))) := add_assoc _ _ _
      _ = add a (add (add (neg a) (neg b)) b) := by rw [add_comm b _]
      _ = add a (add (neg a) (add (neg b) b)) := by rw [add_assoc (neg a) _ b]
      _ = add a (add (neg a) zero) := by rw [neg_add_cancel]
      _ = add a (neg a) := by rw [add_zero]
      _ = zero := add_neg_cancel a
  calc neg (add a b)
      = add (neg (add a b)) zero := (add_zero _).symm
    _ = add (neg (add a b)) (add (add a b) (add (neg a) (neg b))) := by rw [h]
    _ = add (add (neg (add a b)) (add a b)) (add (neg a) (neg b)) := (add_assoc _ _ _).symm
    _ = add zero (add (neg a) (neg b)) := by rw [neg_add_cancel]
    _ = add (neg a) (neg b) := zero_add _

theorem neg_sub (a b : R) : neg (sub a b) = sub b a := by
  dsimp only [sub]
  rw [neg_add, neg_neg, add_comm]

theorem half_mul_add_half_mul (a : R) : add (mul half a) (mul half a) = a := by
  calc add (mul half a) (mul half a)
      = mul (add half half) a := (right_distrib half half a).symm
    _ = mul one a := by rw [two_mul_half]
    _ = a := one_mul a

end ScalarLaws
end HalfStarRing

/-! =========================================================================
    PART 0B: CONSTRUCTIVE INDUCTIVE VECTORS & MATRICES (NO funext / Quot)
    ========================================================================= -/

inductive Vec (α : Type) : Nat → Type where
  | nil  : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)

abbrev Mat (α : Type) (m n : Nat) : Type := Vec (Vec α n) m

private theorem vecConsCongr {α : Type} {n : Nat} {x y : α} {xs ys : Vec α n}
    (hx : x = y) (hxs : xs = ys) : Vec.cons x xs = Vec.cons y ys := by
  cases hx
  cases hxs
  rfl

def Vec.map {α β : Type} (f : α → β) : {n : Nat} → Vec α n → Vec β n
  | 0, .nil => .nil
  | _ + 1, .cons x xs => .cons (f x) (Vec.map f xs)

def Vec.zipWith {α β γ : Type} (f : α → β → γ) : {n : Nat} → Vec α n → Vec β n → Vec γ n
  | 0, .nil, .nil => .nil
  | _ + 1, .cons x xs, .cons y ys => .cons (f x y) (Vec.zipWith f xs ys)

def Vec.replicate {α : Type} (a : α) : (n : Nat) → Vec α n
  | 0 => .nil
  | n + 1 => .cons a (Vec.replicate a n)

def vecConcat {α : Type} : {a b : Nat} → Vec α a → Vec α b → Vec α (a + b)
  | _, 0, xs, .nil => xs
  | _, _ + 1, xs, .cons y ys => .cons y (vecConcat xs ys)

def flattenMat {α : Type} : {m n : Nat} → Vec (Vec α m) n → Vec α (m * n)
  | _, 0, .nil => .nil
  | _, _ + 1, .cons col rest => vecConcat (flattenMat rest) col

def vecHead {α : Type} {n : Nat} : Vec α (n + 1) → α
  | .cons x _ => x

def vecTail {α : Type} {n : Nat} : Vec α (n + 1) → Vec α n
  | .cons _ xs => xs

theorem Vec.map_id {α : Type} : ∀ {n : Nat} (v : Vec α n), Vec.map (fun x => x) v = v
  | 0, .nil => rfl
  | _ + 1, .cons _ xs => vecConsCongr rfl (Vec.map_id xs)

theorem Vec.map_map {α β γ : Type} (g : β → γ) (f : α → β) :
    ∀ {n : Nat} (v : Vec α n), Vec.map g (Vec.map f v) = Vec.map (fun x => g (f x)) v
  | 0, .nil => rfl
  | _ + 1, .cons _ xs => vecConsCongr rfl (Vec.map_map g f xs)

theorem Vec.map_ext {α β : Type} {f g : α → β} (h : ∀ x, f x = g x) :
    ∀ {n : Nat} (v : Vec α n), Vec.map f v = Vec.map g v
  | 0, .nil => rfl
  | _ + 1, .cons x xs => vecConsCongr (h x) (Vec.map_ext h xs)

theorem Vec.map_replicate {α β : Type} (f : α → β) (a : α) :
    ∀ n : Nat, Vec.map f (Vec.replicate a n) = Vec.replicate (f a) n
  | 0 => rfl
  | n + 1 => vecConsCongr rfl (Vec.map_replicate f a n)

theorem Vec.map_const_replicate {α β : Type} (c : β) :
    ∀ {n : Nat} (v : Vec α n), Vec.map (fun _ => c) v = Vec.replicate c n
  | 0, .nil => rfl
  | _ + 1, .cons _ xs => vecConsCongr rfl (Vec.map_const_replicate c xs)

theorem Vec.zipWith_replicate_replicate {α β γ : Type} (f : α → β → γ) (a : α) (b : β) :
    ∀ n : Nat, Vec.zipWith f (Vec.replicate a n) (Vec.replicate b n) = Vec.replicate (f a b) n
  | 0 => rfl
  | n + 1 => vecConsCongr rfl (Vec.zipWith_replicate_replicate f a b n)

theorem Vec.zipWith_replicate_left {α β γ : Type} (f : α → β → γ) (a : α) :
    ∀ {n : Nat} (v : Vec β n), Vec.zipWith f (Vec.replicate a n) v = Vec.map (f a) v
  | 0, .nil => rfl
  | _ + 1, .cons _ xs => vecConsCongr rfl (Vec.zipWith_replicate_left f a xs)

theorem Vec.zipWith_map_left {α α' β γ : Type} (f : α' → β → γ) (g : α → α') :
    ∀ {n : Nat} (u : Vec α n) (v : Vec β n),
      Vec.zipWith f (Vec.map g u) v = Vec.zipWith (fun a b => f (g a) b) u v
  | 0, .nil, .nil => rfl
  | _ + 1, .cons _ xs, .cons _ ys => vecConsCongr rfl (Vec.zipWith_map_left f g xs ys)

theorem Vec.map_zipWith {α β γ δ : Type} (h : γ → δ) (f : α → β → γ) :
    ∀ {n : Nat} (u : Vec α n) (v : Vec β n),
      Vec.map h (Vec.zipWith f u v) = Vec.zipWith (fun a b => h (f a b)) u v
  | 0, .nil, .nil => rfl
  | _ + 1, .cons _ xs, .cons _ ys => vecConsCongr rfl (Vec.map_zipWith h f xs ys)

theorem Vec.zipWith_self {α β : Type} (f : α → α → β) :
    ∀ {n : Nat} (v : Vec α n), Vec.zipWith f v v = Vec.map (fun a => f a a) v
  | 0, .nil => rfl
  | _ + 1, .cons _ xs => vecConsCongr rfl (Vec.zipWith_self f xs)

theorem Vec.map_vecConcat {α β : Type} (f : α → β) :
    ∀ {a b : Nat} (xs : Vec α a) (ys : Vec α b),
      Vec.map f (vecConcat xs ys) = vecConcat (Vec.map f xs) (Vec.map f ys)
  | _, 0, _, .nil => rfl
  | _, _ + 1, xs, .cons _ ys => vecConsCongr rfl (Vec.map_vecConcat f xs ys)

theorem Vec.map_flattenMat {α β : Type} (f : α → β) :
    ∀ {m n : Nat} (M : Vec (Vec α m) n),
      Vec.map f (flattenMat M) = flattenMat (Vec.map (Vec.map f) M)
  | _, 0, .nil => rfl
  | _, _ + 1, .cons col rest => by
      change Vec.map f (vecConcat (flattenMat rest) col) =
             vecConcat (flattenMat (Vec.map (Vec.map f) rest)) (Vec.map f col)
      rw [Vec.map_vecConcat, Vec.map_flattenMat f rest]

/-! ### Vector and Matrix Algebraic Operations -/

section LinearAlgebra
variable {R : Type} [HalfStarRing R]

open HalfStarRing

def vecZero (n : Nat) : Vec R n := Vec.replicate zero n
def vecAdd {n : Nat} (u v : Vec R n) : Vec R n := Vec.zipWith add u v
def vecNeg {n : Nat} (u : Vec R n) : Vec R n := Vec.map neg u
def vecSub {n : Nat} (u v : Vec R n) : Vec R n := Vec.zipWith sub u v
def vecSmul {n : Nat} (c : R) (u : Vec R n) : Vec R n := Vec.map (mul c) u
def vecStar {n : Nat} (u : Vec R n) : Vec R n := Vec.map star u

def vecSum : {n : Nat} → Vec R n → R
  | 0, .nil => zero
  | _ + 1, .cons x xs => add x (vecSum xs)

def vecDot {n : Nat} (u v : Vec R n) : R :=
  vecSum (Vec.zipWith mul u v)

def vecSumVec (n : Nat) : {k : Nat} → Vec (Vec R n) k → Vec R n
  | 0, .nil => vecZero n
  | _ + 1, .cons v vs => vecAdd v (vecSumVec n vs)

def matZero (m n : Nat) : Mat R m n := Vec.replicate (vecZero n) m
def matAdd {m n : Nat} (A B : Mat R m n) : Mat R m n := Vec.zipWith vecAdd A B
def matNeg {m n : Nat} (A : Mat R m n) : Mat R m n := Vec.map vecNeg A
def matSub {m n : Nat} (A B : Mat R m n) : Mat R m n := Vec.zipWith vecSub A B
def matSmul {m n : Nat} (c : R) (A : Mat R m n) : Mat R m n := Vec.map (vecSmul c) A

def matTranspose {α : Type} : {m n : Nat} → Mat α m n → Mat α n m
  | 0, n, .nil => Vec.replicate .nil n
  | _ + 1, _, .cons row rows => Vec.zipWith Vec.cons row (matTranspose rows)

def matConjTranspose {m n : Nat} (A : Mat R m n) : Mat R n m :=
  Vec.map vecStar (matTranspose A)

def matVecMul {m n : Nat} (M : Mat R m n) (v : Vec R n) : Vec R m :=
  Vec.map (fun row => vecDot row v) M

def linComb : {m n : Nat} → Vec R m → Mat R m n → Vec R n
  | 0, n, .nil, .nil => vecZero n
  | _ + 1, _, .cons w ws, .cons row rows => vecAdd (vecSmul w row) (linComb ws rows)

def matMul {m k n : Nat} (A : Mat R m k) (B : Mat R k n) : Mat R m n :=
  let Bt := matTranspose B
  Vec.map (fun rowA => Vec.map (fun colB => vecDot rowA colB) Bt) A

def unitVecs : (n : Nat) → Vec (Vec R n) n
  | 0 => .nil
  | n + 1 => Vec.cons (Vec.cons one (vecZero n)) (Vec.map (Vec.cons zero) (unitVecs n))

def matOne (d : Nat) : Mat R d d := unitVecs d

def matDiag {α : Type} : {d : Nat} → Mat α d d → Vec α d
  | 0, .nil => .nil
  | _ + 1, .cons (.cons x _) rows => .cons x (matDiag (Vec.map vecTail rows))

def matTrace {d : Nat} (M : Mat R d d) : R :=
  vecSum (matDiag M)

def matSum (m n : Nat) : {k : Nat} → Vec (Mat R m n) k → Mat R m n
  | 0, .nil => matZero m n
  | _ + 1, .cons M Ms => matAdd M (matSum m n Ms)

def outerProd {m n : Nat} (u : Vec R m) (v : Vec R n) : Mat R m n :=
  Vec.map (fun a => vecSmul a v) u

/-! ### Vector Identities -/

theorem vecAdd_assoc : ∀ {n : Nat} (u v w : Vec R n),
    vecAdd (vecAdd u v) w = vecAdd u (vecAdd v w)
  | 0, .nil, .nil, .nil => rfl
  | _ + 1, .cons a as, .cons b bs, .cons c cs =>
      vecConsCongr (add_assoc a b c) (vecAdd_assoc as bs cs)

theorem vecAdd_comm : ∀ {n : Nat} (u v : Vec R n), vecAdd u v = vecAdd v u
  | 0, .nil, .nil => rfl
  | _ + 1, .cons a as, .cons b bs =>
      vecConsCongr (add_comm a b) (vecAdd_comm as bs)

theorem vecZero_add : ∀ {n : Nat} (u : Vec R n), vecAdd (vecZero n) u = u
  | 0, .nil => rfl
  | _ + 1, .cons a as => vecConsCongr (zero_add a) (vecZero_add as)

theorem vecAdd_zero : ∀ {n : Nat} (u : Vec R n), vecAdd u (vecZero n) = u
  | 0, .nil => rfl
  | _ + 1, .cons a as => vecConsCongr (add_zero a) (vecAdd_zero as)

theorem vecAdd_neg_cancel : ∀ {n : Nat} (u : Vec R n), vecAdd u (vecNeg u) = vecZero n
  | 0, .nil => rfl
  | _ + 1, .cons a as => vecConsCongr (add_neg_cancel a) (vecAdd_neg_cancel as)

theorem vecNeg_add_cancel : ∀ {n : Nat} (u : Vec R n), vecAdd (vecNeg u) u = vecZero n
  | 0, .nil => rfl
  | _ + 1, .cons a as => vecConsCongr (neg_add_cancel a) (vecNeg_add_cancel as)

theorem vecSmul_add (c : R) : ∀ {n : Nat} (u v : Vec R n),
    vecSmul c (vecAdd u v) = vecAdd (vecSmul c u) (vecSmul c v)
  | 0, .nil, .nil => rfl
  | _ + 1, .cons a as, .cons b bs =>
      vecConsCongr (left_distrib c a b) (vecSmul_add c as bs)

theorem vecAdd_smul (a b : R) : ∀ {n : Nat} (u : Vec R n),
    vecSmul (add a b) u = vecAdd (vecSmul a u) (vecSmul b u)
  | 0, .nil => rfl
  | _ + 1, .cons x xs => vecConsCongr (right_distrib a b x) (vecAdd_smul a b xs)

theorem vecSmul_smul (a b : R) : ∀ {n : Nat} (u : Vec R n),
    vecSmul a (vecSmul b u) = vecSmul (mul a b) u
  | 0, .nil => rfl
  | _ + 1, .cons x xs => vecConsCongr (mul_assoc a b x).symm (vecSmul_smul a b xs)

theorem vecOne_smul : ∀ {n : Nat} (u : Vec R n), vecSmul one u = u
  | 0, .nil => rfl
  | _ + 1, .cons x xs => vecConsCongr (one_mul x) (vecOne_smul xs)

theorem vecZero_smul : ∀ {n : Nat} (u : Vec R n), vecSmul zero u = vecZero n
  | 0, .nil => rfl
  | _ + 1, .cons x xs => vecConsCongr (zero_mul x) (vecZero_smul xs)

theorem vecSmul_zero (c : R) : ∀ n : Nat, vecSmul c (vecZero n) = vecZero n
  | 0 => rfl
  | n + 1 => vecConsCongr (mul_zero c) (vecSmul_zero c n)

theorem vecNeg_smul (c : R) : ∀ {n : Nat} (u : Vec R n),
    vecNeg (vecSmul c u) = vecSmul c (vecNeg u)
  | 0, .nil => rfl
  | _ + 1, .cons x xs => by
      have h : neg (mul c x) = mul c (neg x) := by
        calc neg (mul c x)
            = add (neg (mul c x)) zero := (add_zero _).symm
          _ = add (neg (mul c x)) (mul c (add x (neg x))) := by rw [add_neg_cancel, mul_zero]
          _ = add (neg (mul c x)) (add (mul c x) (mul c (neg x))) := by rw [left_distrib]
          _ = add (add (neg (mul c x)) (mul c x)) (mul c (neg x)) := (add_assoc _ _ _).symm
          _ = add zero (mul c (neg x)) := by rw [neg_add_cancel]
          _ = mul c (neg x) := zero_add _
      exact vecConsCongr h (vecNeg_smul c xs)

theorem vecNeg_sub : ∀ {n : Nat} (u v : Vec R n), vecNeg (vecSub u v) = vecSub v u
  | 0, .nil, .nil => rfl
  | _ + 1, .cons a as, .cons b bs => vecConsCongr (neg_sub a b) (vecNeg_sub as bs)

theorem vecSub_eq_add_neg : ∀ {n : Nat} (u v : Vec R n), vecSub u v = vecAdd u (vecNeg v)
  | 0, .nil, .nil => rfl
  | _ + 1, .cons _ as, .cons _ bs => vecConsCongr rfl (vecSub_eq_add_neg as bs)

theorem vecStar_vecZero : ∀ n : Nat, vecStar (vecZero n : Vec R n) = vecZero n
  | 0 => rfl
  | n + 1 => vecConsCongr star_zero (vecStar_vecZero n)

theorem vecSum_vecAdd : ∀ {n : Nat} (u v : Vec R n),
    vecSum (vecAdd u v) = add (vecSum u) (vecSum v)
  | 0, .nil, .nil => (zero_add zero).symm
  | _ + 1, .cons a as, .cons b bs => by
      change add (add a b) (vecSum (vecAdd as bs)) = add (add a (vecSum as)) (add b (vecSum bs))
      rw [vecSum_vecAdd as bs]
      calc add (add a b) (add (vecSum as) (vecSum bs))
          = add a (add b (add (vecSum as) (vecSum bs))) := add_assoc _ _ _
        _ = add a (add (add (vecSum as) (vecSum bs)) b) := by rw [add_comm b _]
        _ = add a (add (vecSum as) (add (vecSum bs) b)) := by rw [add_assoc (vecSum as) _ b]
        _ = add a (add (vecSum as) (add b (vecSum bs))) := by rw [add_comm (vecSum bs) b]
        _ = add (add a (vecSum as)) (add b (vecSum bs)) := (add_assoc _ _ _).symm

theorem vecSum_vecSmul (c : R) : ∀ {n : Nat} (u : Vec R n),
    vecSum (vecSmul c u) = mul c (vecSum u)
  | 0, .nil => (mul_zero c).symm
  | _ + 1, .cons a as => by
      change add (mul c a) (vecSum (vecSmul c as)) = mul c (add a (vecSum as))
      rw [vecSum_vecSmul c as, left_distrib]

theorem vecSum_const_zero : ∀ {k : Nat} (xs : Vec R k), vecSum (Vec.map (fun _ => (zero : R)) xs) = zero
  | 0, .nil => rfl
  | _ + 1, .cons _ xs => by
      change add zero (vecSum (Vec.map (fun _ => (zero : R)) xs)) = zero
      rw [vecSum_const_zero xs, zero_add]

private theorem vecSum_map_const_zero : ∀ {α : Type} {k : Nat} (xs : Vec α k),
    vecSum (Vec.map (fun _ => (zero : R)) xs) = zero
  | _, 0, .nil => rfl
  | _, _ + 1, .cons _ xs => by
      change add zero (vecSum (Vec.map (fun _ => (zero : R)) xs)) = zero
      rw [vecSum_map_const_zero xs, zero_add]

theorem vecSumVec_add {n : Nat} : ∀ {k : Nat} (xs ys : Vec (Vec R n) k),
    vecSumVec n (Vec.zipWith vecAdd xs ys) = vecAdd (vecSumVec n xs) (vecSumVec n ys)
  | 0, .nil, .nil => (vecZero_add (vecZero n)).symm
  | _ + 1, .cons x xs, .cons y ys => by
      change vecAdd (vecAdd x y) (vecSumVec n (Vec.zipWith vecAdd xs ys)) =
             vecAdd (vecAdd x (vecSumVec n xs)) (vecAdd y (vecSumVec n ys))
      rw [vecSumVec_add xs ys]
      calc vecAdd (vecAdd x y) (vecAdd (vecSumVec n xs) (vecSumVec n ys))
          = vecAdd x (vecAdd y (vecAdd (vecSumVec n xs) (vecSumVec n ys))) := vecAdd_assoc _ _ _
        _ = vecAdd x (vecAdd (vecAdd (vecSumVec n xs) (vecSumVec n ys)) y) := by
              rw [vecAdd_comm y _]
        _ = vecAdd x (vecAdd (vecSumVec n xs) (vecAdd (vecSumVec n ys) y)) := by
              rw [vecAdd_assoc (vecSumVec n xs) _ y]
        _ = vecAdd x (vecAdd (vecSumVec n xs) (vecAdd y (vecSumVec n ys))) := by
              rw [vecAdd_comm (vecSumVec n ys) y]
        _ = vecAdd (vecAdd x (vecSumVec n xs)) (vecAdd y (vecSumVec n ys)) := (vecAdd_assoc _ _ _).symm

theorem vecSumVec_vecSmul (c : R) {n : Nat} : ∀ {k : Nat} (xs : Vec (Vec R n) k),
    vecSumVec n (Vec.map (vecSmul c) xs) = vecSmul c (vecSumVec n xs)
  | 0, .nil => (vecSmul_zero c n).symm
  | _ + 1, .cons x xs => by
      change vecAdd (vecSmul c x) (vecSumVec n (Vec.map (vecSmul c) xs)) =
             vecSmul c (vecAdd x (vecSumVec n xs))
      rw [vecSumVec_vecSmul c xs, vecSmul_add]

theorem vecSumVec_cons_map {α : Type} {n : Nat} (f : α → R) (g : α → Vec R n) :
    ∀ {k : Nat} (xs : Vec α k),
      vecSumVec (n + 1) (Vec.map (fun a => Vec.cons (f a) (g a)) xs) =
      Vec.cons (vecSum (Vec.map f xs)) (vecSumVec n (Vec.map g xs))
  | 0, .nil => rfl
  | _ + 1, .cons x xs => by
      change vecAdd (Vec.cons (f x) (g x))
               (vecSumVec (n + 1) (Vec.map (fun a => Vec.cons (f a) (g a)) xs)) =
             Vec.cons (add (f x) (vecSum (Vec.map f xs)))
               (vecAdd (g x) (vecSumVec n (Vec.map g xs)))
      rw [vecSumVec_cons_map f g xs]
      rfl

theorem vecDot_comm : ∀ {n : Nat} (u v : Vec R n), vecDot u v = vecDot v u := by
  intro n u v
  let rec h : ∀ {m : Nat} (a b : Vec R m), Vec.zipWith mul a b = Vec.zipWith mul b a
    | 0, .nil, .nil => rfl
    | _ + 1, .cons x xs, .cons y ys => vecConsCongr (mul_comm x y) (h xs ys)
  dsimp only [vecDot]
  rw [h u v]

private theorem vecZipWith_mul_add_left : ∀ {n : Nat} (u1 u2 v : Vec R n),
    Vec.zipWith mul (vecAdd u1 u2) v =
    vecAdd (Vec.zipWith mul u1 v) (Vec.zipWith mul u2 v)
  | 0, .nil, .nil, .nil => rfl
  | _ + 1, .cons a as, .cons b bs, .cons c cs =>
      vecConsCongr (right_distrib a b c) (vecZipWith_mul_add_left as bs cs)

theorem vecDot_vecAdd_left {n : Nat} (u1 u2 v : Vec R n) :
    vecDot (vecAdd u1 u2) v = add (vecDot u1 v) (vecDot u2 v) := by
  dsimp only [vecDot]
  rw [vecZipWith_mul_add_left u1 u2 v, vecSum_vecAdd]

theorem vecDot_vecAdd_right {n : Nat} (u v1 v2 : Vec R n) :
    vecDot u (vecAdd v1 v2) = add (vecDot u v1) (vecDot u v2) := by
  rw [vecDot_comm, vecDot_vecAdd_left, vecDot_comm v1 u, vecDot_comm v2 u]

private theorem vecZipWith_mul_smul_left (c : R) : ∀ {n : Nat} (u v : Vec R n),
    Vec.zipWith mul (vecSmul c u) v = vecSmul c (Vec.zipWith mul u v)
  | 0, .nil, .nil => rfl
  | _ + 1, .cons a as, .cons b bs =>
      vecConsCongr (mul_assoc c a b) (vecZipWith_mul_smul_left c as bs)

theorem vecDot_vecSmul_left (c : R) {n : Nat} (u v : Vec R n) :
    vecDot (vecSmul c u) v = mul c (vecDot u v) := by
  dsimp only [vecDot]
  rw [vecZipWith_mul_smul_left c u v, vecSum_vecSmul]

theorem vecDot_vecSmul_right (c : R) {n : Nat} (u v : Vec R n) :
    vecDot u (vecSmul c v) = mul c (vecDot u v) := by
  rw [vecDot_comm, vecDot_vecSmul_left, vecDot_comm v u]

theorem vecDot_vecZero_left : ∀ {n : Nat} (v : Vec R n), vecDot (vecZero n) v = zero := by
  intro n v
  calc vecDot (vecZero n) v
      = vecDot (vecSmul zero (vecZero n)) v := by rw [vecSmul_zero]
    _ = mul zero (vecDot (vecZero n) v) := vecDot_vecSmul_left zero _ _
    _ = zero := zero_mul _

theorem vecDot_vecZero_right {n : Nat} (u : Vec R n) : vecDot u (vecZero n) = zero := by
  rw [vecDot_comm, vecDot_vecZero_left]

/-! ### Matrix Identities -/

theorem matAdd_assoc {m n : Nat} (A B C : Mat R m n) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  induction m with
  | zero => cases A; cases B; cases C; rfl
  | succ _ ihm =>
    cases A with | cons ra as =>
    cases B with | cons rb bs =>
    cases C with | cons rc cs =>
    exact vecConsCongr (vecAdd_assoc ra rb rc) (ihm as bs cs)

theorem matAdd_comm {m n : Nat} (A B : Mat R m n) : matAdd A B = matAdd B A := by
  induction m with
  | zero => cases A; cases B; rfl
  | succ _ ihm =>
    cases A with | cons ra as =>
    cases B with | cons rb bs =>
    exact vecConsCongr (vecAdd_comm ra rb) (ihm as bs)

theorem matZero_add {m n : Nat} (A : Mat R m n) : matAdd (matZero m n) A = A := by
  induction m with
  | zero => cases A; rfl
  | succ _ ihm =>
    cases A with | cons ra as =>
    exact vecConsCongr (vecZero_add ra) (ihm as)

theorem matAdd_zero {m n : Nat} (A : Mat R m n) : matAdd A (matZero m n) = A := by
  rw [matAdd_comm, matZero_add]

theorem matAdd_neg_cancel {m n : Nat} (A : Mat R m n) : matAdd A (matNeg A) = matZero m n := by
  induction m with
  | zero => cases A; rfl
  | succ _ ihm =>
    cases A with | cons ra as =>
    exact vecConsCongr (vecAdd_neg_cancel ra) (ihm as)

theorem matNeg_add_cancel {m n : Nat} (A : Mat R m n) : matAdd (matNeg A) A = matZero m n := by
  rw [matAdd_comm, matAdd_neg_cancel]

theorem matSmul_add (c : R) {m n : Nat} (A B : Mat R m n) :
    matSmul c (matAdd A B) = matAdd (matSmul c A) (matSmul c B) := by
  induction m with
  | zero => cases A; cases B; rfl
  | succ _ ihm =>
    cases A with | cons ra as =>
    cases B with | cons rb bs =>
    exact vecConsCongr (vecSmul_add c ra rb) (ihm as bs)

theorem matAdd_smul (a b : R) {m n : Nat} (A : Mat R m n) :
    matSmul (add a b) A = matAdd (matSmul a A) (matSmul b A) := by
  induction m with
  | zero => cases A; rfl
  | succ _ ihm =>
    cases A with | cons ra as =>
    exact vecConsCongr (vecAdd_smul a b ra) (ihm as)

theorem matSmul_smul (a b : R) {m n : Nat} (A : Mat R m n) :
    matSmul a (matSmul b A) = matSmul (mul a b) A := by
  induction m with
  | zero => cases A; rfl
  | succ _ ihm =>
    cases A with | cons ra as =>
    exact vecConsCongr (vecSmul_smul a b ra) (ihm as)

theorem matOne_smul {m n : Nat} (A : Mat R m n) : matSmul one A = A := by
  induction m with
  | zero => cases A; rfl
  | succ _ ihm =>
    cases A with | cons ra as =>
    exact vecConsCongr (vecOne_smul ra) (ihm as)

theorem matZero_smul {m n : Nat} (A : Mat R m n) : matSmul zero A = matZero m n := by
  induction m with
  | zero => cases A; rfl
  | succ _ ihm =>
    cases A with | cons ra as =>
    exact vecConsCongr (vecZero_smul ra) (ihm as)

theorem matSmul_zero (c : R) {m n : Nat} : matSmul c (matZero m n : Mat R m n) = matZero m n := by
  induction m with
  | zero => rfl
  | succ _ ihm => exact vecConsCongr (vecSmul_zero c n) ihm

theorem matNeg_smul (c : R) {m n : Nat} (A : Mat R m n) :
    matNeg (matSmul c A) = matSmul c (matNeg A) := by
  induction m with
  | zero => cases A; rfl
  | succ _ ihm =>
    cases A with | cons ra as =>
    exact vecConsCongr (vecNeg_smul c ra) (ihm as)

theorem matNeg_sub {m n : Nat} (A B : Mat R m n) : matNeg (matSub A B) = matSub B A := by
  induction m with
  | zero => cases A; cases B; rfl
  | succ _ ihm =>
    cases A with | cons ra as =>
    cases B with | cons rb bs =>
    exact vecConsCongr (vecNeg_sub ra rb) (ihm as bs)

theorem matSub_eq_add_neg : ∀ {m n : Nat} (A B : Mat R m n), matSub A B = matAdd A (matNeg B)
  | 0, _, .nil, .nil => rfl
  | _ + 1, _, .cons ra as, .cons rb bs =>
      vecConsCongr (vecSub_eq_add_neg ra rb) (matSub_eq_add_neg as bs)

theorem matNeg_eq_smul_neg_one {m n : Nat} (X : Mat R m n) :
    matNeg X = matSmul (neg one) X := by
  induction m with
  | zero => cases X; rfl
  | succ _ ihm =>
    cases X with | cons rx rxs =>
    have hvec : vecNeg rx = vecSmul (neg one) rx := by
      clear ihm rxs
      induction n with
      | zero => cases rx; rfl
      | succ _ ihn =>
        cases rx with | cons x xs =>
        have hsc : neg x = mul (neg one) x := by
          calc neg x
              = add (neg x) zero := (add_zero _).symm
            _ = add (neg x) (mul (add one (neg one)) x) := by rw [add_neg_cancel, zero_mul]
            _ = add (neg x) (add (mul one x) (mul (neg one) x)) := by rw [right_distrib]
            _ = add (add (neg x) x) (mul (neg one) x) := by rw [one_mul, (add_assoc _ _ _).symm]
            _ = mul (neg one) x := by rw [neg_add_cancel, zero_add]
        exact vecConsCongr hsc (ihn xs)
    exact vecConsCongr hvec (ihm rxs)

private theorem matTranspose_zipWith_cons {α : Type} :
    ∀ {n m : Nat} (row : Vec α n) (Mt : Mat α n m),
      matTranspose (Vec.zipWith Vec.cons row Mt) = Vec.cons row (matTranspose Mt)
  | 0, _, .nil, .nil => rfl
  | _ + 1, _, .cons x xs, .cons r rs => by
      change Vec.zipWith Vec.cons (Vec.cons x r) (matTranspose (Vec.zipWith Vec.cons xs rs)) =
             Vec.cons (Vec.cons x xs) (Vec.zipWith Vec.cons r (matTranspose rs))
      rw [matTranspose_zipWith_cons xs rs]
      rfl

private theorem matTranspose_replicate_nil {α : Type} :
    ∀ n : Nat, matTranspose (Vec.replicate (.nil : Vec α 0) n) = (.nil : Mat α 0 n)
  | 0 => rfl
  | n + 1 => by
      change Vec.zipWith Vec.cons .nil (matTranspose (Vec.replicate (.nil : Vec α 0) n)) = .nil
      rw [matTranspose_replicate_nil n]
      rfl

theorem matTranspose_matTranspose {α : Type} :
    ∀ {m n : Nat} (M : Mat α m n), matTranspose (matTranspose M) = M
  | 0, n, .nil => matTranspose_replicate_nil n
  | _ + 1, _, .cons row rows => by
      change matTranspose (Vec.zipWith Vec.cons row (matTranspose rows)) = Vec.cons row rows
      rw [matTranspose_zipWith_cons, matTranspose_matTranspose rows]

theorem matTranspose_succ {α : Type} :
    ∀ {m n : Nat} (M : Mat α m (n + 1)),
      matTranspose M = Vec.cons (Vec.map vecHead M) (matTranspose (Vec.map vecTail M))
  | 0, _, .nil => rfl
  | _ + 1, _, .cons (.cons x xs) rows => by
      change Vec.zipWith Vec.cons (Vec.cons x xs) (matTranspose rows) =
             Vec.cons (Vec.cons x (Vec.map vecHead rows))
               (Vec.zipWith Vec.cons xs (matTranspose (Vec.map vecTail rows)))
      rw [matTranspose_succ rows]
      rfl

private theorem vecZipWith_cons_dot (w0 : R) {m : Nat} (ws : Vec R m) :
    ∀ {n : Nat} (row : Vec R n) (Mt : Mat R n m),
      Vec.zipWith (fun r mt => vecDot (Vec.cons r mt) (Vec.cons w0 ws)) row Mt =
      vecAdd (vecSmul w0 row) (matVecMul Mt ws)
  | 0, .nil, .nil => rfl
  | _ + 1, .cons r rs, .cons mt mts => by
      change Vec.cons (add (mul r w0) (vecDot mt ws))
               (Vec.zipWith (fun r' mt' => vecDot (Vec.cons r' mt') (Vec.cons w0 ws)) rs mts) =
             Vec.cons (add (mul w0 r) (vecDot mt ws))
               (vecAdd (vecSmul w0 rs) (matVecMul mts ws))
      rw [mul_comm r w0, vecZipWith_cons_dot w0 ws rs mts]

theorem matVecMul_matTranspose :
    ∀ {m n : Nat} (M : Mat R m n) (w : Vec R m),
      matVecMul (matTranspose M) w = linComb w M
  | 0, n, .nil, .nil => by
      change Vec.map (fun r => vecDot r .nil) (Vec.replicate .nil n) = vecZero n
      rw [Vec.map_replicate]
      rfl
  | _ + 1, _, .cons row rows, .cons w0 ws => by
      change Vec.map (fun r => vecDot r (Vec.cons w0 ws))
               (Vec.zipWith Vec.cons row (matTranspose rows)) =
             vecAdd (vecSmul w0 row) (linComb ws rows)
      rw [Vec.map_zipWith, vecZipWith_cons_dot, matVecMul_matTranspose rows ws]

theorem vecDot_linComb :
    ∀ {m n : Nat} (w : Vec R m) (M : Mat R m n) (v : Vec R n),
      vecDot (linComb w M) v = vecDot w (matVecMul M v)
  | 0, n, .nil, .nil, v => vecDot_vecZero_left v
  | _ + 1, _, .cons w0 ws, .cons row rows, v => by
      change vecDot (vecAdd (vecSmul w0 row) (linComb ws rows)) v =
             add (mul w0 (vecDot row v)) (vecDot ws (matVecMul rows v))
      rw [vecDot_vecAdd_left, vecDot_vecSmul_left, vecDot_linComb ws rows v]

theorem vecDot_matVecMul {m n : Nat} (w : Vec R m) (M : Mat R m n) (v : Vec R n) :
    vecDot w (matVecMul M v) = vecDot (matVecMul (matTranspose M) w) v := by
  rw [matVecMul_matTranspose, vecDot_linComb]

private theorem matTranspose_map_vecDot :
    ∀ {m n k : Nat} (B : Mat R m k) (Ct : Mat R n k),
      matTranspose (Vec.map (fun rowB => Vec.map (fun colC => vecDot rowB colC) Ct) B) =
      Vec.map (fun colC => Vec.map (fun rowB => vecDot rowB colC) B) Ct
  | 0, _, _, .nil, Ct => (Vec.map_const_replicate (.nil : Vec R 0) Ct).symm
  | _ + 1, _, _, .cons rowB rowsB, Ct => by
      change Vec.zipWith Vec.cons (Vec.map (fun colC => vecDot rowB colC) Ct)
               (matTranspose (Vec.map (fun r => Vec.map (fun colC => vecDot r colC) Ct) rowsB)) =
             Vec.map (fun colC => Vec.cons (vecDot rowB colC) (Vec.map (fun r => vecDot r colC) rowsB)) Ct
      rw [matTranspose_map_vecDot rowsB Ct]
      change Vec.zipWith Vec.cons (Vec.map (fun colC => vecDot rowB colC) Ct)
               (Vec.map (fun colC => Vec.map (fun r => vecDot r colC) rowsB) Ct) =
             Vec.map (fun colC => Vec.cons (vecDot rowB colC) (Vec.map (fun r => vecDot r colC) rowsB)) Ct
      induction Ct with
      | nil => rfl
      | cons c cs ihc => exact vecConsCongr rfl ihc

theorem matTranspose_matMul {m k n : Nat} (B : Mat R m k) (C : Mat R k n) :
    matTranspose (matMul B C) = Vec.map (matVecMul B) (matTranspose C) :=
  matTranspose_map_vecDot B (matTranspose C)

theorem matMul_assoc {m k l n : Nat} (A : Mat R m k) (B : Mat R k l) (C : Mat R l n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  dsimp only [matMul]
  rw [matTranspose_map_vecDot B (matTranspose C)]
  rw [Vec.map_map]
  apply Vec.map_ext
  intro rowA
  rw [Vec.map_map]
  apply Vec.map_ext
  intro colC
  have h1 : Vec.map (fun colB => vecDot rowA colB) (matTranspose B) =
      matVecMul (matTranspose B) rowA :=
    Vec.map_ext (fun colB => vecDot_comm rowA colB) _
  rw [h1]
  exact (vecDot_matVecMul rowA B colC).symm

private theorem matAdd_zipWith_cons :
    ∀ {n m : Nat} (ra rb : Vec R n) (MtA MtB : Mat R n m),
      matAdd (Vec.zipWith Vec.cons ra MtA) (Vec.zipWith Vec.cons rb MtB) =
      Vec.zipWith Vec.cons (vecAdd ra rb) (matAdd MtA MtB)
  | 0, _, .nil, .nil, .nil, .nil => rfl
  | _ + 1, _, .cons a as, .cons b bs, .cons ma mas, .cons mb mbs =>
      vecConsCongr rfl (matAdd_zipWith_cons as bs mas mbs)

theorem matTranspose_matAdd :
    ∀ {m n : Nat} (A B : Mat R m n),
      matTranspose (matAdd A B) = matAdd (matTranspose A) (matTranspose B)
  | 0, n, .nil, .nil => by
      change Vec.replicate (.nil : Vec R 0) n =
             Vec.zipWith vecAdd (Vec.replicate (.nil : Vec R 0) n) (Vec.replicate (.nil : Vec R 0) n)
      rw [Vec.zipWith_replicate_replicate]
      rfl
  | _ + 1, _, .cons ra as, .cons rb bs => by
      change Vec.zipWith Vec.cons (vecAdd ra rb) (matTranspose (matAdd as bs)) =
             matAdd (Vec.zipWith Vec.cons ra (matTranspose as))
                    (Vec.zipWith Vec.cons rb (matTranspose bs))
      rw [matTranspose_matAdd as bs, matAdd_zipWith_cons]

private theorem matSmul_zipWith_cons (c : R) :
    ∀ {n m : Nat} (r : Vec R n) (Mt : Mat R n m),
      matSmul c (Vec.zipWith Vec.cons r Mt) = Vec.zipWith Vec.cons (vecSmul c r) (matSmul c Mt)
  | 0, _, .nil, .nil => rfl
  | _ + 1, _, .cons x xs, .cons m ms => vecConsCongr rfl (matSmul_zipWith_cons c xs ms)

theorem matTranspose_matSmul (c : R) :
    ∀ {m n : Nat} (A : Mat R m n),
      matTranspose (matSmul c A) = matSmul c (matTranspose A)
  | 0, n, .nil => (Vec.map_replicate (vecSmul c) .nil n).symm
  | _ + 1, _, .cons r rs => by
      change Vec.zipWith Vec.cons (vecSmul c r) (matTranspose (matSmul c rs)) =
             matSmul c (Vec.zipWith Vec.cons r (matTranspose rs))
      rw [matTranspose_matSmul c rs, matSmul_zipWith_cons]

theorem matVecMul_vecAdd {m n : Nat} (M : Mat R m n) (u v : Vec R n) :
    matVecMul M (vecAdd u v) = vecAdd (matVecMul M u) (matVecMul M v) := by
  induction m with
  | zero => cases M; rfl
  | succ _ ihm =>
    cases M with | cons row rows =>
    exact vecConsCongr (vecDot_vecAdd_right row u v) (ihm rows)

theorem matVecMul_vecSmul (c : R) {m n : Nat} (M : Mat R m n) (v : Vec R n) :
    matVecMul M (vecSmul c v) = vecSmul c (matVecMul M v) := by
  induction m with
  | zero => cases M; rfl
  | succ _ ihm =>
    cases M with | cons row rows =>
    exact vecConsCongr (vecDot_vecSmul_right c row v) (ihm rows)

theorem matVecMul_matAdd :
    ∀ {m n : Nat} (A B : Mat R m n) (v : Vec R n),
      matVecMul (matAdd A B) v = vecAdd (matVecMul A v) (matVecMul B v)
  | 0, _, .nil, .nil, _ => rfl
  | _ + 1, _, .cons ra as, .cons rb bs, v =>
      vecConsCongr (vecDot_vecAdd_left ra rb v) (matVecMul_matAdd as bs v)

theorem matVecMul_matSmul (c : R) {m n : Nat} (A : Mat R m n) (v : Vec R n) :
    matVecMul (matSmul c A) v = vecSmul c (matVecMul A v) := by
  induction m with
  | zero => cases A; rfl
  | succ _ ihm =>
    cases A with | cons row rows =>
    exact vecConsCongr (vecDot_vecSmul_left c row v) (ihm rows)

theorem matMul_add {m k n : Nat} (A : Mat R m k) (B C : Mat R k n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  induction m with
  | zero => cases A; rfl
  | succ _ ihm =>
    cases A with | cons rowA rowsA =>
    have hhead : Vec.map (fun col => vecDot rowA col) (matTranspose (matAdd B C)) =
        vecAdd (Vec.map (fun col => vecDot rowA col) (matTranspose B))
               (Vec.map (fun col => vecDot rowA col) (matTranspose C)) := by
      rw [matTranspose_matAdd B C]
      have c1 : Vec.map (fun col => vecDot rowA col) (matAdd (matTranspose B) (matTranspose C)) =
          matVecMul (matAdd (matTranspose B) (matTranspose C)) rowA :=
        Vec.map_ext (fun col => vecDot_comm rowA col) _
      have c2 : Vec.map (fun col => vecDot rowA col) (matTranspose B) =
          matVecMul (matTranspose B) rowA :=
        Vec.map_ext (fun col => vecDot_comm rowA col) _
      have c3 : Vec.map (fun col => vecDot rowA col) (matTranspose C) =
          matVecMul (matTranspose C) rowA :=
        Vec.map_ext (fun col => vecDot_comm rowA col) _
      rw [c1, c2, c3, matVecMul_matAdd]
    exact vecConsCongr hhead (ihm rowsA)

theorem matAdd_mul {m k n : Nat} (A B : Mat R m k) (C : Mat R k n) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  induction m with
  | zero => cases A; cases B; rfl
  | succ _ ihm =>
    cases A with | cons ra as =>
    cases B with | cons rb bs =>
    have hhead : Vec.map (fun col => vecDot (vecAdd ra rb) col) (matTranspose C) =
        vecAdd (Vec.map (fun col => vecDot ra col) (matTranspose C))
               (Vec.map (fun col => vecDot rb col) (matTranspose C)) := by
      have c1 : Vec.map (fun col => vecDot (vecAdd ra rb) col) (matTranspose C) =
          matVecMul (matTranspose C) (vecAdd ra rb) :=
        Vec.map_ext (fun col => vecDot_comm (vecAdd ra rb) col) _
      have c2 : Vec.map (fun col => vecDot ra col) (matTranspose C) =
          matVecMul (matTranspose C) ra :=
        Vec.map_ext (fun col => vecDot_comm ra col) _
      have c3 : Vec.map (fun col => vecDot rb col) (matTranspose C) =
          matVecMul (matTranspose C) rb :=
        Vec.map_ext (fun col => vecDot_comm rb col) _
      rw [c1, c2, c3, matVecMul_vecAdd]
    exact vecConsCongr hhead (ihm as bs)

theorem matSmul_mul (c : R) {m k n : Nat} (A : Mat R m k) (B : Mat R k n) :
    matMul (matSmul c A) B = matSmul c (matMul A B) := by
  dsimp only [matMul]
  show Vec.map (fun rowA => Vec.map (fun colB => vecDot rowA colB) (matTranspose B)) (Vec.map (vecSmul c) A) =
       Vec.map (vecSmul c) (Vec.map (fun rowA => Vec.map (fun colB => vecDot rowA colB) (matTranspose B)) A)
  rw [Vec.map_map, Vec.map_map]
  apply Vec.map_ext
  intro rowA
  have h1 : Vec.map (fun colB => vecDot (vecSmul c rowA) colB) (matTranspose B) =
      matVecMul (matTranspose B) (vecSmul c rowA) :=
    Vec.map_ext (fun colB => vecDot_comm (vecSmul c rowA) colB) _
  have h2 : Vec.map (fun colB => vecDot rowA colB) (matTranspose B) =
      matVecMul (matTranspose B) rowA :=
    Vec.map_ext (fun colB => vecDot_comm rowA colB) _
  rw [h1, h2, matVecMul_vecSmul]

theorem matMul_smul {m k n : Nat} (A : Mat R m k) (c : R) (B : Mat R k n) :
    matMul A (matSmul c B) = matSmul c (matMul A B) := by
  dsimp only [matMul]
  show Vec.map (fun rowA => Vec.map (fun colB => vecDot rowA colB) (matTranspose (matSmul c B))) A =
       Vec.map (vecSmul c) (Vec.map (fun rowA => Vec.map (fun colB => vecDot rowA colB) (matTranspose B)) A)
  rw [Vec.map_map]
  apply Vec.map_ext
  intro rowA
  rw [matTranspose_matSmul c B]
  have h1 : Vec.map (fun colB => vecDot rowA colB) (matSmul c (matTranspose B)) =
      matVecMul (matSmul c (matTranspose B)) rowA :=
    Vec.map_ext (fun colB => vecDot_comm rowA colB) _
  have h2 : Vec.map (fun colB => vecDot rowA colB) (matTranspose B) =
      matVecMul (matTranspose B) rowA :=
    Vec.map_ext (fun colB => vecDot_comm rowA colB) _
  rw [h1, h2, matVecMul_matSmul]

theorem matMul_sub {m k n : Nat} (A : Mat R m k) (B C : Mat R k n) :
    matMul A (matSub B C) = matAdd (matMul A B) (matNeg (matMul A C)) := by
  have hsub : matSub B C = matAdd B (matNeg C) := matSub_eq_add_neg B C
  rw [hsub, matMul_add, matNeg_eq_smul_neg_one C, matMul_smul, ← matNeg_eq_smul_neg_one]

theorem matSub_mul {m k n : Nat} (A B : Mat R m k) (C : Mat R k n) :
    matMul (matSub A B) C = matAdd (matMul A C) (matNeg (matMul B C)) := by
  have hsub : matSub A B = matAdd A (matNeg B) := matSub_eq_add_neg A B
  rw [hsub, matAdd_mul, matNeg_eq_smul_neg_one B, matSmul_mul, ← matNeg_eq_smul_neg_one]

theorem matVecMul_unitVecs :
    ∀ {n : Nat} (v : Vec R n), matVecMul (unitVecs n) v = v
  | 0, .nil => rfl
  | n + 1, .cons x xs => by
      dsimp only [matVecMul, unitVecs, Vec.map]
      have hhead : vecDot (Vec.cons one (vecZero n)) (Vec.cons x xs) = x := by
        change add (mul one x) (vecDot (vecZero n) xs) = x
        rw [one_mul, vecDot_vecZero_left, add_zero]
      have htail : Vec.map (fun r => vecDot r (Vec.cons x xs)) (Vec.map (Vec.cons zero) (unitVecs n)) = xs := by
        rw [Vec.map_map]
        have hext : Vec.map (fun e => vecDot (Vec.cons zero e) (Vec.cons x xs)) (unitVecs n) =
            Vec.map (fun e => vecDot e xs) (unitVecs n) := by
          apply Vec.map_ext
          intro e
          change add (mul zero x) (vecDot e xs) = vecDot e xs
          rw [zero_mul, zero_add]
        rw [hext]
        exact matVecMul_unitVecs xs
      exact vecConsCongr hhead htail

private theorem matTranspose_map_cons (z : R) :
    ∀ {m n : Nat} (M : Mat R m n),
      matTranspose (Vec.map (Vec.cons z) M) = Vec.cons (Vec.replicate z m) (matTranspose M)
  | 0, _, .nil => rfl
  | _ + 1, _, .cons row rows => by
      change Vec.zipWith Vec.cons (Vec.cons z row) (matTranspose (Vec.map (Vec.cons z) rows)) =
             Vec.cons (Vec.cons z (Vec.replicate z _)) (Vec.zipWith Vec.cons row (matTranspose rows))
      rw [matTranspose_map_cons z rows]
      rfl

theorem matTranspose_unitVecs :
    ∀ n : Nat, matTranspose (unitVecs n : Mat R n n) = unitVecs n
  | 0 => rfl
  | n + 1 => by
      change Vec.zipWith Vec.cons (Vec.cons one (vecZero n))
               (matTranspose (Vec.map (Vec.cons zero) (unitVecs n))) =
             Vec.cons (Vec.cons one (vecZero n)) (Vec.map (Vec.cons zero) (unitVecs n))
      rw [matTranspose_map_cons zero (unitVecs n), matTranspose_unitVecs n]
      change Vec.cons (Vec.cons one (vecZero n))
               (Vec.zipWith Vec.cons (Vec.replicate zero n) (unitVecs n)) =
             Vec.cons (Vec.cons one (vecZero n)) (Vec.map (Vec.cons zero) (unitVecs n))
      rw [Vec.zipWith_replicate_left]

theorem matMul_one {m d : Nat} (A : Mat R m d) : matMul A (matOne d) = A := by
  dsimp only [matMul, matOne]
  rw [matTranspose_unitVecs]
  have hrow : ∀ rowA : Vec R d,
      Vec.map (fun colB => vecDot rowA colB) (unitVecs d) = rowA := by
    intro rowA
    have h1 : Vec.map (fun colB => vecDot rowA colB) (unitVecs d) = matVecMul (unitVecs d) rowA :=
      Vec.map_ext (fun colB => vecDot_comm rowA colB) _
    rw [h1, matVecMul_unitVecs]
  rw [Vec.map_ext hrow, Vec.map_id]

theorem matOne_mul {d n : Nat} (A : Mat R d n) : matMul (matOne d) A = A := by
  rw [← matTranspose_matTranspose (matMul (matOne d) A), matTranspose_matMul]
  dsimp only [matOne]
  rw [Vec.map_ext (fun col => matVecMul_unitVecs col), Vec.map_id, matTranspose_matTranspose]

/-! ### Trace, Sum, and Outer Product Identities -/

theorem matSum_vecConcat (m n : Nat) :
    ∀ {a b : Nat} (xs : Vec (Mat R m n) a) (ys : Vec (Mat R m n) b),
      matSum m n (vecConcat xs ys) = matAdd (matSum m n xs) (matSum m n ys)
  | _, 0, xs, .nil => (matAdd_zero (matSum m n xs)).symm
  | _, _ + 1, xs, .cons y ys => by
      change matAdd y (matSum m n (vecConcat xs ys)) =
             matAdd (matSum m n xs) (matAdd y (matSum m n ys))
      rw [matSum_vecConcat m n xs ys]
      calc matAdd y (matAdd (matSum m n xs) (matSum m n ys))
          = matAdd (matAdd y (matSum m n xs)) (matSum m n ys) := (matAdd_assoc _ _ _).symm
        _ = matAdd (matAdd (matSum m n xs) y) (matSum m n ys) := by rw [matAdd_comm y _]
        _ = matAdd (matSum m n xs) (matAdd y (matSum m n ys)) := matAdd_assoc _ _ _

theorem matSum_flattenMat (m n : Nat) :
    ∀ {a b : Nat} (M : Vec (Vec (Mat R m n) a) b),
      matSum m n (flattenMat M) = matSum m n (Vec.map (matSum m n) M)
  | _, 0, .nil => rfl
  | _, _ + 1, .cons col rest => by
      change matSum m n (vecConcat (flattenMat rest) col) =
             matAdd (matSum m n col) (matSum m n (Vec.map (matSum m n) rest))
      rw [matSum_vecConcat, matSum_flattenMat m n rest, matAdd_comm]

theorem matSum_cons_map {α : Type} (m n : Nat) (f : α → Vec R n) (g : α → Mat R m n) :
    ∀ {k : Nat} (xs : Vec α k),
      matSum (m + 1) n (Vec.map (fun a => Vec.cons (f a) (g a)) xs) =
      Vec.cons (vecSumVec n (Vec.map f xs)) (matSum m n (Vec.map g xs))
  | 0, .nil => rfl
  | _ + 1, .cons x xs => by
      change matAdd (Vec.cons (f x) (g x))
               (matSum (m + 1) n (Vec.map (fun a => Vec.cons (f a) (g a)) xs)) =
             Vec.cons (vecAdd (f x) (vecSumVec n (Vec.map f xs)))
               (matAdd (g x) (matSum m n (Vec.map g xs)))
      rw [matSum_cons_map m n f g xs]
      rfl

private theorem matAdd_outerProd_left :
    ∀ {m n : Nat} (u1 u2 : Vec R m) (v : Vec R n),
      matAdd (outerProd u1 v) (outerProd u2 v) = outerProd (vecAdd u1 u2) v
  | 0, _, .nil, .nil, _ => rfl
  | _ + 1, _, .cons a as, .cons b bs, v =>
      vecConsCongr (vecAdd_smul a b v).symm (matAdd_outerProd_left as bs v)

theorem matSmul_outerProd_left {m n : Nat} (c : R) (u : Vec R m) (v : Vec R n) :
    matSmul c (outerProd u v) = outerProd (vecSmul c u) v := by
  induction m with
  | zero => cases u; rfl
  | succ _ ihm =>
    cases u with | cons a as =>
    exact vecConsCongr (vecSmul_smul c a v) (ihm as)

theorem matSum_outerProd_left {α : Type} {m n : Nat} (f : α → Vec R m) (v : Vec R n) :
    ∀ {k : Nat} (xs : Vec α k),
      matSum m n (Vec.map (fun e => outerProd (f e) v) xs) = outerProd (vecSumVec m (Vec.map f xs)) v
  | 0, .nil => by
      change matZero m n = Vec.map (fun a => vecSmul a v) (vecZero m)
      dsimp only [matZero, vecZero]
      rw [Vec.map_replicate, vecZero_smul]
      rfl
  | _ + 1, .cons x xs => by
      change matAdd (outerProd (f x) v) (matSum m n (Vec.map (fun e => outerProd (f e) v) xs)) =
             outerProd (vecAdd (f x) (vecSumVec m (Vec.map f xs))) v
      rw [matSum_outerProd_left f v xs, matAdd_outerProd_left]

private theorem vecZipWith_cons_outerProd (a : R) {m : Nat} (as : Vec R m) :
    ∀ {n : Nat} (v : Vec R n) (Mt : Mat R n m),
      Vec.map vecStar (Vec.zipWith Vec.cons (vecSmul a v) Mt) =
      Vec.zipWith (fun b srow => Vec.cons (mul b (star a)) srow) (vecStar v) (Vec.map vecStar Mt)
  | 0, .nil, .nil => rfl
  | _ + 1, .cons b bs, .cons mt mts => by
      change Vec.cons (Vec.cons (star (mul a b)) (vecStar mt))
               (Vec.map vecStar (Vec.zipWith Vec.cons (vecSmul a bs) mts)) =
             Vec.cons (Vec.cons (mul (star b) (star a)) (vecStar mt))
               (Vec.zipWith (fun b' srow => Vec.cons (mul b' (star a)) srow) (vecStar bs) (Vec.map vecStar mts))
      rw [star_mul a b, vecZipWith_cons_outerProd a as bs mts]

private theorem zipWith_cons_outerProd_eq {m n : Nat} (sa : R) (sas : Vec R m) :
    ∀ (sv : Vec R n),
      Vec.zipWith (fun b srow => Vec.cons (mul b sa) srow) sv (outerProd sv sas) =
      outerProd sv (Vec.cons sa sas)
  | .nil => rfl
  | .cons _ _ => vecConsCongr rfl (zipWith_cons_outerProd_eq sa sas _)

theorem matConjTranspose_outerProd :
    ∀ {m n : Nat} (u : Vec R m) (v : Vec R n),
      matConjTranspose (outerProd u v) = outerProd (vecStar v) (vecStar u)
  | 0, n, .nil, v => by
      change Vec.map vecStar (Vec.replicate (.nil : Vec R 0) n) =
             Vec.map (fun a => vecSmul a (.nil : Vec R 0)) (vecStar v)
      rw [Vec.map_replicate]
      have hconst : Vec.map (fun a => vecSmul a (.nil : Vec R 0)) (vecStar v) =
          Vec.map (fun _ => (.nil : Vec R 0)) (vecStar v) :=
        Vec.map_ext (fun _ => rfl) _
      rw [hconst, Vec.map_const_replicate]
      rfl
  | _ + 1, _, .cons a as, v => by
      change Vec.map vecStar (Vec.zipWith Vec.cons (vecSmul a v) (matTranspose (outerProd as v))) =
             outerProd (vecStar v) (Vec.cons (star a) (vecStar as))
      rw [vecZipWith_cons_outerProd a as v (matTranspose (outerProd as v))]
      change Vec.zipWith (fun b srow => Vec.cons (mul b (star a)) srow) (vecStar v)
               (matConjTranspose (outerProd as v)) =
             outerProd (vecStar v) (Vec.cons (star a) (vecStar as))
      rw [matConjTranspose_outerProd as v, zipWith_cons_outerProd_eq]

private theorem matDiag_matMul_succ {m k : Nat} (row0 : Vec R k) (rows : Mat R m k) (B : Mat R k (m + 1)) :
    matDiag (matMul (Vec.cons row0 rows) B) =
    Vec.cons (vecDot row0 (Vec.map vecHead B)) (matDiag (matMul rows (Vec.map vecTail B))) := by
  dsimp only [matMul]
  rw [matTranspose_succ B]
  change Vec.cons (vecDot row0 (Vec.map vecHead B))
           (matDiag (Vec.map vecTail (Vec.map (fun rowA => Vec.map (fun colB => vecDot rowA colB)
             (Vec.cons (Vec.map vecHead B) (matTranspose (Vec.map vecTail B)))) rows))) =
         Vec.cons (vecDot row0 (Vec.map vecHead B)) (matDiag (matMul rows (Vec.map vecTail B)))
  rw [Vec.map_map]
  rfl

private theorem matVecMul_nil {m : Nat} (ρ : Mat R m 0) : matVecMul ρ .nil = vecZero m := by
  induction m with
  | zero => cases ρ; rfl
  | succ _ ihm =>
    cases ρ with | cons row rows =>
    cases row
    exact vecConsCongr rfl (ihm rows)

private theorem matVecMul_cons :
    ∀ {m n : Nat} (ρ : Mat R m (n + 1)) (v0 : R) (vs : Vec R n),
      matVecMul ρ (Vec.cons v0 vs) =
      vecAdd (vecSmul v0 (Vec.map vecHead ρ)) (matVecMul (Vec.map vecTail ρ) vs)
  | 0, _, .nil, _, _ => rfl
  | _ + 1, _, .cons (.cons x xs) rows, v0, vs => by
      change Vec.cons (add (mul x v0) (vecDot xs vs)) (matVecMul rows (Vec.cons v0 vs)) =
             Vec.cons (add (mul v0 x) (vecDot xs vs))
               (vecAdd (vecSmul v0 (Vec.map vecHead rows)) (matVecMul (Vec.map vecTail rows) vs))
      rw [mul_comm x v0, matVecMul_cons rows v0 vs]

theorem matTrace_matMul_outerProd :
    ∀ {m n : Nat} (v : Vec R n) (u : Vec R m) (ρ : Mat R m n),
      matTrace (matMul (outerProd v u) ρ) = vecDot u (matVecMul ρ v)
  | _, 0, .nil, u, ρ => by
      rw [matVecMul_nil ρ, vecDot_vecZero_right u]
      rfl
  | _, _ + 1, .cons v0 vs, u, ρ => by
      change vecSum (matDiag (matMul (Vec.cons (vecSmul v0 u) (outerProd vs u)) ρ)) =
             vecDot u (matVecMul ρ (Vec.cons v0 vs))
      rw [matDiag_matMul_succ]
      change add (vecDot (vecSmul v0 u) (Vec.map vecHead ρ))
               (vecSum (matDiag (matMul (outerProd vs u) (Vec.map vecTail ρ)))) =
             vecDot u (matVecMul ρ (Vec.cons v0 vs))
      have ih : vecSum (matDiag (matMul (outerProd vs u) (Vec.map vecTail ρ))) =
          vecDot u (matVecMul (Vec.map vecTail ρ) vs) :=
        matTrace_matMul_outerProd vs u (Vec.map vecTail ρ)
      rw [ih, vecDot_vecSmul_left, ← vecDot_vecSmul_right v0 u (Vec.map vecHead ρ),
          ← vecDot_vecAdd_right, ← matVecMul_cons ρ v0 vs]

theorem unitVecs_star_eq {α : Type} :
    ∀ (k : Nat) (F' : Vec R k → Vec R k → α),
      Vec.map (fun e => F' (vecStar e) e) (unitVecs k) =
      Vec.map (fun e => F' e e) (unitVecs k)
  | 0, _ => rfl
  | k + 1, F' => by
      have hhead : F' (vecStar (Vec.cons one (vecZero k))) (Vec.cons one (vecZero k)) =
          F' (Vec.cons one (vecZero k)) (Vec.cons one (vecZero k)) := by
        have hst : vecStar (Vec.cons one (vecZero k) : Vec R (k + 1)) = Vec.cons one (vecZero k) :=
          vecConsCongr star_one (vecStar_vecZero k)
        rw [hst]
      have htail : Vec.map (fun e => F' (vecStar e) e) (Vec.map (Vec.cons zero) (unitVecs k)) =
          Vec.map (fun e => F' e e) (Vec.map (Vec.cons zero) (unitVecs k)) := by
        rw [Vec.map_map, Vec.map_map]
        have h0 : ∀ e : Vec R k, vecStar (Vec.cons zero e) = Vec.cons zero (vecStar e) :=
          fun e => vecConsCongr star_zero rfl
        have h1 : Vec.map (fun e => F' (vecStar (Vec.cons zero e)) (Vec.cons zero e)) (unitVecs k) =
            Vec.map (fun e => F' (Vec.cons zero (vecStar e)) (Vec.cons zero e)) (unitVecs k) :=
          Vec.map_ext (fun e => by rw [h0 e]) (unitVecs k)
        rw [h1]
        exact unitVecs_star_eq k (fun a b => F' (Vec.cons zero a) (Vec.cons zero b))
      change Vec.cons (F' (vecStar (Vec.cons one (vecZero k))) (Vec.cons one (vecZero k)))
               (Vec.map (fun e => F' (vecStar e) e) (Vec.map (Vec.cons zero) (unitVecs k))) =
             Vec.cons (F' (Vec.cons one (vecZero k)) (Vec.cons one (vecZero k)))
               (Vec.map (fun e => F' e e) (Vec.map (Vec.cons zero) (unitVecs k)))
      exact vecConsCongr hhead htail

theorem unitVecs_reconstruct :
    ∀ {n : Nat} (v : Vec R n),
      vecSumVec n (Vec.map (fun e => vecSmul (vecDot e v) e) (unitVecs n)) = v
  | 0, .nil => rfl
  | n + 1, .cons x xs => by
      have hhead : vecSmul (vecDot (Vec.cons one (vecZero n)) (Vec.cons x xs)) (Vec.cons one (vecZero n)) =
          Vec.cons x (vecZero n) := by
        have hd : vecDot (Vec.cons one (vecZero n)) (Vec.cons x xs) = x := by
          change add (mul one x) (vecDot (vecZero n) xs) = x
          rw [one_mul, vecDot_vecZero_left, add_zero]
        rw [hd]
        exact vecConsCongr (mul_one x) (vecSmul_zero x n)
      have htail : vecSumVec (n + 1)
          (Vec.map (fun e => vecSmul (vecDot e (Vec.cons x xs)) e)
            (Vec.map (Vec.cons zero) (unitVecs n))) =
          Vec.cons zero xs := by
        rw [Vec.map_map]
        have hmap : Vec.map (fun e => vecSmul (vecDot (Vec.cons zero e) (Vec.cons x xs)) (Vec.cons zero e)) (unitVecs n) =
            Vec.map (fun e => Vec.cons zero (vecSmul (vecDot e xs) e)) (unitVecs n) := by
          apply Vec.map_ext
          intro e
          have hd : vecDot (Vec.cons zero e) (Vec.cons x xs) = vecDot e xs := by
            change add (mul zero x) (vecDot e xs) = vecDot e xs
            rw [zero_mul, zero_add]
          rw [hd]
          exact vecConsCongr (mul_zero _) rfl
        rw [hmap, vecSumVec_cons_map (fun _ => zero) (fun e => vecSmul (vecDot e xs) e) (unitVecs n)]
        exact vecConsCongr (vecSum_map_const_zero (unitVecs n)) (unitVecs_reconstruct xs)
      change vecAdd (vecSmul (vecDot (Vec.cons one (vecZero n)) (Vec.cons x xs)) (Vec.cons one (vecZero n)))
               (vecSumVec (n + 1) (Vec.map (fun e => vecSmul (vecDot e (Vec.cons x xs)) e)
                 (Vec.map (Vec.cons zero) (unitVecs n)))) =
             Vec.cons x xs
      rw [hhead, htail]
      exact vecConsCongr (add_zero x) (vecZero_add xs)

end LinearAlgebra

/-! =========================================================================
    PART 1: SUPEROPERATORS & THE SHARED REALITY SUBMODULE (CONSTRUCTIVE)
    ========================================================================= -/

section SharedRealityCore
variable {R : Type} [HalfStarRing R]

open HalfStarRing

/-- A constructive linear superoperator on `Mat R d d`. -/
structure Superoperator (R : Type) [HalfStarRing R] (d : Nat) where
  apply    : Mat R d d → Mat R d d
  map_add  : ∀ A B : Mat R d d, apply (matAdd A B) = matAdd (apply A) (apply B)
  map_smul : ∀ (c : R) (A : Mat R d d), apply (matSmul c A) = matSmul c (apply A)

def IsFixedPoint {d : Nat} (E : Superoperator R d) (ρ : Mat R d d) : Prop :=
  E.apply ρ = ρ

/-- Constructive submodule predicate carrying explicit closure under `+`, `•`, `0`. -/
structure ConstructiveSubmodule (R : Type) [HalfStarRing R] (d : Nat) where
  mem       : Mat R d d → Prop
  zero_mem  : mem (matZero d d)
  add_mem   : ∀ {A B}, mem A → mem B → mem (matAdd A B)
  smul_mem  : ∀ (c : R) {A}, mem A → mem (matSmul c A)

def ConstructiveSubmodule.inter {d : Nat}
    (S₁ S₂ : ConstructiveSubmodule R d) : ConstructiveSubmodule R d where
  mem      := fun A => S₁.mem A ∧ S₂.mem A
  zero_mem := ⟨S₁.zero_mem, S₂.zero_mem⟩
  add_mem  := by
    intro A B hA hB
    exact ⟨S₁.add_mem hA.1 hB.1, S₂.add_mem hA.2 hB.2⟩
  smul_mem := by
    intro c A hA
    exact ⟨S₁.smul_mem c hA.1, S₂.smul_mem c hA.2⟩

private theorem superop_map_zero {d : Nat} (E : Superoperator R d) :
    E.apply (matZero d d) = matZero d d := by
  calc E.apply (matZero d d)
      = E.apply (matSmul zero (matZero d d)) := by rw [matSmul_zero]
    _ = matSmul zero (E.apply (matZero d d)) := E.map_smul zero _
    _ = matZero d d := matZero_smul _

/-- Consensual reality stabilized by `E`: the invariant submodule `ker(E - id)`. -/
def sharedRealitySubmodule {d : Nat} (E : Superoperator R d) : ConstructiveSubmodule R d where
  mem      := fun ρ => IsFixedPoint E ρ
  zero_mem := superop_map_zero E
  add_mem  := by
    intro A B hA hB
    change E.apply (matAdd A B) = matAdd A B
    rw [E.map_add, hA, hB]
  smul_mem := by
    intro c A hA
    change E.apply (matSmul c A) = matSmul c A
    rw [E.map_smul, hA]

theorem mem_sharedReality_iff {d : Nat} (E : Superoperator R d) (ρ : Mat R d d) :
    (sharedRealitySubmodule E).mem ρ ↔ IsFixedPoint E ρ :=
  Iff.rfl

def intersubjectiveConsensus {d : Nat} (E₁ E₂ : Superoperator R d) :
    ConstructiveSubmodule R d :=
  (sharedRealitySubmodule E₁).inter (sharedRealitySubmodule E₂)

theorem mem_intersubjectiveConsensus_iff {d : Nat} (E₁ E₂ : Superoperator R d)
    (ρ : Mat R d d) :
    (intersubjectiveConsensus E₁ E₂).mem ρ ↔ IsFixedPoint E₁ ρ ∧ IsFixedPoint E₂ ρ :=
  Iff.rfl

/-! =========================================================================
    PART 2: THE KREIN SPECTRAL WELD SUPEROPERATOR η(A) = J A J
    ========================================================================= -/

def etaWeld {d : Nat} (J A : Mat R d d) : Mat R d d :=
  matMul (matMul J A) J

def fpPart {d : Nat} (J A : Mat R d d) : Mat R d d :=
  matSmul half (matAdd A (etaWeld J A))

def epPart {d : Nat} (J A : Mat R d d) : Mat R d d :=
  matSmul half (matSub A (etaWeld J A))

theorem etaWeld_involutive {d : Nat} (J : Mat R d d) (hJ : matMul J J = matOne d)
    (A : Mat R d d) :
    etaWeld J (etaWeld J A) = A := by
  dsimp only [etaWeld]
  calc matMul (matMul J (matMul (matMul J A) J)) J
      = matMul (matMul (matMul J J) A) (matMul J J) := by
          rw [← matMul_assoc J (matMul J A) J, ← matMul_assoc J J A,
              matMul_assoc (matMul (matMul J J) A) J J]
    _ = matMul (matMul (matOne d) A) (matOne d) := by rw [hJ]
    _ = A := by rw [matOne_mul, matMul_one]

private theorem vecAdd_vecSmul_half_self : ∀ {n : Nat} (u : Vec R n),
    vecAdd (vecSmul half u) (vecSmul half u) = u
  | 0, .nil => rfl
  | _ + 1, .cons x xs => vecConsCongr (half_mul_add_half_mul x) (vecAdd_vecSmul_half_self xs)

private theorem matAdd_matSmul_half_self : ∀ {m n : Nat} (A : Mat R m n),
    matAdd (matSmul half A) (matSmul half A) = A
  | 0, _, .nil => rfl
  | _ + 1, _, .cons row rows =>
      vecConsCongr (vecAdd_vecSmul_half_self row) (matAdd_matSmul_half_self rows)

theorem fp_add_ep {d : Nat} (J A : Mat R d d) :
    matAdd (fpPart J A) (epPart J A) = A := by
  dsimp only [fpPart, epPart]
  rw [← matSmul_add]
  have h : matAdd (matAdd A (etaWeld J A)) (matSub A (etaWeld J A)) = matAdd A A := by
    have hsub : matSub A (etaWeld J A) = matAdd A (matNeg (etaWeld J A)) :=
      matSub_eq_add_neg A (etaWeld J A)
    rw [hsub]
    calc matAdd (matAdd A (etaWeld J A)) (matAdd A (matNeg (etaWeld J A)))
        = matAdd A (matAdd (etaWeld J A) (matAdd A (matNeg (etaWeld J A)))) := matAdd_assoc _ _ _
      _ = matAdd A (matAdd (matAdd A (matNeg (etaWeld J A))) (etaWeld J A)) := by
            rw [matAdd_comm (etaWeld J A) (matAdd A (matNeg (etaWeld J A)))]
      _ = matAdd A (matAdd A (matAdd (matNeg (etaWeld J A)) (etaWeld J A))) := by
            rw [matAdd_assoc A (matNeg (etaWeld J A)) (etaWeld J A)]
      _ = matAdd A (matAdd A (matZero d d)) := by rw [matNeg_add_cancel]
      _ = matAdd A A := by rw [matAdd_zero]
  rw [h, matSmul_add]
  exact matAdd_matSmul_half_self A

theorem etaWeld_fpPart {d : Nat} (J : Mat R d d) (hJ : matMul J J = matOne d)
    (A : Mat R d d) :
    etaWeld J (fpPart J A) = fpPart J A := by
  dsimp only [fpPart, etaWeld]
  rw [matMul_smul, matSmul_mul]
  have h : matMul (matMul J (matAdd A (matMul (matMul J A) J))) J =
      matAdd A (matMul (matMul J A) J) := by
    rw [matMul_add, matAdd_mul]
    have h2 : matMul (matMul J (matMul (matMul J A) J)) J = A := by
      calc matMul (matMul J (matMul (matMul J A) J)) J
          = matMul (matMul (matMul J J) A) (matMul J J) := by
              rw [← matMul_assoc J (matMul J A) J, ← matMul_assoc J J A,
                  matMul_assoc (matMul (matMul J J) A) J J]
        _ = matMul (matMul (matOne d) A) (matOne d) := by rw [hJ]
        _ = A := by rw [matOne_mul, matMul_one]
    rw [h2, matAdd_comm]
  rw [h]

theorem fpPart_comm_J {d : Nat} (J : Mat R d d) (hJ : matMul J J = matOne d)
    (A : Mat R d d) :
    matMul (fpPart J A) J = matMul J (fpPart J A) := by
  dsimp only [fpPart, etaWeld]
  rw [matSmul_mul, matMul_smul]
  have hleft : matMul (matAdd A (matMul (matMul J A) J)) J =
      matAdd (matMul A J) (matMul J A) := by
    rw [matAdd_mul, matMul_assoc (matMul J A) J J, hJ, matMul_one]
  have hright : matMul J (matAdd A (matMul (matMul J A) J)) =
      matAdd (matMul J A) (matMul A J) := by
    rw [matMul_add, ← matMul_assoc J (matMul J A) J, ← matMul_assoc J J A, hJ, matOne_mul]
  rw [hleft, hright, matAdd_comm]

theorem epPart_anticomm_J {d : Nat} (J : Mat R d d) (hJ : matMul J J = matOne d)
    (A : Mat R d d) :
    matMul (epPart J A) J = matNeg (matMul J (epPart J A)) := by
  dsimp only [epPart, etaWeld]
  rw [matSmul_mul, matMul_smul, matNeg_smul]
  have hleft : matMul (matSub A (matMul (matMul J A) J)) J =
      matSub (matMul A J) (matMul J A) := by
    rw [matSub_mul, matMul_assoc (matMul J A) J J, hJ, matMul_one, matSub_eq_add_neg]
  have hright : matMul J (matSub A (matMul (matMul J A) J)) =
      matSub (matMul J A) (matMul A J) := by
    rw [matMul_sub, ← matMul_assoc J (matMul J A) J, ← matMul_assoc J J A, hJ, matOne_mul,
      matSub_eq_add_neg]
  rw [hleft, hright, matNeg_sub]

/-! =========================================================================
    PART 3: THE UNIVERSAL DUAL-FRAME RECONSTRUCTION (MACHIAN HOLONOMY)
    ========================================================================= -/

structure LosslessFrame (R : Type) [HalfStarRing R] (d N : Nat) where
  frame       : Vec (Mat R d d) N
  dualFrame   : Vec (Mat R d d) N
  reconstruct : ∀ ρ : Mat R d d,
    matSum d d (Vec.zipWith (fun F D => matSmul (matTrace (matMul (matConjTranspose F) ρ)) D)
      frame dualFrame) = ρ

def analyze {d N : Nat} (F : LosslessFrame R d N) (ρ : Mat R d d) : Vec R N :=
  Vec.map (fun F_i => matTrace (matMul (matConjTranspose F_i) ρ)) F.frame

def synthesize {d N : Nat} (F : LosslessFrame R d N) (p : Vec R N) : Mat R d d :=
  matSum d d (Vec.zipWith matSmul p F.dualFrame)

theorem machian_holonomy_lossless {d N : Nat} (F : LosslessFrame R d N) (ρ : Mat R d d) :
    synthesize F (analyze F ρ) = ρ := by
  dsimp only [synthesize, analyze]
  rw [Vec.zipWith_map_left]
  exact F.reconstruct ρ

def unitMatsRect (m n : Nat) : Vec (Mat R m n) (m * n) :=
  flattenMat (Vec.map (fun e_c => Vec.map (fun e_r => outerProd e_r e_c) (unitVecs m)) (unitVecs n))

private theorem matSum_zero_rows {n : Nat} :
    ∀ (k : Nat), matSum 0 n (Vec.replicate (.nil : Mat R 0 n) k) = (.nil : Mat R 0 n)
  | 0 => rfl
  | k + 1 => by
      change matAdd (.nil : Mat R 0 n) (matSum 0 n (Vec.replicate .nil k)) = .nil
      rw [matSum_zero_rows k]
      rfl

private theorem sum_outerProd_matVecMul {n : Nat} :
    ∀ {m : Nat} (ρ : Mat R m n),
      matSum m n (Vec.map (fun e_c : Vec R n => outerProd (matVecMul ρ e_c) e_c) (unitVecs n)) = ρ
  | 0, .nil => by
      have hconst : Vec.map (fun e_c : Vec R n => outerProd (matVecMul (.nil : Mat R 0 n) e_c) e_c) (unitVecs n) =
          Vec.map (fun _ => (.nil : Mat R 0 n)) (unitVecs n) :=
        Vec.map_ext (fun _ => rfl) _
      rw [hconst, Vec.map_const_replicate]
      exact matSum_zero_rows n
  | m + 1, .cons row0 rows => by
      have hmap : Vec.map (fun e_c : Vec R n => outerProd (matVecMul (.cons row0 rows) e_c) e_c) (unitVecs n) =
          Vec.map (fun e_c : Vec R n =>
            Vec.cons (vecSmul (vecDot row0 e_c) e_c) (outerProd (matVecMul rows e_c) e_c)) (unitVecs n) := rfl
      rw [hmap, matSum_cons_map m n (fun e_c => vecSmul (vecDot row0 e_c) e_c)
            (fun e_c => outerProd (matVecMul rows e_c) e_c)]
      have hrow : vecSumVec n (Vec.map (fun e_c => vecSmul (vecDot row0 e_c) e_c) (unitVecs n)) = row0 := by
        have hext : Vec.map (fun e_c => vecSmul (vecDot row0 e_c) e_c) (unitVecs n) =
            Vec.map (fun e_c => vecSmul (vecDot e_c row0) e_c) (unitVecs n) :=
          Vec.map_ext (fun e_c => by rw [vecDot_comm row0 e_c]) (unitVecs n)
        rw [hext]
        exact unitVecs_reconstruct row0
      rw [hrow, sum_outerProd_matVecMul rows]

private theorem reconstruct_rect (m n : Nat) (ρ : Mat R m n) :
    matSum m n (Vec.map (fun E => matSmul (matTrace (matMul (matConjTranspose E) ρ)) E)
      (unitMatsRect m n)) = ρ := by
  dsimp only [unitMatsRect]
  rw [Vec.map_flattenMat, matSum_flattenMat, Vec.map_map, Vec.map_map]
  have hinner : Vec.map (fun e_c : Vec R n =>
      matSum m n (Vec.map (fun E => matSmul (matTrace (matMul (matConjTranspose E) ρ)) E)
        (Vec.map (fun e_r : Vec R m => outerProd e_r e_c) (unitVecs m)))) (unitVecs n) =
      Vec.map (fun e_c : Vec R n =>
        outerProd (matVecMul ρ (vecStar e_c)) e_c) (unitVecs n) := by
    apply Vec.map_ext
    intro e_c
    rw [Vec.map_map]
    have hstep1 : Vec.map (fun e_r : Vec R m =>
        matSmul (matTrace (matMul (matConjTranspose (outerProd e_r e_c)) ρ))
          (outerProd e_r e_c)) (unitVecs m) =
        Vec.map (fun e_r : Vec R m =>
          matSmul (vecDot (vecStar e_r) (matVecMul ρ (vecStar e_c)))
            (outerProd e_r e_c)) (unitVecs m) := by
      apply Vec.map_ext
      intro e_r
      rw [matConjTranspose_outerProd, matTrace_matMul_outerProd]
    have hstep2 : Vec.map (fun e_r : Vec R m =>
        matSmul (vecDot (vecStar e_r) (matVecMul ρ (vecStar e_c)))
          (outerProd e_r e_c)) (unitVecs m) =
        Vec.map (fun e_r : Vec R m =>
          matSmul (vecDot e_r (matVecMul ρ (vecStar e_c)))
            (outerProd e_r e_c)) (unitVecs m) :=
      unitVecs_star_eq m (fun a b =>
        matSmul (vecDot a (matVecMul ρ (vecStar e_c))) (outerProd b e_c))
    have hstep3 : Vec.map (fun e_r : Vec R m =>
        matSmul (vecDot e_r (matVecMul ρ (vecStar e_c)))
          (outerProd e_r e_c)) (unitVecs m) =
        Vec.map (fun e_r : Vec R m =>
          outerProd (vecSmul (vecDot e_r (matVecMul ρ (vecStar e_c))) e_r) e_c) (unitVecs m) := by
      apply Vec.map_ext
      intro e_r
      exact matSmul_outerProd_left _ _ _
    rw [hstep1, hstep2, hstep3,
        matSum_outerProd_left (fun e_r => vecSmul (vecDot e_r (matVecMul ρ (vecStar e_c))) e_r) e_c,
        unitVecs_reconstruct]
  have houter : Vec.map (fun e_c : Vec R n => outerProd (matVecMul ρ (vecStar e_c)) e_c) (unitVecs n) =
      Vec.map (fun e_c : Vec R n => outerProd (matVecMul ρ e_c) e_c) (unitVecs n) :=
    unitVecs_star_eq n (fun a b => outerProd (matVecMul ρ a) b)
  rw [hinner, houter, sum_outerProd_matVecMul ρ]

def canonicalMatrixUnitFrame (d : Nat) : LosslessFrame R d (d * d) where
  frame       := unitMatsRect d d
  dualFrame   := unitMatsRect d d
  reconstruct := fun ρ => by
    rw [Vec.zipWith_self]
    exact reconstruct_rect d d ρ

theorem canonical_frame_lossless (d : Nat) (ρ : Mat R d d) :
    synthesize (canonicalMatrixUnitFrame d) (analyze (canonicalMatrixUnitFrame d) ρ) = ρ :=
  machian_holonomy_lossless (canonicalMatrixUnitFrame d) ρ

/-! =========================================================================
    PART 4: THE INTERSUBJECTIVE OBSERVER TRANSITION GROUPOID
    ========================================================================= -/

structure ObserverTransition (R : Type) [HalfStarRing R] (d : Nat) where
  toFun     : Mat R d d → Mat R d d
  invFun    : Mat R d d → Mat R d d
  map_add   : ∀ A B, toFun (matAdd A B) = matAdd (toFun A) (toFun B)
  map_smul  : ∀ c A, toFun (matSmul c A) = matSmul c (toFun A)
  inv_add   : ∀ A B, invFun (matAdd A B) = matAdd (invFun A) (invFun B)
  inv_smul  : ∀ c A, invFun (matSmul c A) = matSmul c (invFun A)
  left_inv  : ∀ A, invFun (toFun A) = A
  right_inv : ∀ A, toFun (invFun A) = A

def idTransition (d : Nat) : ObserverTransition R d where
  toFun     := fun A => A
  invFun    := fun A => A
  map_add   := fun _ _ => rfl
  map_smul  := fun _ _ => rfl
  inv_add   := fun _ _ => rfl
  inv_smul  := fun _ _ => rfl
  left_inv  := fun _ => rfl
  right_inv := fun _ => rfl

def compTransition {d : Nat} (T₂ T₁ : ObserverTransition R d) : ObserverTransition R d where
  toFun     := fun A => T₂.toFun (T₁.toFun A)
  invFun    := fun A => T₁.invFun (T₂.invFun A)
  map_add   := fun A B => by rw [T₁.map_add, T₂.map_add]
  map_smul  := fun c A => by rw [T₁.map_smul, T₂.map_smul]
  inv_add   := fun A B => by rw [T₂.inv_add, T₁.inv_add]
  inv_smul  := fun c A => by rw [T₂.inv_smul, T₁.inv_smul]
  left_inv  := fun A => by rw [T₂.left_inv, T₁.left_inv]
  right_inv := fun A => by rw [T₁.right_inv, T₂.right_inv]

def invTransition {d : Nat} (T : ObserverTransition R d) : ObserverTransition R d where
  toFun     := T.invFun
  invFun    := T.toFun
  map_add   := T.inv_add
  map_smul  := T.inv_smul
  inv_add   := T.map_add
  inv_smul  := T.map_smul
  left_inv  := T.right_inv
  right_inv := T.left_inv

theorem transition_left_inv {d : Nat} (T : ObserverTransition R d) (ρ : Mat R d d) :
    (invTransition T).toFun (T.toFun ρ) = ρ :=
  T.left_inv ρ

theorem transition_right_inv {d : Nat} (T : ObserverTransition R d) (ρ : Mat R d d) :
    T.toFun ((invTransition T).toFun ρ) = ρ :=
  T.right_inv ρ

def IntersubjectiveCoherence {d : Nat} (T : ObserverTransition R d)
    (ρ_A ρ_B : Mat R d d) : Prop :=
  T.toFun ρ_A = ρ_B

theorem coherence_refl {d : Nat} (ρ : Mat R d d) :
    IntersubjectiveCoherence (idTransition d) ρ ρ := rfl

theorem coherence_symm {d : Nat} (T : ObserverTransition R d)
    (ρ_A ρ_B : Mat R d d) (h : IntersubjectiveCoherence T ρ_A ρ_B) :
    IntersubjectiveCoherence (invTransition T) ρ_B ρ_A := by
  change T.invFun ρ_B = ρ_A
  rw [← h, T.left_inv]

theorem coherence_trans {d : Nat} (T₁ T₂ : ObserverTransition R d)
    (ρ_A ρ_B ρ_C : Mat R d d)
    (h₁ : IntersubjectiveCoherence T₁ ρ_A ρ_B)
    (h₂ : IntersubjectiveCoherence T₂ ρ_B ρ_C) :
    IntersubjectiveCoherence (compTransition T₂ T₁) ρ_A ρ_C := by
  change T₂.toFun (T₁.toFun ρ_A) = ρ_C
  rw [h₁, h₂]

/-! =========================================================================
    PART 5: THE TENSOR WIRE THEOREM (ENTANGLEMENT WITHOUT COLLAPSE)
    ========================================================================= -/

private def vecApp2 {α : Type} : Vec α 2 → Vec α 2 → Vec α 4
  | .cons x0 (.cons x1 .nil), .cons y0 (.cons y1 .nil) =>
      .cons x0 (.cons x1 (.cons y0 (.cons y1 .nil)))

def kron2 (A B : Mat R 2 2) : Mat R 4 4 :=
  match A, B with
  | .cons (.cons a00 (.cons a01 .nil)) (.cons (.cons a10 (.cons a11 .nil)) .nil),
    .cons b0 (.cons b1 .nil) =>
      .cons (vecApp2 (vecSmul a00 b0) (vecSmul a01 b0))
        (.cons (vecApp2 (vecSmul a00 b1) (vecSmul a01 b1))
          (.cons (vecApp2 (vecSmul a10 b0) (vecSmul a11 b0))
            (.cons (vecApp2 (vecSmul a10 b1) (vecSmul a11 b1)) .nil)))

def bellVector : Vec R 4 :=
  .cons one (.cons zero (.cons zero (.cons one .nil)))

def bellDensityTensor : Mat R 4 4 :=
  outerProd bellVector (vecStar bellVector)

def tensorExpectation {d : Nat} (M ρ : Mat R d d) : R :=
  matTrace (matMul M ρ)

set_option maxHeartbeats 1600000 in
private theorem trace_mul_bell (m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33 : R) :
    matTrace (matMul
      (.cons (.cons m00 (.cons m01 (.cons m02 (.cons m03 .nil))))
        (.cons (.cons m10 (.cons m11 (.cons m12 (.cons m13 .nil))))
          (.cons (.cons m20 (.cons m21 (.cons m22 (.cons m23 .nil))))
            (.cons (.cons m30 (.cons m31 (.cons m32 (.cons m33 .nil)))) .nil))))
      bellDensityTensor) =
    add (add m00 m03) (add m30 m33) := by
  change add (add (mul m00 (mul one (star one)))
              (add (mul m01 (mul zero (star one)))
                (add (mul m02 (mul zero (star one)))
                  (add (mul m03 (mul one (star one))) zero))))
           (add (add (mul m10 (mul one (star zero)))
              (add (mul m11 (mul zero (star zero)))
                (add (mul m12 (mul zero (star zero)))
                  (add (mul m13 (mul one (star zero))) zero))))
             (add (add (mul m20 (mul one (star zero)))
              (add (mul m21 (mul zero (star zero)))
                (add (mul m22 (mul zero (star zero)))
                  (add (mul m23 (mul one (star zero))) zero))))
               (add (add (mul m30 (mul one (star one)))
              (add (mul m31 (mul zero (star one)))
                (add (mul m32 (mul zero (star one)))
                  (add (mul m33 (mul one (star one))) zero)))) zero))) =
       add (add m00 m03) (add m30 m33)
  repeat
    (first
      | rw [star_one]
      | rw [star_zero]
      | rw [mul_one]
      | rw [one_mul]
      | rw [mul_zero]
      | rw [zero_mul]
      | rw [add_zero]
      | rw [zero_add])

theorem bell_tensor_wire_identity (A B : Mat R 2 2) :
    tensorExpectation (kron2 A B) bellDensityTensor = matTrace (matMul A (matTranspose B)) := by
  cases A with | cons r0 r1 =>
  cases r0 with | cons a00 r0' =>
  cases r0' with | cons a01 r0'' =>
  cases r0''
  cases r1 with | cons r1' r1'' =>
  cases r1''
  cases r1' with | cons a10 r1''' =>
  cases r1''' with | cons a11 r1'''' =>
  cases r1''''
  cases B with | cons b0 b1 =>
  cases b0 with | cons b00 b0' =>
  cases b0' with | cons b01 b0'' =>
  cases b0''
  cases b1 with | cons b1' b1'' =>
  cases b1''
  cases b1' with | cons b10 b1''' =>
  cases b1''' with | cons b11 b1'''' =>
  cases b1''''
  change matTrace (matMul
    (.cons (.cons (mul a00 b00) (.cons (mul a00 b01) (.cons (mul a01 b00) (.cons (mul a01 b01) .nil))))
      (.cons (.cons (mul a00 b10) (.cons (mul a00 b11) (.cons (mul a01 b10) (.cons (mul a01 b11) .nil))))
        (.cons (.cons (mul a10 b00) (.cons (mul a10 b01) (.cons (mul a11 b00) (.cons (mul a11 b01) .nil))))
          (.cons (.cons (mul a10 b10) (.cons (mul a10 b11) (.cons (mul a11 b10) (.cons (mul a11 b11) .nil)))) .nil))))
    bellDensityTensor) = _
  rw [trace_mul_bell]
  change add (add (mul a00 b00) (mul a01 b01)) (add (mul a10 b10) (mul a11 b11)) =
         add (add (mul a00 b00) (add (mul a01 b01) zero))
             (add (add (mul a10 b10) (add (mul a11 b11) zero)) zero)
  repeat rw [add_zero]

end SharedRealityCore

/-! =========================================================================
    PART 6: CONSTRUCTIVE INSTANTIATION F₉ = 𝔽₃[i] & EXECUTABLE WITNESSES
    ========================================================================= -/

inductive F3 : Type where
  | z : F3
  | o : F3
  | t : F3
  deriving DecidableEq, Repr

namespace F3

def add : F3 → F3 → F3
  | .z, y => y
  | x, .z => x
  | .o, .o => .t
  | .o, .t => .z
  | .t, .o => .z
  | .t, .t => .o

def neg : F3 → F3
  | .z => .z
  | .o => .t
  | .t => .o

def mul : F3 → F3 → F3
  | .z, _ => .z
  | _, .z => .z
  | .o, y => y
  | x, .o => x
  | .t, .t => .o

end F3

structure F9 : Type where
  re : F3
  im : F3
  deriving DecidableEq, Repr

namespace F9

def zero : F9 := ⟨.z, .z⟩
def one  : F9 := ⟨.o, .z⟩
def imag : F9 := ⟨.z, .o⟩
def half : F9 := ⟨.t, .z⟩

def add (x y : F9) : F9 := ⟨F3.add x.re y.re, F3.add x.im y.im⟩
def neg (x : F9) : F9 := ⟨F3.neg x.re, F3.neg x.im⟩
def mul (x y : F9) : F9 :=
  ⟨F3.add (F3.mul x.re y.re) (F3.neg (F3.mul x.im y.im)),
   F3.add (F3.mul x.re y.im) (F3.mul x.im y.re)⟩
def star (x : F9) : F9 := ⟨x.re, F3.neg x.im⟩

theorem add_assoc (a b c : F9) : add (add a b) c = add a (add b c) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  have hr : F3.add (F3.add a1 b1) c1 = F3.add a1 (F3.add b1 c1) := by
    cases a1 <;> cases b1 <;> cases c1 <;> rfl
  have hi : F3.add (F3.add a2 b2) c2 = F3.add a2 (F3.add b2 c2) := by
    cases a2 <;> cases b2 <;> cases c2 <;> rfl
  dsimp only [add]; rw [hr, hi]

theorem add_comm (a b : F9) : add a b = add b a := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  have hr : F3.add a1 b1 = F3.add b1 a1 := by cases a1 <;> cases b1 <;> rfl
  have hi : F3.add a2 b2 = F3.add b2 a2 := by cases a2 <;> cases b2 <;> rfl
  dsimp only [add]; rw [hr, hi]

theorem zero_add (a : F9) : add zero a = a := by
  rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl

theorem neg_add_cancel (a : F9) : add (neg a) a = zero := by
  rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl

private theorem mul_assoc_z (a2 b1 b2 c1 c2 : F3) :
    mul (mul ⟨.z, a2⟩ ⟨b1, b2⟩) ⟨c1, c2⟩ = mul ⟨.z, a2⟩ (mul ⟨b1, b2⟩ ⟨c1, c2⟩) := by
  cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl

private theorem mul_assoc_o (a2 b1 b2 c1 c2 : F3) :
    mul (mul ⟨.o, a2⟩ ⟨b1, b2⟩) ⟨c1, c2⟩ = mul ⟨.o, a2⟩ (mul ⟨b1, b2⟩ ⟨c1, c2⟩) := by
  cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl

private theorem mul_assoc_t (a2 b1 b2 c1 c2 : F3) :
    mul (mul ⟨.t, a2⟩ ⟨b1, b2⟩) ⟨c1, c2⟩ = mul ⟨.t, a2⟩ (mul ⟨b1, b2⟩ ⟨c1, c2⟩) := by
  cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl

theorem mul_assoc (a b c : F9) : mul (mul a b) c = mul a (mul b c) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  cases a1 with
  | z => exact mul_assoc_z a2 b1 b2 c1 c2
  | o => exact mul_assoc_o a2 b1 b2 c1 c2
  | t => exact mul_assoc_t a2 b1 b2 c1 c2

theorem mul_comm (a b : F9) : mul a b = mul b a := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

theorem one_mul (a : F9) : mul one a = a := by
  rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl

private theorem left_distrib_z (a2 b1 b2 c1 c2 : F3) :
    mul ⟨.z, a2⟩ (add ⟨b1, b2⟩ ⟨c1, c2⟩) = add (mul ⟨.z, a2⟩ ⟨b1, b2⟩) (mul ⟨.z, a2⟩ ⟨c1, c2⟩) := by
  cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl

private theorem left_distrib_o (a2 b1 b2 c1 c2 : F3) :
    mul ⟨.o, a2⟩ (add ⟨b1, b2⟩ ⟨c1, c2⟩) = add (mul ⟨.o, a2⟩ ⟨b1, b2⟩) (mul ⟨.o, a2⟩ ⟨c1, c2⟩) := by
  cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl

private theorem left_distrib_t (a2 b1 b2 c1 c2 : F3) :
    mul ⟨.t, a2⟩ (add ⟨b1, b2⟩ ⟨c1, c2⟩) = add (mul ⟨.t, a2⟩ ⟨b1, b2⟩) (mul ⟨.t, a2⟩ ⟨c1, c2⟩) := by
  cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl

theorem left_distrib (a b c : F9) : mul a (add b c) = add (mul a b) (mul a c) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩; rcases c with ⟨c1, c2⟩
  cases a1 with
  | z => exact left_distrib_z a2 b1 b2 c1 c2
  | o => exact left_distrib_o a2 b1 b2 c1 c2
  | t => exact left_distrib_t a2 b1 b2 c1 c2

theorem star_add (a b : F9) : star (add a b) = add (star a) (star b) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

theorem star_mul (a b : F9) : star (mul a b) = mul (star b) (star a) := by
  rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

theorem star_star (a : F9) : star (star a) = a := by
  rcases a with ⟨a1, a2⟩; cases a1 <;> cases a2 <;> rfl

instance : HalfStarRing F9 where
  zero           := zero
  one            := one
  half           := half
  add            := add
  neg            := neg
  mul            := mul
  star           := star
  add_assoc      := add_assoc
  add_comm       := add_comm
  zero_add       := zero_add
  neg_add_cancel := neg_add_cancel
  mul_assoc      := mul_assoc
  mul_comm       := mul_comm
  one_mul        := one_mul
  left_distrib   := left_distrib
  two_mul_half   := rfl
  star_add       := star_add
  star_mul       := star_mul
  star_star      := star_star

end F9

section ConcreteWitnesses

def jKreinF9 : Mat F9 2 2 :=
  .cons (.cons F9.one (.cons F9.zero .nil))
    (.cons (.cons F9.zero (.cons (F9.neg F9.one) .nil)) .nil)

def sampleAF9 : Mat F9 2 2 :=
  .cons (.cons F9.one (.cons F9.imag .nil))
    (.cons (.cons F9.half (.cons (F9.add F9.one F9.imag) .nil)) .nil)

def sampleBF9 : Mat F9 2 2 :=
  .cons (.cons F9.imag (.cons F9.half .nil))
    (.cons (.cons F9.one (.cons F9.zero .nil)) .nil)

theorem f9_J_involutive : matMul jKreinF9 jKreinF9 = matOne 2 := rfl

theorem f9_etaWeld_roundtrip : etaWeld jKreinF9 (etaWeld jKreinF9 sampleAF9) = sampleAF9 := rfl

theorem f9_fp_add_ep : matAdd (fpPart jKreinF9 sampleAF9) (epPart jKreinF9 sampleAF9) = sampleAF9 := rfl

theorem f9_canonical_frame_lossless :
    synthesize (canonicalMatrixUnitFrame 2) (analyze (canonicalMatrixUnitFrame 2) sampleAF9) = sampleAF9 := rfl

theorem f9_bell_wire_witness :
    tensorExpectation (kron2 sampleAF9 sampleBF9) bellDensityTensor =
    matTrace (matMul sampleAF9 (matTranspose sampleBF9)) := rfl

end ConcreteWitnesses

/-! =========================================================================
    AXIOM AUDIT (ALL THEOREMS PROVED WITH ZERO AXIOM RELIANCE)
    ========================================================================= -/

#print axioms vecConsCongr
#print axioms vecAdd_assoc
#print axioms vecAdd_comm
#print axioms vecZero_add
#print axioms vecAdd_zero
#print axioms vecAdd_neg_cancel
#print axioms vecNeg_add_cancel
#print axioms vecSmul_add
#print axioms vecAdd_smul
#print axioms vecSmul_smul
#print axioms vecOne_smul
#print axioms vecZero_smul
#print axioms vecSmul_zero
#print axioms vecNeg_smul
#print axioms vecNeg_sub
#print axioms vecSub_eq_add_neg
#print axioms vecStar_vecZero
#print axioms vecSum_vecAdd
#print axioms vecSum_vecSmul
#print axioms vecSum_const_zero
#print axioms vecSum_map_const_zero
#print axioms vecSumVec_add
#print axioms vecSumVec_vecSmul
#print axioms vecSumVec_cons_map
#print axioms vecDot_comm
#print axioms vecZipWith_mul_add_left
#print axioms vecDot_vecAdd_left
#print axioms vecDot_vecAdd_right
#print axioms vecZipWith_mul_smul_left
#print axioms vecDot_vecSmul_left
#print axioms vecDot_vecSmul_right
#print axioms vecDot_vecZero_left
#print axioms vecDot_vecZero_right
#print axioms matAdd_assoc
#print axioms matAdd_comm
#print axioms matZero_add
#print axioms matAdd_zero
#print axioms matAdd_neg_cancel
#print axioms matNeg_add_cancel
#print axioms matSmul_add
#print axioms matAdd_smul
#print axioms matSmul_smul
#print axioms matOne_smul
#print axioms matZero_smul
#print axioms matSmul_zero
#print axioms matNeg_smul
#print axioms matNeg_sub
#print axioms matSub_eq_add_neg
#print axioms matNeg_eq_smul_neg_one
#print axioms matTranspose_zipWith_cons
#print axioms matTranspose_replicate_nil
#print axioms matTranspose_matTranspose
#print axioms matTranspose_succ
#print axioms vecZipWith_cons_dot
#print axioms matVecMul_matTranspose
#print axioms vecDot_linComb
#print axioms vecDot_matVecMul
#print axioms matTranspose_map_vecDot
#print axioms matTranspose_matMul
#print axioms matMul_assoc
#print axioms matAdd_zipWith_cons
#print axioms matTranspose_matAdd
#print axioms matSmul_zipWith_cons
#print axioms matTranspose_matSmul
#print axioms matVecMul_vecAdd
#print axioms matVecMul_vecSmul
#print axioms matVecMul_matAdd
#print axioms matVecMul_matSmul
#print axioms matMul_add
#print axioms matAdd_mul
#print axioms matSmul_mul
#print axioms matMul_smul
#print axioms matMul_sub
#print axioms matSub_mul
#print axioms matVecMul_unitVecs
#print axioms matTranspose_map_cons
#print axioms matTranspose_unitVecs
#print axioms matMul_one
#print axioms matOne_mul
#print axioms matSum_vecConcat
#print axioms matSum_flattenMat
#print axioms matSum_cons_map
#print axioms matAdd_outerProd_left
#print axioms matSmul_outerProd_left
#print axioms matSum_outerProd_left
#print axioms vecZipWith_cons_outerProd
#print axioms zipWith_cons_outerProd_eq
#print axioms matConjTranspose_outerProd
#print axioms matDiag_matMul_succ
#print axioms matVecMul_nil
#print axioms matVecMul_cons
#print axioms matTrace_matMul_outerProd
#print axioms unitVecs_star_eq
#print axioms unitVecs_reconstruct
#print axioms superop_map_zero
#print axioms mem_sharedReality_iff
#print axioms mem_intersubjectiveConsensus_iff
#print axioms etaWeld_involutive
#print axioms vecAdd_vecSmul_half_self
#print axioms matAdd_matSmul_half_self
#print axioms fp_add_ep
#print axioms etaWeld_fpPart
#print axioms fpPart_comm_J
#print axioms epPart_anticomm_J
#print axioms machian_holonomy_lossless
#print axioms matSum_zero_rows
#print axioms sum_outerProd_matVecMul
#print axioms reconstruct_rect
#print axioms canonical_frame_lossless
#print axioms transition_left_inv
#print axioms transition_right_inv
#print axioms coherence_refl
#print axioms coherence_symm
#print axioms coherence_trans
#print axioms trace_mul_bell
#print axioms bell_tensor_wire_identity
#print axioms f9_J_involutive
#print axioms f9_etaWeld_roundtrip
#print axioms f9_fp_add_ep
#print axioms f9_canonical_frame_lossless
#print axioms f9_bell_wire_witness

end AlgebraicSuperoperatorSharedReality
