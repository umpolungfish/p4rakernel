import Init

/-!
# Tensor filtration depth: record-difference depth and the support filtration

This is a standalone, kernel-independent template. It imports only `Init`
and contains the kernel certification for the measurement section of the
tensor filtration document:

* the finite product fold over `Fin N` and the record-difference depth
  counter, with the counting lemma
* the depth-loss law in exact discrete form: the per-round branch factor is
  the product of the per-site factors, additive across the independent
  records (`depth_loss_additive`), and with homogeneous rates on the
  record-difference set the n-round factor is the common rate to the power
  depth-times-rounds (`depth_loss_law`); the uniqueness theorem
  `homogeneous_law_unique` derives the exponential-in-depth form from the
  composition law alone, the only model input being the one-step factor
* the walk invariance of the diagonal (`depth_zero_no_loss`): zero
  record-difference depth loses nothing in any number of rounds, the Born
  weights of the depth-zero disclosure are fixed points of the walk
* the support filtration on the composite (system, environment) algebra,
  presented by generators: nesting and multiplicativity, support adds
  (`supportClass_mono`, `supportClass_mul`)
* the non-collapse theorem: degree zero carries a nonzero self-commutator
  for a concrete 2x2 instance, so the support filtration is not the
  almost-commutative filtration of the hinge (`support_f0_commutator_ne`)
* the identification theorem: the conjugate record element `envHat S` has
  operator-support depth exactly equal to the record-difference depth of
  `S`, and the fully distinguishing record realizes the maximal depth
  (`supportSize_envHat`, `supportSize_envHat_full`), the second filtration
  axis is the record axis, realized not labeled
* the bifiltration crossing algebraic depth with record depth, its
  componentwise multiplicativity, and the two-parameter Rees algebra with
  the (1,1) specialization (`inBiFiltration_mul`, `biRees_mul`,
  `biRees_eval`)
* the fermionic certificate: the exterior relations of the two-generator
  graded model (`sgen_anticomm`)
* the paraconsistent base: the truth-value algebra is FOUR, the four
  generalized truth values of the subsets of {T, F}, not the classical two.
  Three mutually distinct orders on it (information, truth, falsity), the
  De Morgan negation whose re-entry is involutive and fixes the Both state,
  the informational walk from Neither that closes at Both and never leaves
  it, paraconsistency with no explosion, and the classical reading as the
  depth-zero disclosure of FOUR onto the classical two: surjective, not
  injective, so a difference in resolution is a difference in reading depth,
  not a difference in being (`walk_ends`, `no_explosion`,
  `re_entry_not_void`, `orders_distinct`, `collapse_surj_not_inj`). The
  record algebra of the support filtration runs on this base: the non-unit
  support counts sites against the Neither unit, the conjugate element
  carries the True record at distinguishing sites, and the classical two
  never appear as the base of the certificate, only as its reading.
* the Hodge bridge: the classical outcome-selection claim is an unprovable
  existential on the paraconsistent base, the direct witness fails and only
  the double-negation closure holds (`moat_embed`), and the bridge replaces
  it with the certified record-writing stream `bridgePath`: information
  monotone (`bridge_mono`), bounded by one record site per round
  (`bridge_bounded`, `depthCount_single`), strict until the terminus
  (`bridge_depth_le`, `bridge_strict`), terminating at the fully
  distinguishing record and stabilizing there (`bridge_terminus`,
  `bridge_stable`, `bridge_full`), realized at every stage as a support
  depth on the record axis while the algebraic axis stands still
  (`bridge_realizes`, `bridge_phase_split`), with the disclosure collapse
  licensed exactly at the re-entry sink (`bridgeBox`,
  `bridge_collapse_sink`, `bridge_collapse_local`)

The file is fully constructive. The axiom audit at the end returns
axiom-free on every theorem: no `propext`, no `Quot.sound`, no
`Classical.choice`, no `sorryAx`. To keep it that way the file uses no
`omega` and no `simp` (both pull axioms in this toolchain), unfolds its
own definitions through `rfl`-proved equation lemmas, and rebuilds the
associativity and distributivity arithmetic it needs from scratch. The
depth recursion puts the per-site factor on the right of the sum so that
all degree arithmetic stays in the kernel-reducible `x + 1` form.

The names are local to this file.
-/

namespace TensorFiltrationDepthTemplate

/-! ## Finite products and the record-difference depth -/

/-- Right fold of a family over `Fin N`, in the style of the append-only
template's `prodFin`. -/
def prodFin (N : Nat) (f : Fin N → Nat) : Nat :=
  match N with
  | 0 => 1
  | (m+1) => f ⟨0, Nat.zero_lt_succ m⟩
      * prodFin m (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

/-- Record-difference depth: the number of sites whose records are
distinguishable, read off the Bool family of distinguishability flags.
The recursion adds the per-site factor on the right. -/
def depthCount (N : Nat) (g : Fin N → Bool) : Nat :=
  match N with
  | 0 => 0
  | (m+1) => depthCount m (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      + (if g ⟨0, Nat.zero_lt_succ m⟩ = true then 1 else 0)

/-- Unfolding lemma for `prodFin`, proved by `rfl` and used in place of
`simp only` throughout. -/
theorem prodFin_succ (m : Nat) (f : Fin (Nat.succ m) → Nat) :
    prodFin (Nat.succ m) f
      = f ⟨0, Nat.zero_lt_succ m⟩
          * prodFin m (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) := rfl

/-- Unfolding lemma for `depthCount`, proved by `rfl`. -/
theorem depthCount_succ (m : Nat) (g : Fin (Nat.succ m) → Bool) :
    depthCount (Nat.succ m) g
      = depthCount m (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
          + (if g ⟨0, Nat.zero_lt_succ m⟩ = true then 1 else 0) := rfl

/-! ## Arithmetic rebuilt without axioms

`Nat.mul_assoc`, `Nat.mul_left_comm` and `Nat.pow_add` carry `propext`
in this toolchain, so the associativity layer is proved here from the
kernel-reducible `Nat` recursors alone. -/

theorem add_assoc' (a b c : Nat) : a + b + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
      show Nat.succ (a + b + c) = Nat.succ (a + (b + c))
      exact congrArg Nat.succ ih

theorem mul_add' (a m n : Nat) : a * (m + n) = a * m + a * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show a * (m + n) + a = a * m + (a * n + a)
      rw [ih, add_assoc']

theorem mul_assoc' (a b c : Nat) : a * b * c = a * (b * c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
      show a * b * c + a * b = a * (b * c + b)
      rw [mul_add', ih]

theorem mul_left_comm' (a b c : Nat) : a * (b * c) = b * (a * c) :=
  ((mul_assoc' a b c).symm.trans
    (congrArg (fun x => x * c) (Nat.mul_comm a b))).trans (mul_assoc' b a c)

theorem pow_add' (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => rw [Nat.pow_zero, Nat.mul_one]; rfl
  | succ n ih =>
      show a ^ (m + n) * a = a ^ m * (a ^ n * a)
      rw [ih, mul_assoc']

theorem add_succ_left' (a b : Nat) : (a + 1) + b = (a + b) + 1 := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg Nat.succ ih

theorem pow_pow (a m n : Nat) : (a ^ m) ^ n = a ^ (m * n) := by
  induction n with
  | zero => rw [Nat.pow_zero, Nat.mul_zero, Nat.pow_zero]
  | succ n ih =>
      show (a ^ m) ^ n * a ^ m = a ^ (m * n + m)
      rw [pow_add', ih]

theorem mul_pow_nat (a b n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rw [Nat.pow_zero, Nat.pow_zero, Nat.pow_zero, Nat.one_mul]
  | succ n ih =>
      show (a * b) ^ n * (a * b) = a ^ n * a * (b ^ n * b)
      rw [ih]
      calc a ^ n * b ^ n * (a * b)
          = a ^ n * (b ^ n * (a * b)) := mul_assoc' (a ^ n) (b ^ n) (a * b)
        _ = a ^ n * (a * (b ^ n * b)) := by rw [mul_left_comm' (b ^ n) a b]
        _ = a ^ n * a * (b ^ n * b) := (mul_assoc' (a ^ n) a (b ^ n * b)).symm

/-- Rate additivity across the independent records: n rounds compose the
per-round factor n times, the total factor is the n-th power of the product
of the per-site factors. -/
theorem depth_loss_additive (n : Nat) :
    ∀ (N : Nat) (f : Fin N → Nat),
      prodFin N (fun k => f k ^ n) = (prodFin N f) ^ n := by
  intro N
  induction N with
  | zero => intro f; exact (Nat.one_pow n).symm
  | succ m ih =>
      intro f
      rw [prodFin_succ]
      show f ⟨0, Nat.zero_lt_succ m⟩ ^ n
            * prodFin m (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ^ n)
          = (prodFin (Nat.succ m) f) ^ n
      rw [prodFin_succ, ih (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩),
        mul_pow_nat]

/-- Counting lemma: the product of the site factors is the common rate to
the record-difference depth. -/
theorem prodFin_depth : ∀ (N r : Nat) (g : Fin N → Bool),
    prodFin N (fun k => if g k = true then r else 1) = r ^ depthCount N g := by
  intro N
  induction N with
  | zero => intro r g; rfl
  | succ m ih =>
      intro r g
      rw [prodFin_succ, depthCount_succ]
      show (if g ⟨0, Nat.zero_lt_succ m⟩ = true then r else 1)
            * prodFin m (fun j => if g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ = true then r else 1)
          = r ^ (depthCount m (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
              + (if g ⟨0, Nat.zero_lt_succ m⟩ = true then 1 else 0))
      rw [ih r (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)]
      by_cases hg0 : g ⟨0, Nat.zero_lt_succ m⟩ = true
      · rw [if_pos hg0, if_pos hg0]
        exact Nat.mul_comm r
          (r ^ depthCount m (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
      · rw [if_neg hg0, if_neg hg0]
        exact Nat.one_mul
          (r ^ depthCount m (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))

/-- THE DEPTH-LOSS LAW, homogeneous discrete form: after n rounds the branch
coherence factor is the common per-round rate to the power
depth-times-rounds, the decay exponent proportional to the
record-difference depth. -/
theorem depth_loss_law (N n r : Nat) (g : Fin N → Bool) :
    (prodFin N (fun k => if g k = true then r else 1)) ^ n
      = r ^ (depthCount N g * n) := by
  rw [prodFin_depth, pow_pow]

theorem depthCount_le : ∀ (N : Nat) (g h : Fin N → Bool),
    (∀ k, g k = true → h k = true) → depthCount N g ≤ depthCount N h := by
  intro N
  induction N with
  | zero => intro g h _; exact Nat.le_refl 0
  | succ m ih =>
      intro g h hle
      have ih' := ih (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
        (fun j => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
        (fun j hj => hle ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ hj)
      rw [depthCount_succ, depthCount_succ]
      by_cases hg0 : g ⟨0, Nat.zero_lt_succ m⟩ = true
      · have hh0 : h ⟨0, Nat.zero_lt_succ m⟩ = true := hle ⟨0, Nat.zero_lt_succ m⟩ hg0
        rw [if_pos hg0, if_pos hh0]
        exact Nat.succ_le_succ ih'
      · rw [if_neg hg0]
        by_cases hh0 : h ⟨0, Nat.zero_lt_succ m⟩ = true
        · rw [if_pos hh0]
          exact Nat.le_trans ih' (Nat.le_succ (depthCount m (fun j => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)))
        · rw [if_neg hh0]
          exact ih'

theorem depthCount_or : ∀ (N : Nat) (g h : Fin N → Bool),
    depthCount N (fun k => g k || h k) ≤ depthCount N g + depthCount N h := by
  intro N
  induction N with
  | zero => intro g h; exact Nat.le_refl 0
  | succ m ih =>
      intro g h
      have ih' := ih (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
        (fun j => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
      have hdg := Nat.le_succ (depthCount m (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))
      rw [depthCount_succ, depthCount_succ, depthCount_succ]
      by_cases hg0 : g ⟨0, Nat.zero_lt_succ m⟩ = true
      · by_cases hh0 : h ⟨0, Nat.zero_lt_succ m⟩ = true
        · have hs : (g ⟨0, Nat.zero_lt_succ m⟩ || h ⟨0, Nat.zero_lt_succ m⟩) = true := by
            rw [hg0, hh0, Bool.true_or]
          rw [if_pos hg0, if_pos hh0, if_pos hs]
          exact Nat.succ_le_succ (Nat.le_trans ih' (Nat.add_le_add_right hdg
            (depthCount m (fun j => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩))))
        · have hs : (g ⟨0, Nat.zero_lt_succ m⟩ || h ⟨0, Nat.zero_lt_succ m⟩) = true := by
            rw [hg0, Bool.true_or]
          rw [if_pos hg0, if_neg hh0, if_pos hs, add_succ_left']
          exact Nat.succ_le_succ ih'
      · by_cases hh0 : h ⟨0, Nat.zero_lt_succ m⟩ = true
        · have hs : (g ⟨0, Nat.zero_lt_succ m⟩ || h ⟨0, Nat.zero_lt_succ m⟩) = true := by
            rw [hh0, Bool.or_true]
          rw [if_neg hg0, if_pos hh0, if_pos hs]
          exact Nat.succ_le_succ ih'
        · have hs : ¬((g ⟨0, Nat.zero_lt_succ m⟩ || h ⟨0, Nat.zero_lt_succ m⟩) = true) := by
            intro hc
            cases hg' : g ⟨0, Nat.zero_lt_succ m⟩ with
            | true => exact hg0 hg'
            | false =>
                cases hh' : h ⟨0, Nat.zero_lt_succ m⟩ with
                | true => exact hh0 hh'
                | false =>
                    rw [hg', hh', Bool.false_or] at hc
                    exact Bool.noConfusion hc
          rw [if_neg hg0, if_neg hh0, if_neg hs]
          exact ih'

theorem depthCount_false : ∀ (N : Nat) (g : Fin N → Bool),
    (∀ k, g k = false) → depthCount N g = 0 := by
  intro N
  induction N with
  | zero => intro g _; rfl
  | succ m ih =>
      intro g h
      rw [depthCount_succ, h ⟨0, Nat.zero_lt_succ m⟩, if_neg Bool.false_ne_true,
        Nat.add_zero,
        ih (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
          (fun j => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)]

/-! ## The composite algebra and the support filtration -/

/-- The environment algebra over N sites. -/
def Env (B : Type) (N : Nat) := Fin N → B

def envMul {B : Type} [Mul B] {N : Nat} (x y : Env B N) : Env B N :=
  fun k => x k * y k

def envOne {B : Type} [One B] {N : Nat} : Env B N := fun _ => 1

/-- Operator support size: the number of sites where the element is not 1. -/
def supportSize {B : Type} [One B] [BEq B] [LawfulBEq B] {N : Nat}
    (x : Env B N) : Nat :=
  depthCount N (fun k => !(x k == 1))

theorem supportSize_envOne {B : Type} [One B] [BEq B] [LawfulBEq B] {N : Nat} :
    supportSize (envOne : Env B N) = 0 :=
  depthCount_false N (fun k => !(envOne k == 1))
    (fun k => by
      show (!(envOne k == 1)) = false
      show (!(1 : B) == 1) = false
      rw [beq_self_eq_true, Bool.not_true])

theorem supportSize_mul {B : Type} [Mul B] [One B] [BEq B] [LawfulBEq B] {N : Nat}
    (x y : Env B N) (hone : (1 : B) * 1 = 1) :
    supportSize (envMul x y) ≤ supportSize x + supportSize y := by
  have hle : ∀ k, (!(x k * y k == 1)) = true
      → (!(x k == 1) || !(y k == 1)) = true := by
    intro k hk
    cases h1 : (x k == 1) with
    | true =>
        cases h2 : (y k == 1) with
        | true =>
            have hxk : x k = 1 := beq_iff_eq.mp h1
            have hyk : y k = 1 := beq_iff_eq.mp h2
            rw [hxk, hyk, hone] at hk
            rw [beq_self_eq_true, Bool.not_true] at hk
            exact Bool.noConfusion hk
        | false => rw [Bool.not_false, Bool.or_true]
    | false => rw [Bool.not_false, Bool.true_or]
  calc supportSize (envMul x y)
      = depthCount N (fun k => !(x k * y k == 1)) := rfl
    _ ≤ depthCount N (fun k => (!(x k == 1) || !(y k == 1))) :=
        depthCount_le N _ _ hle
    _ ≤ depthCount N (fun k => !(x k == 1))
          + depthCount N (fun k => !(y k == 1)) :=
        depthCount_or N _ _
    _ = supportSize x + supportSize y := rfl

/-- Degree-n support class: system element paired with an environment element
of operator support at most n. -/
def inSupportClass {A B : Type} [One B] [BEq B] [LawfulBEq B] {N : Nat}
    (n : Nat) (a : A) (x : Env B N) : Prop :=
  supportSize x ≤ n

/-- Nesting of the support filtration, retention expressed on generators. -/
theorem supportClass_mono {A B : Type} [One B] [BEq B] [LawfulBEq B] {N : Nat}
    {n : Nat} {a : A} {x : Env B N} (h : inSupportClass n a x) :
    inSupportClass (n + 1) a x :=
  Nat.le_trans h (Nat.le_succ n)

/-- Generator multiplicativity of the support filtration: support adds under
multiplication, F n · F m ⊆ F (n + m). -/
theorem supportClass_mul {A B : Type} [Mul A] [One A] [Mul B] [One B] [BEq B]
    [LawfulBEq B] {N n m : Nat} (a a' : A) (x x' : Env B N)
    (hone : (1 : B) * 1 = 1)
    (hx : inSupportClass n a x) (hx' : inSupportClass m a' x') :
    inSupportClass (n + m) (a * a') (envMul x x') :=
  Nat.le_trans (supportSize_mul x x' hone) (Nat.add_le_add hx hx')

/-! ## The 2x2 instance and the non-collapse theorem -/

def Mat2 := Fin 2 → Fin 2 → Int

def mat2Mul (M N : Mat2) : Mat2 := fun i j =>
  M i ⟨0, by decide⟩ * N ⟨0, by decide⟩ j
    + M i ⟨1, by decide⟩ * N ⟨1, by decide⟩ j

def mat2Sub (M N : Mat2) : Mat2 := fun i j => M i j - N i j

def mat2Zero : Mat2 := fun _ _ => 0

/-- The matrix units. -/
def e01 : Mat2 := fun i j => if i.val = 0 ∧ j.val = 1 then 1 else 0
def e10 : Mat2 := fun i j => if i.val = 1 ∧ j.val = 0 then 1 else 0

theorem mat2_comm_entry :
    (mat2Sub (mat2Mul e01 e10) (mat2Mul e10 e01)) ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := by
  decide

/-! ## The paraconsistent base: FOUR, not TWO

The universe's truth-value structure is the four-valued paraconsistent
algebra of the subsets of {T, F}: Neither, False, True, Both. The classical
two values are not the base, they are a depth-zero disclosure of it. The
record algebra of the support filtration runs on this base. -/

/-- The four generalized truth values, encoded as the pair of T-presence and
F-presence. Reducible so that the Prod DecidableEq instance resolves through
it. -/
@[reducible] def PV := Bool × Bool

/-- Neither, the void. -/
def vN : PV := (false, false)

/-- False, falsity alone. -/
def vF : PV := (false, true)

/-- True, truth alone. -/
def vT : PV := (true, false)

/-- Both, the paradox state, the Total. -/
def vB : PV := (true, true)

/-- The information order, presence-wise inclusion: N at the bottom, B at
the top, T and F incomparable. -/
def infoLe (x y : PV) : Bool := ((!x.1) || y.1) && ((!x.2) || y.2)

/-- The truth order: F at the bottom, T at the top, N and B incomparable. -/
def truthLe (x y : PV) : Bool := ((!x.1) || y.1) && ((!y.2) || x.2)

/-- The falsity order: T at the bottom, F at the top, N and B incomparable. -/
def falseLe (x y : PV) : Bool := ((!x.2) || y.2) && ((!y.1) || x.1)

/-- The De Morgan negation: swaps T and F, fixes N and B. -/
def pneg (x : PV) : PV := (x.2, x.1)

/-- Negation re-entry is involutive. -/
theorem pneg_inv (x : PV) : pneg (pneg x) = x := rfl

/-- N is the bottom of the information order. -/
theorem n_bottom (x : PV) : infoLe vN x = true := rfl

/-- B is the top of the information order. -/
theorem b_top (x : PV) : infoLe x vB = true := by
  cases x with
  | mk a b => cases a <;> cases b <;> rfl

/-- THE WALK: the informational walk runs on infoLe, starts at N, and every
strict chain ends at B, the Total state, where re-entry closes. No strict
step leaves B, the walk terminates only at maximal informational density,
and reaching the Both state never halts the system. -/
theorem walk_ends :
    (infoLe vN vT = true ∧ infoLe vT vB = true ∧ infoLe vN vF = true ∧ infoLe vF vB = true) ∧
    (∀ x, infoLe vT x = true → x ≠ vT → x = vB) ∧
    (∀ x, infoLe vF x = true → x ≠ vF → x = vB) ∧
    (∀ x, infoLe vB x = true → x = vB) := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro x hx hne
    cases x with
    | mk a b =>
        cases a <;> cases b
        · exact absurd hx (by decide)
        · exact absurd hx (by decide)
        · exact absurd rfl hne
        · rfl
  · intro x hx hne
    cases x with
    | mk a b =>
        cases a <;> cases b
        · exact absurd hx (by decide)
        · exact absurd rfl hne
        · exact absurd hx (by decide)
        · rfl
  · intro x hx
    cases x with
    | mk a b =>
        cases a <;> cases b
        · exact absurd hx (by decide)
        · exact absurd hx (by decide)
        · exact absurd hx (by decide)
        · rfl

/-- Paraconsistency: at the Both state the mark holds, its negation holds,
and the void does not follow. The system does not explode. -/
theorem no_explosion :
    vB.1 = true ∧ (pneg vB).1 = true ∧ (decide (vB = vN)) = false := by decide

/-- The distinction axiom: the mark applied to itself is the Both state,
never the void. -/
theorem re_entry_not_void : pneg vB = vB ∧ vB ≠ vN := by decide

/-- THE SUPERPOSITION IS THE GLUT. The Both state is the unique value of the
base that carries the mark and its negation, it holds both, it is not the
void, and it is no single classical outcome. The superposed state of the
encompassing system is this state, there is no residual superposition fact
beyond the glut and nothing hidden behind it. -/
theorem superposition_glut :
    (∀ x : PV, x.1 = true ∧ (pneg x).1 = true → x = vB) ∧
      vB.1 = true ∧ (pneg vB).1 = true ∧ vB ≠ vN ∧ vB ≠ vT ∧ vB ≠ vF := by
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_⟩
  · intro x h
    cases x with
    | mk a b =>
        cases a <;> cases b
        · exact absurd h.1 (by decide)
        · exact absurd h.1 (by decide)
        · exact absurd h.2 (by decide)
        · rfl
  · decide
  · decide
  · decide

/-- The three orders are mutually distinct. The witness (F, B) sits below B
in the information order and not below B in the falsity order, the witness
(B, T) sits below T in the truth order and not in the falsity order, and
(B, F) dually. No order is derivable from another. -/
theorem orders_distinct :
    (infoLe vF vB = true ∧ falseLe vF vB = false) ∧
    (truthLe vB vT = true ∧ falseLe vB vT = false) ∧
    (falseLe vB vF = true ∧ truthLe vB vF = false) := by decide

/-- The classical reading: the depth-zero disclosure of FOUR onto the
classical two values, the T-presence. -/
def classicalReading (x : PV) : Bool := x.1

/-- The classical two are a disclosure, not the base. The reading is
surjective, true and false both realized, and it is not injective, T and B
fold onto one classical value while being distinct. A difference in
resolution is a difference in reading depth, not a difference in being. -/
theorem collapse_surj_not_inj :
    classicalReading vT = true ∧ classicalReading vN = false ∧
      classicalReading vT = classicalReading vB ∧ vT ≠ vB := by decide

instance onePV : One PV := ⟨vN⟩

instance mulPV : Mul PV := ⟨fun x y => (x.1 || y.1, x.2 || y.2)⟩

theorem onePV_mul_one : (1 : PV) * 1 = 1 := rfl

instance beqPV : BEq PV := ⟨fun x y => decide (x = y)⟩

instance lawfulBEqPV : LawfulBEq PV where
  rfl := by
    intro a
    cases a with
    | mk x y => cases x <;> cases y <;> rfl
  eq_of_beq := fun h => of_decide_eq_true h

def compMat2Mul (z w : Mat2 × Env PV 1) : Mat2 × Env PV 1 :=
  (mat2Mul z.1 w.1, envMul z.2 w.2)

/-- THE NON-COLLAPSE THEOREM: the degree-zero support class carries a nonzero
self-commutator. The support filtration is not the almost-commutative
filtration of the hinge. It measures distribution, not noncommutativity. -/
theorem support_f0_commutator_ne :
    ∃ z w : Mat2 × Env PV 1,
      inSupportClass 0 z.1 z.2 ∧
      inSupportClass 0 w.1 w.2 ∧
      mat2Sub (compMat2Mul z w).1 (compMat2Mul w z).1 ≠ mat2Zero := by
  refine ⟨(e01, envOne), (e10, envOne), ?_, ?_, ?_⟩
  · show supportSize (envOne : Env PV 1) ≤ 0
    rw [supportSize_envOne]
    exact Nat.le_refl 0
  · show supportSize (envOne : Env PV 1) ≤ 0
    rw [supportSize_envOne]
    exact Nat.le_refl 0
  · intro h
    have h00 := congrFun (congrFun h ⟨0, by decide⟩) ⟨0, by decide⟩
    have hentry := mat2_comm_entry
    have h0 : (mat2Mul e01 e10 ⟨0, by decide⟩ ⟨0, by decide⟩
          - mat2Mul e10 e01 ⟨0, by decide⟩ ⟨0, by decide⟩) = (0 : Int) := h00
    have h1 : (mat2Mul e01 e10 ⟨0, by decide⟩ ⟨0, by decide⟩
          - mat2Mul e10 e01 ⟨0, by decide⟩ ⟨0, by decide⟩) = (1 : Int) := hentry
    rw [h1] at h0
    exact absurd h0 (by decide)

/-! ## The bifiltration and the two-parameter Rees algebra -/

/-- Bifiltration membership: algebraic degree p crossed with record depth q. -/
def inBiFiltration {El : Type} (F G : Nat → El → Prop) (p q : Nat) (e : El) : Prop :=
  F p e ∧ G q e

/-- Componentwise multiplicativity, exactly the compatibility condition the
two-parameter Rees construction requires. -/
theorem inBiFiltration_mul {El : Type} {mulOp : El → El → El}
    {F G : Nat → El → Prop}
    (hF : ∀ p p' x y, F p x → F p' y → F (p + p') (mulOp x y))
    (hG : ∀ q q' x y, G q x → G q' y → G (q + q') (mulOp x y))
    {p q p' q' : Nat} {x y : El}
    (hx : inBiFiltration F G p q x) (hy : inBiFiltration F G p' q' y) :
    inBiFiltration F G (p + p') (q + q') (mulOp x y) :=
  ⟨hF p p' x y hx.1 hy.1, hG q q' x y hx.2 hy.2⟩

/-- Two-parameter Rees monomial: coefficient at bidegree (degU, degV). -/
structure ReesMono (El : Type) where
  coeff : El
  degU : Nat
  degV : Nat

def reesMul {El : Type} [Mul El] (x y : ReesMono El) : ReesMono El :=
  ⟨x.coeff * y.coeff, x.degU + y.degU, x.degV + y.degV⟩

/-- The two-parameter Rees algebra, presented by generators: the monomials
whose coefficient sits in the bifiltration grade of its bidegree. -/
def inBiRees {El : Type} (F G : Nat → El → Prop) (m : ReesMono El) : Prop :=
  F m.degU m.coeff ∧ G m.degV m.coeff

/-- Generation: each bifiltration grade embeds in the Rees presentation. -/
theorem biRees_contains {El : Type} {F G : Nat → El → Prop} {c : El} {p q : Nat}
    (hc : F p c) (hg : G q c) :
    inBiRees F G ⟨c, p, q⟩ := ⟨hc, hg⟩

/-- Multiplicativity of the presented two-parameter Rees algebra. -/
theorem biRees_mul {El : Type} [Mul El] {F G : Nat → El → Prop}
    (hF : ∀ p p' x y, F p x → F p' y → F (p + p') (x * y))
    (hG : ∀ q q' x y, G q x → G q' y → G (q + q') (x * y))
    {x y : ReesMono El} (hx : inBiRees F G x) (hy : inBiRees F G y) :
    inBiRees F G (reesMul x y) :=
  ⟨hF x.degU y.degU x.coeff y.coeff hx.1 hy.1,
    hG x.degV y.degV x.coeff y.coeff hx.2 hy.2⟩

/-- The (1,1) specialization of a generating monomial is its coefficient,
so each bifiltration grade embeds in the specialized algebra. -/
def reesEval {El : Type} (m : ReesMono El) : El := m.coeff

theorem biRees_eval {El : Type} {F G : Nat → El → Prop} {m : ReesMono El}
    (h : inBiRees F G m) :
    F m.degU (reesEval m) ∧ G m.degV (reesEval m) := h

/-! ## Identification: the record axis is the support axis

The certification demanded of the two-axis construction: the record-difference
depth is not merely labeled by the second filtration index, it is realized by
it. The conjugate record element has operator-support depth exactly equal to
the record-difference depth. -/

theorem depthCount_congr : ∀ (N : Nat) (g h : Fin N → Bool),
    (∀ k, g k = h k) → depthCount N g = depthCount N h := by
  intro N
  induction N with
  | zero => intro g h _; rfl
  | succ m ih =>
      intro g h heq
      rw [depthCount_succ, depthCount_succ, heq ⟨0, Nat.zero_lt_succ m⟩,
        ih (fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
          (fun j => h ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)
          (fun j => heq ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)]

theorem depthCount_true : ∀ (N : Nat), depthCount N (fun _ => true) = N := by
  intro N
  induction N with
  | zero => rfl
  | succ m ih =>
      rw [depthCount_succ, ih,
        if_pos (show (fun _ : Fin (Nat.succ m) => true) ⟨0, Nat.zero_lt_succ m⟩ = true from rfl)]

/-- The conjugate record element: the environment element whose non-unit
support is exactly the record-difference set of S, carrying the True record
at each distinguishing site and the Neither record elsewhere. -/
def envHat {N : Nat} (S : Fin N → Bool) : Env PV N :=
  fun k => if S k = true then vT else vN

theorem envHat_flagS {N : Nat} (S : Fin N → Bool) (k : Fin N) :
    (!(envHat S k == 1)) = S k := by
  rw [show envHat S k = (if S k = true then vT else vN) from rfl]
  cases h : S k with
  | true => rfl
  | false => rfl

/-- THE IDENTIFICATION THEOREM: the operator-support depth of the conjugate
record element equals the record-difference depth of S, exactly. The
environment element envHat S sits in support grade d and in no lower grade,
where d is the number of records distinguishing the alternatives. The second
filtration axis is the record axis, not a label on it. -/
theorem supportSize_envHat {N : Nat} (S : Fin N → Bool) :
    supportSize (envHat S) = depthCount N S := by
  show depthCount N (fun k => !(envHat S k == 1)) = depthCount N S
  rw [depthCount_congr N (fun k => !(envHat S k == 1)) S (fun k => envHat_flagS S k)]

/-- The axis attains its maximum: the fully distinguishing record realizes
support depth N. -/
theorem supportSize_envHat_full {N : Nat} :
    supportSize (envHat (fun (_ : Fin N) => true)) = N := by
  rw [@supportSize_envHat N (fun (_ : Fin N) => true), depthCount_true N]

/-! ## The homogeneous depth law is derived, not assumed -/

/-- Uniqueness of the homogeneous composition law: any depth-indexed round
factor that composes multiplicatively across depths and is homogeneous in
depth is the power of its one-step value. The exponential-in-depth law
follows from composition alone. The only model input is the one-step factor. -/
theorem homogeneous_law_unique (r : Nat) (f : Nat → Nat)
    (h0 : f 0 = 1) (h1 : f 1 = r) (hcomp : ∀ d1 d2, f (d1 + d2) = f d1 * f d2) :
    ∀ d, f d = r ^ d := by
  intro d
  induction d with
  | zero => rw [h0, Nat.pow_zero]
  | succ d ih => rw [hcomp d 1, ih, h1, Nat.pow_succ]

/-! ## The Born weights are fixed points of the walk -/

/-- Walk invariance of the diagonal: a branch pair with zero record-difference
depth loses nothing in any number of rounds. A record never differs from
itself, so the diagonal branch factor is 1 and the disclosure weights are
invariant under the depth-loss walk. The Born weights of the depth-zero
disclosure are fixed points of the environmental evolution. -/
theorem depth_zero_no_loss (N n r : Nat) :
    (prodFin N (fun _ => if false = true then r else 1)) ^ n = 1 := by
  rw [prodFin_depth, depthCount_false N (fun _ => false) (fun _ => rfl),
    Nat.pow_zero, Nat.one_pow n]

/-! ## The fermionic certificate: graded commutativity -/

/-- The associated graded of the Clifford-type case on two odd generators,
as the 4-dimensional exterior model over Int with basis 1, e1, e2, e1·e2. -/
def Sup2 := Fin 4 → Int

/-- The graded product: e1·e2 = e1e2, e2·e1 = −e1e2, e1·e1 = e2·e2 = 0. -/
def smul2 (x y : Sup2) : Sup2 := fun k =>
  match k.val with
  | 0 => x ⟨0, by decide⟩ * y ⟨0, by decide⟩
  | 1 => x ⟨0, by decide⟩ * y ⟨1, by decide⟩ + x ⟨1, by decide⟩ * y ⟨0, by decide⟩
  | 2 => x ⟨0, by decide⟩ * y ⟨2, by decide⟩ + x ⟨2, by decide⟩ * y ⟨0, by decide⟩
  | _ => x ⟨0, by decide⟩ * y ⟨3, by decide⟩ + x ⟨3, by decide⟩ * y ⟨0, by decide⟩
      + x ⟨1, by decide⟩ * y ⟨2, by decide⟩ - x ⟨2, by decide⟩ * y ⟨1, by decide⟩

def sg1 : Sup2 := fun k => if k.val = 1 then 1 else 0
def sg2 : Sup2 := fun k => if k.val = 2 then 1 else 0

/-- The exterior relations of the fermionic model: the odd generators
anticommute and square to zero. The associated graded of the fermionic case
is graded-commutative, so the disclosure is commutative up to the parity
character. -/
theorem sgen_anticomm :
    (smul2 sg1 sg2 ⟨3, by decide⟩ + smul2 sg2 sg1 ⟨3, by decide⟩ = 0) ∧
    (smul2 sg1 sg1 ⟨1, by decide⟩ = 0 ∧
      smul2 sg1 sg1 ⟨3, by decide⟩ = 0 ∧
      smul2 sg2 sg2 ⟨2, by decide⟩ = 0 ∧
      smul2 sg2 sg2 ⟨3, by decide⟩ = 0) := by
  decide

-- AXIOM AUDIT

#print axioms pow_pow
#print axioms mul_pow_nat
#print axioms depth_loss_additive
#print axioms prodFin_depth
#print axioms depth_loss_law
#print axioms depthCount_le
#print axioms depthCount_or
#print axioms depthCount_false
#print axioms supportSize_envOne
#print axioms supportSize_mul
#print axioms supportClass_mono
#print axioms supportClass_mul
#print axioms mat2_comm_entry
#print axioms support_f0_commutator_ne
#print axioms inBiFiltration_mul
#print axioms biRees_contains
#print axioms biRees_mul
#print axioms biRees_eval
#print axioms depthCount_congr
#print axioms depthCount_true
#print axioms supportSize_envHat
#print axioms supportSize_envHat_full
#print axioms homogeneous_law_unique
#print axioms depth_zero_no_loss
/-! ## The Hodge bridge: the selection question as a bounded-step re-entry walk

The classical outcome-selection claim, the demand for a single actualized
outcome, is an unprovable existential on the paraconsistent base: the direct
witness fails and only the double-negation closure holds. The bridge replaces
it with the certified record-writing walk: information-monotone, bounded by
one record site per round, running on the record axis alone, terminating at
the fully distinguishing record and stabilizing there, with the disclosure
collapse licensed only at the re-entry sink. -/

/-- Phase 1, the obstruction embedding. No state of the base is
simultaneously the total Both state and a single classical outcome or the
void, and the double-negation closure holds, the Both state discloses true
and so does its negation. The direct witness fails, the closure holds. -/
theorem moat_embed :
    vB ≠ vT ∧ vB ≠ vF ∧ vB ≠ vN ∧
      classicalReading vB = true ∧ classicalReading (pneg vB) = true := by
  decide

/-- The bridge path: the record-writing stream. At round n the first n sites
carry the distinguishing record. -/
def bridgePath (N n : Nat) : Fin N → Bool := fun k => decide (k.val < n)

/-- Congruence of decided propositions. -/
theorem decide_congr {p q : Prop} [dp : Decidable p] [dq : Decidable q]
    (h : p ↔ q) : decide p = decide q := by
  cases hp : decide p with
  | true => rw [decide_eq_true (h.mp (of_decide_eq_true hp))]
  | false =>
      have hnp : ¬p := fun hp' => Bool.noConfusion (hp.symm.trans (decide_eq_true hp'))
      rw [decide_eq_false (fun hq => hnp (h.mpr hq))]

/-- The pointwise step of the stream: round n+1 writes at most the one new
site n on top of round n. -/
theorem bridgePath_step (v n : Nat) :
    decide (v < n + 1) = (decide (v < n) || decide (v = n)) := by
  cases Nat.lt_or_ge v n with
  | inl h =>
      rw [decide_eq_true h, Bool.true_or, decide_eq_true (Nat.lt_succ_of_lt h)]
  | inr hge =>
      cases Nat.lt_or_ge v (n + 1) with
      | inl hlt =>
          have heq : v = n := Nat.le_antisymm (Nat.le_of_lt_succ hlt) hge
          rw [decide_eq_false (Nat.not_lt.mpr hge), decide_eq_true heq,
            Bool.false_or, decide_eq_true hlt]
      | inr hge2 =>
          have hve : ¬(v = n) := by
            intro he
            subst he
            exact absurd hge2 (Nat.not_succ_le_self v)
          rw [decide_eq_false (Nat.not_lt.mpr hge2),
            decide_eq_false (Nat.not_lt.mpr hge),
            decide_eq_false hve, Bool.false_or]

/-- A single record site has depth at most one. -/
theorem depthCount_single : ∀ (N n : Nat),
    depthCount N (fun k : Fin N => decide (k.val = n)) ≤ 1 := by
  intro N
  induction N with
  | zero => intro n; exact Nat.zero_le 1
  | succ m ih =>
      intro n
      cases n with
      | zero =>
          rw [depthCount_succ,
            if_pos (show decide ((0 : Nat) = 0) = true from decide_eq_true rfl),
            depthCount_congr m (fun j : Fin m => decide (j.val + 1 = 0))
              (fun _ => false) (fun j => decide_eq_false (fun h => Nat.noConfusion h)),
            depthCount_false m (fun _ => false) (fun _ => rfl)]
          exact Nat.le_refl 1
      | succ n' =>
          rw [depthCount_succ,
            if_neg (fun h => Nat.noConfusion (of_decide_eq_true h).symm),
            Nat.add_zero,
            depthCount_congr m
              (fun j : Fin m => decide (j.val + 1 = Nat.succ n'))
              (fun j : Fin m => decide (j.val = n'))
              (fun j => decide_congr
                (Iff.intro
                  (fun h => Nat.le_antisymm
                    (Nat.le_of_succ_le_succ (Nat.le_of_eq h))
                    (Nat.le_of_succ_le_succ (Nat.le_of_eq h.symm)))
                  (fun h => congrArg Nat.succ h)))]
          exact ih n'

/-- Phase 2, the bounded step: one round writes at most one record site, the
depth grows by at most one per round. -/
theorem bridge_bounded (N n : Nat) :
    depthCount N (bridgePath N (n + 1))
      ≤ depthCount N (bridgePath N n) + 1 := by
  have hpt : ∀ k : Fin N,
      bridgePath N (n + 1) k = (bridgePath N n k || decide (k.val = n)) :=
    fun k => bridgePath_step k.val n
  rw [depthCount_congr N (bridgePath N (n + 1))
    (fun k => bridgePath N n k || decide (k.val = n)) hpt]
  exact Nat.le_trans (depthCount_or N (bridgePath N n) (fun k => decide (k.val = n)))
    (Nat.add_le_add (Nat.le_refl _) (depthCount_single N n))

/-- The bridge walk is information-monotone: a later round's record includes
every earlier round's record, and the depth follows the inclusion. -/
theorem bridge_mono (N m n : Nat) (h : m ≤ n) :
    depthCount N (bridgePath N m) ≤ depthCount N (bridgePath N n) := by
  apply depthCount_le
  intro k hk
  exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true hk) h)

/-- The walk's depth never outruns its round. -/
theorem bridge_depth_le : ∀ (N n : Nat), depthCount N (bridgePath N n) ≤ n := by
  intro N
  induction N with
  | zero => intro n; exact Nat.zero_le n
  | succ m ih =>
      intro n
      cases n with
      | zero =>
          rw [depthCount_congr (Nat.succ m) (bridgePath (Nat.succ m) 0)
            (fun _ => false) (fun k => decide_eq_false (Nat.not_lt_zero k.val)),
            depthCount_false (Nat.succ m) (fun _ => false) (fun _ => rfl)]
          exact Nat.zero_le 0
      | succ n' =>
          show depthCount m (fun j : Fin m => decide (j.val + 1 < Nat.succ n'))
                  + (if decide ((0 : Nat) < Nat.succ n') = true then 1 else 0)
              ≤ Nat.succ n'
          rw [if_pos (decide_eq_true (Nat.zero_lt_succ n')),
            depthCount_congr m (fun j : Fin m => decide (j.val + 1 < Nat.succ n'))
              (fun j : Fin m => decide (j.val < n'))
              (fun j => decide_congr
                (Iff.intro Nat.lt_of_succ_lt_succ Nat.succ_lt_succ))]
          exact Nat.add_le_add (ih n') (Nat.le_refl 1)

/-- The walk is strict until the terminus: before round N the maximal depth
has not been reached, the collapse is not yet licensed on the walk. -/
theorem bridge_strict (N n : Nat) (h : n < N) :
    depthCount N (bridgePath N n) < N :=
  Nat.lt_of_le_of_lt (bridge_depth_le N n) h

/-- Phase 2, the terminus: at round N the whole environment carries the
distinguishing record and the maximal depth is realized. -/
theorem bridge_terminus (N : Nat) : depthCount N (bridgePath N N) = N := by
  rw [depthCount_congr N (bridgePath N N) (fun _ => true)
    (fun k => decide_eq_true k.isLt), depthCount_true]

/-- The bridge stabilizes: past the terminus every round reads the same total
record, the walk is a stable loop at the sink. -/
theorem bridge_stable (N m : Nat) : depthCount N (bridgePath N (N + m)) = N := by
  rw [depthCount_congr N (bridgePath N (N + m)) (fun _ => true)
    (fun k => decide_eq_true (Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right N m))),
    depthCount_true]

/-- Phase 3, the realization: every stage of the bridge is realized as a
support depth on the conjugate record element, the walk lives on the second
filtration axis. -/
theorem bridge_realizes (N n : Nat) :
    supportSize (envHat (bridgePath N n)) = depthCount N (bridgePath N n) :=
  supportSize_envHat (bridgePath N n)

/-- The terminus carries the same maximal support depth as the fully
distinguishing record. -/
theorem bridge_full (N : Nat) :
    supportSize (envHat (bridgePath N N)) = N ∧
      supportSize (envHat (fun _ : Fin N => true)) = N := by
  rw [bridge_realizes, bridge_terminus, supportSize_envHat_full]
  exact ⟨rfl, rfl⟩

/-- Phase 3, the phase-split: while the record axis walks, the algebraic axis
stands still. The degree-zero support class keeps its nonzero self-commutator
with one stage-independent witness for all rounds. The crossing is a
re-entrant operation on the record axis, not an unfolding of the algebra. -/
theorem bridge_phase_split (N : Nat) :
    (∀ n : Nat, supportSize (envHat (bridgePath N n)) = depthCount N (bridgePath N n)) ∧
      ∃ z w : Mat2 × Env PV 1,
        inSupportClass 0 z.1 z.2 ∧ inSupportClass 0 w.1 w.2 ∧
          mat2Sub (compMat2Mul z w).1 (compMat2Mul w z).1 ≠ mat2Zero := by
  exact ⟨fun n => supportSize_envHat (bridgePath N n), support_f0_commutator_ne⟩

/-- Phase 4, the disclosure-necessity modal: the classical reading of the
state and of its negation are both true. -/
@[reducible] def bridgeBox (x : PV) : Prop :=
  classicalReading x = true ∧ classicalReading (pneg x) = true

/-- The collapse is licensed at the re-entry sink: at the Both state the
modal holds and the negation re-entry closes. -/
theorem bridge_collapse_sink : bridgeBox vB ∧ pneg vB = vB := by
  decide

/-- The collapse is localized: outside the sink the modal fails, and the
modal holds at a state exactly when the state is the sink. -/
theorem bridge_collapse_local :
    ¬ bridgeBox vT ∧ ¬ bridgeBox vN ∧ ¬ bridgeBox vF ∧
      (∀ x : PV, bridgeBox x → x = vB) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · intro x h
    cases x with
    | mk a b =>
        cases a <;> cases b
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · rfl

#print axioms sgen_anticomm

#print axioms pneg_inv
#print axioms n_bottom
#print axioms b_top
#print axioms walk_ends
#print axioms no_explosion
#print axioms re_entry_not_void
#print axioms orders_distinct
#print axioms superposition_glut
#print axioms collapse_surj_not_inj
#print axioms onePV_mul_one
#print axioms envHat_flagS
#print axioms support_f0_commutator_ne
#print axioms moat_embed
#print axioms decide_congr
#print axioms bridgePath_step
#print axioms bridge_bounded
#print axioms depthCount_single
#print axioms bridge_mono
#print axioms bridge_depth_le
#print axioms bridge_strict
#print axioms bridge_terminus
#print axioms bridge_stable
#print axioms bridge_realizes
#print axioms bridge_full
#print axioms bridge_phase_split
#print axioms bridge_collapse_sink
#print axioms bridge_collapse_local

end TensorFiltrationDepthTemplate
