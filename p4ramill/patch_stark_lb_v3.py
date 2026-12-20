#!/usr/bin/env python3
"""Clean stray top lines and patch Imscribing/Millennium/StarkClassNumberLowerBound.lean."""

from pathlib import Path
import difflib
import re
import sys

DEFAULT_PATH = Path("Imscribing/Millennium/StarkClassNumberLowerBound.lean")

TOP_BLOCK = r"""def bsqrt (v : Nat) : Nat :=
  let F := Nat.log2 v / 2 + 1
  bsqrtGo v F (2 ^ F) 0

theorem bsqrtGo_eq (v : Nat) : ∀ fuel acc, acc ≤ Nat.sqrt v →
    Nat.sqrt v < acc + 2 ^ fuel → bsqrtGo v fuel (2 ^ fuel) acc = Nat.sqrt v := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc h1 h2
    have hac : acc = Nat.sqrt v := by omega
    simp [bsqrtGo, hac]
  | succ f ih =>
    intro acc h1 h2
    have hpow : 2 ^ (f + 1) = 2 ^ f + 2 ^ f := by rw [Nat.pow_succ]; omega
    have hhalf : 2 ^ (f + 1) / 2 = 2 ^ f := by rw [hpow]; omega
    simp only [bsqrtGo, hhalf]
    by_cases hc : (acc + 2 ^ f) * (acc + 2 ^ f) ≤ v
    · rw [if_pos hc]
      have hcand : acc + 2 ^ f ≤ Nat.sqrt v := (Nat.le_sqrt (m := acc + 2 ^ f) (n := v)).2 hc
      have hbound : Nat.sqrt v < acc + 2 ^ f + 2 ^ f := by omega
      exact ih (acc + 2 ^ f) hcand hbound
    · rw [if_neg hc]
      have hlt2 : v < (acc + 2 ^ f) * (acc + 2 ^ f) := by omega
      have hgt : Nat.sqrt v < acc + 2 ^ f := (Nat.sqrt_lt (m := v) (n := acc + 2 ^ f)).2 hlt2
      exact ih acc h1 hgt

theorem bsqrt_eq (v : Nat) : bsqrt v = Nat.sqrt v := by
  unfold bsqrt
  refine bsqrtGo_eq v (Nat.log2 v / 2 + 1) 0 (Nat.zero_le _) ?_
  rw [Nat.zero_add]
  have hlt : v < 2 ^ (Nat.log2 v + 1) := by
    rcases Nat.eq_zero_or_pos v with h0 | hpos
    · subst v
      decide
    · have hne : v ≠ 0 := ne_of_gt hpos
      have hx : ¬ (2 ^ (Nat.log2 v + 1) ≤ v) :=
        (Nat.le_log2 hne (k := Nat.log2 v + 1)).not.mp (by omega)
      omega
  have hexp : Nat.log2 v + 1 ≤ (Nat.log2 v / 2 + 1) + (Nat.log2 v / 2 + 1) := by omega
  have hpow : 2 ^ (Nat.log2 v + 1) ≤ 2 ^ (Nat.log2 v / 2 + 1) * 2 ^ (Nat.log2 v / 2 + 1) := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by norm_num) hexp
  exact (Nat.sqrt_lt (m := v) (n := 2 ^ (Nat.log2 v / 2 + 1))).2 (lt_of_lt_of_le hlt hpow)

def isSqModFast (u : Nat) : Bool :=
  let m16 := u % 16
  (m16 == 0 || m16 == 1 || m16 == 4 || m16 == 9) &&
  (let m9 := u % 9; m9 == 0 || m9 == 1 || m9 == 4 || m9 == 7) &&
  (let m7 := u % 7; m7 == 0 || m7 == 1 || m7 == 2 || m7 == 4) &&
  (let m11 := u % 11; m11 == 0 || m11 == 1 || m11 == 3 || m11 == 4 || m11 == 5 || m11 == 9) &&
  (let m13 := u % 13; m13 == 0 || m13 == 1 || m13 == 3 || m13 == 4 || m13 == 9 || m13 == 10 || m13 == 12)

private lemma sq_mod16 : ∀ x : Nat, x < 16 →
    let m := (x * x) % 16
    (m == 0 || m == 1 || m == 4 || m == 9) = true := by decide

private lemma sq_mod9 : ∀ x : Nat, x < 9 →
    let m := (x * x) % 9
    (m == 0 || m == 1 || m == 4 || m == 7) = true := by decide

private lemma sq_mod7 : ∀ x : Nat, x < 7 →
    let m := (x * x) % 7
    (m == 0 || m == 1 || m == 2 || m == 4) = true := by decide

private lemma sq_mod11 : ∀ x : Nat, x < 11 →
    let m := (x * x) % 11
    (m == 0 || m == 1 || m == 3 || m == 4 || m == 5 || m == 9) = true := by decide

private lemma sq_mod13 : ∀ x : Nat, x < 13 →
    let m := (x * x) % 13
    (m == 0 || m == 1 || m == 3 || m == 4 || m == 9 || m == 10 || m == 12) = true := by decide

lemma isSqModFast_of_sq (u k : Nat) (h : k * k = u) : isSqModFast u = true := by
  have h16 : (u % 16 == 0 || u % 16 == 1 || u % 16 == 4 || u % 16 == 9) = true := by
    have hm : u % 16 = (k % 16 * (k % 16)) % 16 := by rw [← h, Nat.mul_mod]
    rw [hm]; exact sq_mod16 (k % 16) (Nat.mod_lt k (by decide))
  have h9 : (u % 9 == 0 || u % 9 == 1 || u % 9 == 4 || u % 9 == 7) = true := by
    have hm : u % 9 = (k % 9 * (k % 9)) % 9 := by rw [← h, Nat.mul_mod]
    rw [hm]; exact sq_mod9 (k % 9) (Nat.mod_lt k (by decide))
  have h7 : (u % 7 == 0 || u % 7 == 1 || u % 7 == 2 || u % 7 == 4) = true := by
    have hm : u % 7 = (k % 7 * (k % 7)) % 7 := by rw [← h, Nat.mul_mod]
    rw [hm]; exact sq_mod7 (k % 7) (Nat.mod_lt k (by decide))
  have h11 : (u % 11 == 0 || u % 11 == 1 || u % 11 == 3 || u % 11 == 4 || u % 11 == 5 || u % 11 == 9) = true := by
    have hm : u % 11 = (k % 11 * (k % 11)) % 11 := by rw [← h, Nat.mul_mod]
    rw [hm]; exact sq_mod11 (k % 11) (Nat.mod_lt k (by decide))
  have h13 : (u % 13 == 0 || u % 13 == 1 || u % 13 == 3 || u % 13 == 4 || u % 13 == 9 || u % 13 == 10 || u % 13 == 12) = true := by
    have hm : u % 13 = (k % 13 * (k % 13)) % 13 := by rw [← h, Nat.mul_mod]
    rw [hm]; exact sq_mod13 (k % 13) (Nat.mod_lt k (by decide))
  simp [isSqModFast, h16, h9, h7, h11, h13]

/-- Kernel-fast twin of `candidateX`. -/
def candidateXFast (af ag n : ℤ) : List ℤ :=
  let vpos := 4190205 * n ^ 2 + 4 * af * ag
  let vneg := 4190205 * n ^ 2 - 4 * af * ag
  let roots (v : ℤ) : List ℤ :=
    if v < 0 then []
    else if !isSqModFast v.natAbs then []
    else
      let r := Int.ofNat (bsqrt v.natAbs)
      if r * r ≠ v then []
      else if ((-n - r) % 2 != 0) then []
      else if ((-n + r) % 2 != 0) then []
      else [(-n - r) / 2, (-n + r) / 2]
  roots vpos ++ roots vneg

private lemma rootsFast_eq (n v : ℤ) :
    (if v < 0 then ([] : List ℤ)
     else if !isSqModFast v.natAbs then []
     else
       let r := Int.ofNat (bsqrt v.natAbs)
       if r * r ≠ v then []
       else if ((-n - r) % 2 != 0) then []
       else if ((-n + r) % 2 != 0) then []
       else [(-n - r) / 2, (-n + r) / 2]) =
    (if v < 0 then []
     else
       let r := Int.ofNat (Nat.sqrt v.natAbs)
       if r * r ≠ v then []
       else if ((-n - r) % 2 != 0) then []
       else if ((-n + r) % 2 != 0) then []
       else [(-n - r) / 2, (-n + r) / 2]) := by
  rw [bsqrt_eq]
  by_cases hv : v < 0
  · rw [if_pos hv, if_pos hv]
  · rw [if_neg hv, if_neg hv]
    cases hsq : isSqModFast v.natAbs
    · rw [if_pos (by decide : (!false) = true)]
      dsimp only
      by_cases hr : Int.ofNat (Nat.sqrt v.natAbs) * Int.ofNat (Nat.sqrt v.natAbs) = v
      · exfalso
        have hnat : Nat.sqrt v.natAbs * Nat.sqrt v.natAbs = v.natAbs := by
          have h1 := congrArg Int.natAbs hr
          rw [Int.natAbs_mul] at h1
          exact h1
        have htrue := isSqModFast_of_sq v.natAbs (Nat.sqrt v.natAbs) hnat
        rw [hsq] at htrue
        exact Bool.false_ne_true htrue
      · rw [if_pos hr]
    · rw [if_neg (by decide : ¬(!true) = true)]

theorem candidateXFast_eq (af ag n : ℤ) :
    candidateXFast af ag n = candidateX af ag n := by
  have h1 := rootsFast_eq n (4190205 * n ^ 2 + 4 * af * ag)
  have h2 := rootsFast_eq n (4190205 * n ^ 2 - 4 * af * ag)
  exact congr (congrArg (· ++ ·) h1) h2

def hasBoundedGeneratorFast (f g : ℕ × ℕ × ℤ) : Bool :=
  let af : ℤ := (f.1 : ℤ)
  let ag : ℤ := (g.1 : ℤ)
  let Bf : ℤ := ((f.2.1 / 2 : ℕ) : ℤ)
  let Bg : ℤ := ((g.2.1 / 2 : ℕ) : ℤ)
  (List.range (2 * 2046 + 1)).any fun k =>
    let n : ℤ := (k : ℤ) - 2046
    (candidateXFast af ag n).any fun X =>
      if ag ∣ X - n * Bg then
        let numW := X + n * (Bf + 1)
        let numX := X * Bf + 1047551 * n
        if af ∣ numW ∧ af ∣ numX then
          let np := numW / af
          let Xp := numX / af
          ag ∣ Xp - np * Bg
        else false
      else false

theorem hasBoundedGeneratorFast_eq (f g : ℕ × ℕ × ℤ) :
    hasBoundedGeneratorFast f g = hasBoundedGenerator f g := by
  simp only [hasBoundedGeneratorFast, hasBoundedGenerator, candidateXFast_eq]

def beqInt (a b : ℤ) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.beq m n
  | Int.negSucc m, Int.negSucc n => Nat.beq m n
  | _, _ => false

lemma beqInt_eq_true (a b : ℤ) : beqInt a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [beqInt, Nat.beq_eq]

def beqForm (x y : ℕ × ℕ × ℤ) : Bool :=
  Nat.beq x.1 y.1 && Nat.beq x.2.1 y.2.1 && beqInt x.2.2 y.2.2

lemma beqForm_eq_true (x y : ℕ × ℕ × ℤ) : beqForm x y = true ↔ x = y := by
  rcases x with ⟨a1, b1, c1⟩
  rcases y with ⟨a2, b2, c2⟩
  simp [beqForm, Nat.beq_eq, beqInt_eq_true, and_assoc]

def memForm (x : ℕ × ℕ × ℤ) : List (ℕ × ℕ × ℤ) → Bool
  | [] => false
  | y :: ys => beqForm x y || memForm x ys

lemma memForm_eq_true (x : ℕ × ℕ × ℤ) :
    ∀ l : List (ℕ × ℕ × ℤ), memForm x l = true ↔ x ∈ l
  | [] => by simp [memForm]
  | y :: ys => by
    simp [memForm, Bool.or_eq_true, beqForm_eq_true, memForm_eq_true x ys]

def dedupNAux : List (ℕ × ℕ × ℤ) → List (ℕ × ℕ × ℤ) → List (ℕ × ℕ × ℤ)
  | [], acc => acc
  | x :: xs, acc => dedupNAux xs (cond (memForm x acc) acc (x :: acc))

def dedupN (l : List (ℕ × ℕ × ℤ)) : List (ℕ × ℕ × ℤ) :=
  dedupNAux l []

lemma mem_dedupNAux (y : ℕ × ℕ × ℤ) :
    ∀ l acc : List (ℕ × ℕ × ℤ), y ∈ dedupNAux l acc ↔ y ∈ l ∨ y ∈ acc
  | [], acc => by simp [dedupNAux]
  | x :: xs, acc => by
    simp only [dedupNAux]
    cases hx : memForm x acc with
    | false =>
      rw [mem_dedupNAux y xs (x :: acc)]
      simp only [List.mem_cons]
      tauto
    | true =>
      rw [mem_dedupNAux y xs acc]
      have hxin : x ∈ acc := (memForm_eq_true x acc).mp hx
      simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hxin
        · exact Or.inl h
        · exact Or.inr h

theorem mem_dedupN (y : ℕ × ℕ × ℤ) (l : List (ℕ × ℕ × ℤ)) :
    y ∈ dedupN l ↔ y ∈ l := by
  simp [dedupN, mem_dedupNAux]

def pow204Mod409 (a : Nat) : Nat :=
  let a1 := a % 409
  let a2 := (a1 * a1) % 409
  let a4 := (a2 * a2) % 409
  let a8 := (a4 * a4) % 409
  let a12 := (a8 * a4) % 409
  let a16 := (a8 * a8) % 409
  let a32 := (a16 * a16) % 409
  let a64 := (a32 * a32) % 409
  let a128 := (a64 * a64) % 409
  let a192 := (a128 * a64) % 409
  (a192 * a12) % 409

def pow341Mod683 (a : Nat) : Nat :=
  let b1 := a % 683
  let b2 := (b1 * b1) % 683
  let b4 := (b2 * b2) % 683
  let b5 := (b4 * b1) % 683
  let b8 := (b4 * b4) % 683
  let b16 := (b8 * b8) % 683
  let b21 := (b16 * b5) % 683
  let b32 := (b16 * b16) % 683
  let b64 := (b32 * b32) % 683
  let b85 := (b64 * b21) % 683
  let b128 := (b64 * b64) % 683
  let b256 := (b128 * b128) % 683
  (b256 * b85) % 683

def genusOkPos (c4 : Nat) : Bool :=
  let u3 := c4 % 3
  (u3 == 0 || u3 == 1) &&
  (let u5 := c4 % 5; u5 == 0 || u5 == 1 || u5 == 4) &&
  (let u409 := c4 % 409; u409 == 0 || pow204Mod409 u409 == 1) &&
  (let u683 := c4 % 683; u683 == 0 || pow341Mod683 u683 == 1)

def genusOkNeg (c4 : Nat) : Bool :=
  let u3 := (3 - c4 % 3) % 3
  let u5 := (5 - c4 % 5) % 5
  let u409 := (409 - c4 % 409) % 409
  let u683 := (683 - c4 % 683) % 683
  (u3 == 0 || u3 == 1) &&
  (u5 == 0 || u5 == 1 || u5 == 4) &&
  (u409 == 0 || pow204Mod409 u409 == 1) &&
  (u683 == 0 || pow341Mod683 u683 == 1)

def checkRootDiv (af ag Bf Bg n X : ℤ) : Bool :=
  if ag ∣ X - n * Bg then
    let numW := X + n * (Bf + 1)
    let numX := X * Bf + 1047551 * n
    if af ∣ numW ∧ af ∣ numX then
      let np := numW / af
      let Xp := numX / af
      ag ∣ Xp - np * Bg
    else false
  else false

def checkSquare (af ag Bf Bg : ℤ) (nNat v : Nat) : Bool :=
  if !isSqModFast v then false
  else
    let rNat := bsqrt v
    if rNat * rNat != v then false
    else
      let n : ℤ := (nNat : ℤ)
      let r : ℤ := (rNat : ℤ)
      if ((-n - r) % 2 != 0) then false
      else if ((-n + r) % 2 != 0) then false
      else
        checkRootDiv af ag Bf Bg n ((-n - r) / 2) ||
        checkRootDiv af ag Bf Bg n ((-n + r) / 2)

def scanPos (af ag Bf Bg : ℤ) (c4 : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | rem + 1, n, sq, step =>
    if checkSquare af ag Bf Bg n (sq + c4) then true
    else scanPos af ag Bf Bg c4 rem (n + 1) (sq + step) (step + 8380410)

def scanNeg (af ag Bf Bg : ℤ) (c4 : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => false
  | rem + 1, n, sq, step =>
    if sq < c4 then
      scanNeg af ag Bf Bg c4 rem (n + 1) (sq + step) (step + 8380410)
    else if checkSquare af ag Bf Bg n (sq - c4) then true
    else scanNeg af ag Bf Bg c4 rem (n + 1) (sq + step) (step + 8380410)

def hasBoundedGeneratorKernel (f g : ℕ × ℕ × ℤ) : Bool :=
  let c4 := 4 * f.1 * g.1
  let Bnd := Nat.sqrt (f.1 * g.1) + 2
  let af : ℤ := (f.1 : ℤ)
  let ag : ℤ := (g.1 : ℤ)
  let Bf : ℤ := ((f.2.1 / 2 : ℕ) : ℤ)
  let Bg : ℤ := ((g.2.1 / 2 : ℕ) : ℤ)
  let posHit := if genusOkPos c4 then scanPos af ag Bf Bg c4 (Bnd + 1) 0 0 4190205 else false
  if posHit then true
  else if genusOkNeg c4 then scanNeg af ag Bf Bg c4 (Bnd + 1) 0 0 4190205 else false

def edsOk (e : ℕ × ℕ × ℤ) : Bool :=
  decide (0 < e.1) && decide (e.1 ≤ 2045) &&
  decide (((e.1 : ℤ)) ∣ ((e.2.1 / 2 : ℕ) : ℤ) ^ 2 + ((e.2.1 / 2 : ℕ) : ℤ) - 1047551)

/-- The 64 distinct cycle representatives, as a kernel-computable list. -/
def eds : List (ℕ × ℕ × ℤ) := dedupN (reducedForms.map cycleMin)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
/-- The master kernel fact: across all pairs of cycle representatives,
    a bounded generator exists only inside a single cycle. -/
theorem masterFast :
    (let edsC := eds.map (fun e => (e, cycleMin e))
     eds.all edsOk &&
     edsC.all (fun p1 =>
       edsC.all (fun p2 =>
         if decide (p1.2 = p2.2) then true else !hasBoundedGeneratorKernel p1.1 p2.1))) = true := by
  decide +kernel

"""

BOTTOM_BLOCK = r"""def hasBoundedGeneratorTight (f g : ℕ × ℕ × ℤ) : Bool :=
  let af : ℤ := (f.1 : ℤ)
  let ag : ℤ := (g.1 : ℤ)
  let Bf : ℤ := ((f.2.1 / 2 : ℕ) : ℤ)
  let Bg : ℤ := ((g.2.1 / 2 : ℕ) : ℤ)
  let Bnd : ℕ := Nat.sqrt (f.1 * g.1) + 2
  (List.range (Bnd + 1)).any fun k =>
    let n : ℤ := (k : ℤ)
    (candidateX af ag n).any fun X =>
      checkRootDiv af ag Bf Bg n X

private lemma roots_mem_spec (n v X : ℤ)
    (hX : X ∈ (if v < 0 then ([] : List ℤ)
      else
        let r := Int.ofNat (Nat.sqrt v.natAbs)
        if r * r ≠ v then []
        else if ((-n - r) % 2 != 0) then []
        else if ((-n + r) % 2 != 0) then []
        else [(-n - r) / 2, (-n + r) / 2])) :
    (2 * X + n) ^ 2 = v := by
  by_cases hv : v < 0
  · rw [if_pos hv] at hX; simp at hX
  · rw [if_neg hv] at hX
    dsimp only at hX
    set r : ℤ := Int.ofNat (Nat.sqrt v.natAbs)
    by_cases hr : r * r = v
    · rw [if_neg (not_not_intro hr)] at hX
      cases hm1 : (-n - r) % 2 != 0
      · rw [if_neg (by decide : ¬(false = true))] at hX
        cases hm2 : (-n + r) % 2 != 0
        · rw [if_neg (by decide : ¬(false = true))] at hX
          have hm1' : (-n - r) % 2 = 0 := by
            have hmod : (-n - r) % 2 = 0 ∨ (-n - r) % 2 = 1 := by omega
            rcases hmod with h0 | h1
            · exact h0
            · rw [h1] at hm1; cases hm1
          have hm2' : (-n + r) % 2 = 0 := by
            have hmod : (-n + r) % 2 = 0 ∨ (-n + r) % 2 = 1 := by omega
            rcases hmod with h0 | h1
            · exact h0
            · rw [h1] at hm2; cases hm2
          simp only [List.mem_cons, List.mem_singleton] at hX
          rcases hX with rfl | rfl
          · have h2 : 2 * ((-n - r) / 2) = -n - r := by omega
            rw [show 2 * ((-n - r) / 2) + n = -r by omega]
            calc (-r) ^ 2 = r * r := by ring
              _ = v := hr
          · have h2 : 2 * ((-n + r) / 2) = -n + r := by omega
            rw [show 2 * ((-n + r) / 2) + n = r by omega]
            calc r ^ 2 = r * r := by ring
              _ = v := hr
        · rw [if_pos rfl] at hX; simp at hX
      · rw [if_pos rfl] at hX; simp at hX
    · rw [if_pos hr] at hX; simp at hX

private lemma candidateX_spec (af ag n X : ℤ) (hX : X ∈ candidateX af ag n) :
    (2 * X + n) ^ 2 = 4190205 * n ^ 2 + 4 * af * ag ∨
    (2 * X + n) ^ 2 = 4190205 * n ^ 2 - 4 * af * ag := by
  simp only [candidateX, List.mem_append] at hX
  rcases hX with h | h
  · exact Or.inl (roots_mem_spec n _ X h)
  · exact Or.inr (roots_mem_spec n _ X h)

private lemma coord_equations_raw (f g : ℕ × ℕ × ℤ) (z : F) (m n m' n' : ℤ)
    (h1 : z * algebraMap (𝓞 F) F (omegaOCoords (f.1 : ℤ) 0) =
      algebraMap (𝓞 F) F (m • omegaOCoords (g.1 : ℤ) 0 + n • omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1))
    (h2 : z * algebraMap (𝓞 F) F (omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1) =
      algebraMap (𝓞 F) F (m' • omegaOCoords (g.1 : ℤ) 0 + n' • omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1)) :
    Xcoef m n g * Bcoef f + 1047551 * n =
      (f.1 : ℤ) * (Xcoef m' n' g) ∧
    Xcoef m n g + n * (Bcoef f + 1) = (f.1 : ℤ) * n' := by
  have hcomb : ∀ (a b : ℤ) (x y : 𝓞 F),
      algebraMap (𝓞 F) F (a • x + b • y) =
        (a : F) * algebraMap (𝓞 F) F x + (b : F) * algebraMap (𝓞 F) F y := by
    intro a b x y
    rw [RingHom.map_add, algebraMap_smul, algebraMap_smul]
  have h1x : z * ((f.1 : ℤ) : F) =
      ((Xcoef m n g : ℤ) : F) + (n : F) * omegaF := by
    calc z * ((f.1 : ℤ) : F)
        = z * algebraMap (𝓞 F) F (omegaOCoords (f.1 : ℤ) 0) := by rw [h_omega0]
      _ = algebraMap (𝓞 F) F (m • omegaOCoords (g.1 : ℤ) 0 + n • omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1) := by
            rw [h1]
      _ = ((Xcoef m n g : ℤ) : F) + (n : F) * omegaF := by
            rw [hcomb, h_omega0, h_omega1]
            simp only [Xcoef, Bcoef]
            push_cast
            ring
  have h2x : z * (((Bcoef f : ℤ) : F) + omegaF) =
      ((Xcoef m' n' g : ℤ) : F) + (n' : F) * omegaF := by
    calc z * (((Bcoef f : ℤ) : F) + omegaF)
        = z * algebraMap (𝓞 F) F (omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1) := by
            rw [Bcoef, h_omega1]
      _ = algebraMap (𝓞 F) F (m' • omegaOCoords (g.1 : ℤ) 0 + n' • omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1) := by
            rw [h2]
      _ = ((Xcoef m' n' g : ℤ) : F) + (n' : F) * omegaF := by
            rw [hcomb, h_omega0, h_omega1]
            simp only [Xcoef, Bcoef]
            push_cast
            ring
  have hkey : (((Xcoef m n g : ℤ) : F) + (n : F) * omegaF) *
      (((Bcoef f : ℤ) : F) + omegaF) =
      ((f.1 : ℤ) : F) * (((Xcoef m' n' g : ℤ) : F) + (n' : F) * omegaF) := by
    calc (((Xcoef m n g : ℤ) : F) + (n : F) * omegaF) * (((Bcoef f : ℤ) : F) + omegaF)
        = (z * ((f.1 : ℤ) : F)) * (((Bcoef f : ℤ) : F) + omegaF) := by rw [h1x]
      _ = ((f.1 : ℤ) : F) * (z * (((Bcoef f : ℤ) : F) + omegaF)) := by ring
      _ = ((f.1 : ℤ) : F) * (((Xcoef m' n' g : ℤ) : F) + (n' : F) * omegaF) := by rw [h2x]
  have hexp : (((Xcoef m n g : ℤ) : F) + (n : F) * omegaF) *
      (((Bcoef f : ℤ) : F) + omegaF) =
      ((Xcoef m n g * Bcoef f + 1047551 * n : ℤ) : F) +
        ((Xcoef m n g + n * (Bcoef f + 1) : ℤ) : F) * omegaF := by
    push_cast
    linear_combination (n : F) * hw
  have hrhs : ((f.1 : ℤ) : F) * (((Xcoef m' n' g : ℤ) : F) + (n' : F) * omegaF) =
      (((f.1 : ℤ) * Xcoef m' n' g : ℤ) : F) + (((f.1 : ℤ) * n' : ℤ) : F) * omegaF := by
    push_cast
    ring
  have hcoef : ((Xcoef m n g * Bcoef f + 1047551 * n : ℤ) : F) +
      ((Xcoef m n g + n * (Bcoef f + 1) : ℤ) : F) * omegaF =
      (((f.1 : ℤ) * Xcoef m' n' g : ℤ) : F) + (((f.1 : ℤ) * n' : ℤ) : F) * omegaF := by
    rw [← hexp, ← hrhs]
    exact hkey
  exact coef_eq_of_eq hcoef

private lemma norm_ratio_raw (f g : ℕ × ℕ × ℤ) (x y : 𝓞 F) (u v w t : ℤ)
    (h1 : u • (y * omegaOCoords (g.1 : ℤ) 0) +
        v • (y * omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1) = x * omegaOCoords (f.1 : ℤ) 0)
    (h2 : w • (y * omegaOCoords (g.1 : ℤ) 0) +
        t • (y * omegaOCoords ((g.2.1 / 2 : ℕ) : ℤ) 1) =
          x * omegaOCoords ((f.2.1 / 2 : ℕ) : ℤ) 1) :
    (f.1 : ℤ) * ((coords x).1 ^ 2 + (coords x).1 * (coords x).2 -
        1047551 * (coords x).2 ^ 2) =
      (u * t - v * w) * (g.1 : ℤ) * ((coords y).1 ^ 2 + (coords y).1 * (coords y).2 -
        1047551 * (coords y).2 ^ 2) := by
  classical
  set x₀ := (coords x).1
  set x₁ := (coords x).2
  set y₀ := (coords y).1
  set y₁ := (coords y).2
  set af := (f.1 : ℤ)
  set ag := (g.1 : ℤ)
  set Bf := ((f.2.1 / 2 : ℕ) : ℤ)
  set Bg := ((g.2.1 / 2 : ℕ) : ℤ)
  have hc1 : coords (x * omegaOCoords (f.1 : ℤ) 0) = (af * x₀, af * x₁) := by
    rw [omegaOCoords_zero]
    exact coords_mul_cast x af
  have hc2 : coords (x * omegaOCoords Bf 1) =
      (x₀ * Bf + 1047551 * x₁, x₀ + x₁ * Bf + x₁) := coords_mul_alpha x Bf
  have hc3 : coords (y * omegaOCoords (g.1 : ℤ) 0) = (ag * y₀, ag * y₁) := by
    rw [omegaOCoords_zero]
    exact coords_mul_cast y ag
  have hc4 : coords (y * omegaOCoords Bg 1) =
      (y₀ * Bg + 1047551 * y₁, y₀ + y₁ * Bg + y₁) := coords_mul_alpha y Bg
  have hlinL : coords (u • (y * omegaOCoords (g.1 : ℤ) 0) +
      v • (y * omegaOCoords Bg 1)) =
      (u * (ag * y₀) + v * (y₀ * Bg + 1047551 * y₁),
        u * (ag * y₁) + v * (y₀ + y₁ * Bg + y₁)) := by
    rw [coords_add, coords_smul, coords_smul, hc3, hc4]
  have hlinR : coords (w • (y * omegaOCoords (g.1 : ℤ) 0) +
      t • (y * omegaOCoords Bg 1)) =
      (w * (ag * y₀) + t * (y₀ * Bg + 1047551 * y₁),
        w * (ag * y₁) + t * (y₀ + y₁ * Bg + y₁)) := by
    rw [coords_add, coords_smul, coords_smul, hc3, hc4]
  have e1 : af * x₀ = u * (ag * y₀) + v * (y₀ * Bg + 1047551 * y₁) := by
    have hc := congrArg coords h1
    rw [hc1, hlinL] at hc
    exact (congrArg Prod.fst hc).symm
  have e2 : af * x₁ = u * (ag * y₁) + v * (y₀ + y₁ * Bg + y₁) := by
    have hc := congrArg coords h1
    rw [hc1, hlinL] at hc
    exact (congrArg Prod.snd hc).symm
  have e3 : x₀ * Bf + 1047551 * x₁ = w * (ag * y₀) + t * (y₀ * Bg + 1047551 * y₁) := by
    have hc := congrArg coords h2
    rw [hc2, hlinR] at hc
    exact (congrArg Prod.fst hc).symm
  have e4 : x₀ + x₁ * Bf + x₁ = w * (ag * y₁) + t * (y₀ + y₁ * Bg + y₁) := by
    have hc := congrArg coords h2
    rw [hc2, hlinR] at hc
    exact (congrArg Prod.snd hc).symm
  calc (f.1 : ℤ) * (x₀ ^ 2 + x₀ * x₁ - 1047551 * x₁ ^ 2)
      = af * x₀ * (x₀ + x₁ * Bf + x₁) - af * x₁ * (x₀ * Bf + 1047551 * x₁) := by ring
    _ = (u * (ag * y₀) + v * (y₀ * Bg + 1047551 * y₁)) *
          (w * (ag * y₁) + t * (y₀ + y₁ * Bg + y₁)) -
        (u * (ag * y₁) + v * (y₀ + y₁ * Bg + y₁)) *
          (w * (ag * y₀) + t * (y₀ * Bg + 1047551 * y₁)) := by
          rw [e1, e4, e2, e3]
    _ = (u * t - v * w) * ag * (y₀ ^ 2 + y₀ * y₁ - 1047551 * y₁ ^ 2) := by ring

private lemma coords_omegaOCoords (a b : ℤ) : coords (omegaOCoords a b) = (a, b) :=
  coords_unique (omegaOCoords a b) a b rfl

private lemma eq_of_coords_eq {A B : 𝓞 F} (h : coords A = coords B) : A = B := by
  rw [← coords_spec A, ← coords_spec B, h]

private lemma hasBoundedGenerator_imp_tight (f g : ℕ × ℕ × ℤ)
    (hfok : edsOk f = true) (hgok : edsOk g = true)
    (h : hasBoundedGenerator f g = true) :
    hasBoundedGeneratorTight f g = true := by
  classical
  simp only [edsOk, Bool.and_eq_true, decide_eq_true_eq] at hfok hgok
  rcases hfok with ⟨⟨hfpos, hf2045⟩, _⟩
  rcases hgok with ⟨⟨hgpos, hg2045⟩, hgdvd⟩
  have haf : (0 : ℤ) < (f.1 : ℤ) := by exact_mod_cast hfpos
  have hag : (0 : ℤ) < (g.1 : ℤ) := by exact_mod_cast hgpos
  have haf0 : (f.1 : ℤ) ≠ 0 := ne_of_gt haf
  have hag0 : (g.1 : ℤ) ≠ 0 := ne_of_gt hag
  set af : ℤ := (f.1 : ℤ)
  set ag : ℤ := (g.1 : ℤ)
  set Bf : ℤ := ((f.2.1 / 2 : ℕ) : ℤ)
  set Bg : ℤ := ((g.2.1 / 2 : ℕ) : ℤ)
  simp only [hasBoundedGenerator, List.any_eq_true] at h
  rcases h with ⟨k0, _, X0, hX0, hbody⟩
  set n0 : ℤ := (k0 : ℤ) - 2046
  by_cases hd1 : ag ∣ X0 - n0 * Bg
  swap
  · rw [if_neg hd1] at hbody; cases hbody
  rw [if_pos hd1] at hbody
  by_cases hcond : af ∣ X0 + n0 * (Bf + 1) ∧ af ∣ X0 * Bf + 1047551 * n0
  swap
  · rw [if_neg hcond] at hbody; cases hbody
  rw [if_pos hcond] at hbody
  have hd2 : ag ∣ (X0 * Bf + 1047551 * n0) / af - ((X0 + n0 * (Bf + 1)) / af) * Bg :=
    decide_eq_true_eq.mp hbody
  rcases hd1 with ⟨m, hm⟩
  rcases hcond.1 with ⟨np, hnp⟩
  rcases hcond.2 with ⟨Xp, hXp⟩
  have hnp_div : (X0 + n0 * (Bf + 1)) / af = np := by
    rw [hnp, Int.mul_ediv_cancel_left np haf0]
  have hXp_div : (X0 * Bf + 1047551 * n0) / af = Xp := by
    rw [hXp, Int.mul_ediv_cancel_left Xp haf0]
  rw [hnp_div, hXp_div] at hd2
  rcases hd2 with ⟨w, hw_div⟩
  have hm_eq : X0 = m * ag + n0 * Bg := by linarith
  have hw_eq : Xp = w * ag + np * Bg := by linarith
  have hnorm0 : X0 ^ 2 + X0 * n0 - 1047551 * n0 ^ 2 = af * ag ∨
      X0 ^ 2 + X0 * n0 - 1047551 * n0 ^ 2 = -(af * ag) := by
    rcases candidateX_spec af ag n0 X0 hX0 with hsq | hsq
    · left; linarith
    · right; linarith
  set x : 𝓞 F := omegaOCoords X0 n0 with hx_def
  set y : 𝓞 F := omegaOCoords af 0 with hy_def
  have hcx : coords x = (X0, n0) := coords_omegaOCoords X0 n0
  have hcy : coords y = (af, 0) := coords_omegaOCoords af 0
  have hx : x ≠ 0 := by
    intro hc
    have hcz : coords x = coords (omegaOCoords 0 0) := by
      rw [hc, omegaOCoords_zero, map_zero]
    rw [hcx, coords_omegaOCoords] at hcz
    have hX0z : X0 = 0 := congrArg Prod.fst hcz
    have hn0z : n0 = 0 := congrArg Prod.snd hcz
    rw [hX0z, hn0z] at hnorm0
    rcases hnorm0 with h1 | h1 <;> nlinarith [haf, hag]
  have hy : y ≠ 0 := by
    intro hc
    have hcz : coords y = coords (omegaOCoords 0 0) := by
      rw [hc, omegaOCoords_zero, map_zero]
    rw [hcy, coords_omegaOCoords] at hcz
    have hafz : af = 0 := congrArg Prod.fst hcz
    exact haf0 hafz
  have hcy_g1 : coords (y * omegaOCoords (g.1 : ℤ) 0) = (af * ag, 0) := by
    rw [omegaOCoords_zero, coords_mul_cast, hcy]
    dsimp only [af, ag]
    ext <;> ring
  have hcy_g2 : coords (y * omegaOCoords Bg 1) = (af * Bg, af) := by
    rw [coords_mul_alpha, hcy]
    dsimp only [af, Bg]
    ext <;> ring
  have hcx_f1 : coords (x * omegaOCoords (f.1 : ℤ) 0) = (X0 * af, n0 * af) := by
    rw [omegaOCoords_zero, coords_mul_cast, hcx]
    dsimp only [af]
    ext <;> ring
  have hcx_f2 : coords (x * omegaOCoords Bf 1) =
      (X0 * Bf + 1047551 * n0, X0 + n0 * Bf + n0) := by
    rw [coords_mul_alpha, hcx]
  have huv : m • (y * omegaOCoords (g.1 : ℤ) 0) +
      n0 • (y * omegaOCoords Bg 1) = x * omegaOCoords (f.1 : ℤ) 0 := by
    apply eq_of_coords_eq
    rw [coords_add, coords_smul, coords_smul, hcy_g1, hcy_g2, hcx_f1]
    ext
    · calc m * (af * ag) + n0 * (af * Bg) = af * (m * ag + n0 * Bg) := by ring
        _ = af * X0 := by rw [← hm_eq]
        _ = X0 * af := by ring
    · ring
  have hwt : w • (y * omegaOCoords (g.1 : ℤ) 0) +
      np • (y * omegaOCoords Bg 1) = x * omegaOCoords Bf 1 := by
    apply eq_of_coords_eq
    rw [coords_add, coords_smul, coords_smul, hcy_g1, hcy_g2, hcx_f2]
    ext
    · calc w * (af * ag) + np * (af * Bg) = af * (w * ag + np * Bg) := by ring
        _ = af * Xp := by rw [← hw_eq]
        _ = X0 * Bf + 1047551 * n0 := by rw [hXp]
    · calc w * 0 + np * af = af * np := by ring
        _ = X0 + n0 * (Bf + 1) := by rw [hnp]
        _ = X0 + n0 * Bf + n0 := by ring
  have hnr := norm_ratio_raw f g x y m n0 w np huv hwt
  set s : ℤ := m * np - n0 * w
  have hdet : s = 1 ∨ s = -1 := by
    rw [hcx, hcy] at hnr
    dsimp only [af, ag] at hnr ⊢
    rcases hnorm0 with hn | hn
    · left
      have hmul : (f.1 : ℤ) * (f.1 : ℤ) * (g.1 : ℤ) * (s - 1) = 0 := by
        calc (f.1 : ℤ) * (f.1 : ℤ) * (g.1 : ℤ) * (s - 1)
            = s * (g.1 : ℤ) * ((f.1 : ℤ) ^ 2 + (f.1 : ℤ) * 0 - 1047551 * 0 ^ 2) -
                (f.1 : ℤ) * ((f.1 : ℤ) * (g.1 : ℤ)) := by ring
          _ = (f.1 : ℤ) * (X0 ^ 2 + X0 * n0 - 1047551 * n0 ^ 2) -
                (f.1 : ℤ) * ((f.1 : ℤ) * (g.1 : ℤ)) := by rw [← hnr]
          _ = 0 := by rw [hn]; ring
      nlinarith [haf, hag]
    · right
      have hmul : (f.1 : ℤ) * (f.1 : ℤ) * (g.1 : ℤ) * (s + 1) = 0 := by
        calc (f.1 : ℤ) * (f.1 : ℤ) * (g.1 : ℤ) * (s + 1)
            = s * (g.1 : ℤ) * ((f.1 : ℤ) ^ 2 + (f.1 : ℤ) * 0 - 1047551 * 0 ^ 2) +
                (f.1 : ℤ) * ((f.1 : ℤ) * (g.1 : ℤ)) := by ring
          _ = (f.1 : ℤ) * (X0 ^ 2 + X0 * n0 - 1047551 * n0 ^ 2) +
                (f.1 : ℤ) * ((f.1 : ℤ) * (g.1 : ℤ)) := by rw [← hnr]
          _ = 0 := by rw [hn]; ring
      nlinarith [haf, hag]
  have hyF : (algebraMap (𝓞 F) F) y ≠ 0 := fun hc => hy (algebraMap_eq_zero hc)
  have hxF : (algebraMap (𝓞 F) F) x ≠ 0 := fun hc => hx (algebraMap_eq_zero hc)
  have hιy : real_embedding_F ((algebraMap (𝓞 F) F) y) ≠ 0 :=
    fun hc => hyF (realEmbedding_inj real_embedding_F (by rw [hc, map_zero]))
  have hιCy : realEmbeddingConj ((algebraMap (𝓞 F) F) y) ≠ 0 :=
    fun hc => hyF (realEmbedding_inj realEmbeddingConj (by rw [hc, map_zero]))
  have hιyy : real_embedding_F ((algebraMap (𝓞 F) F) y) *
      realEmbeddingConj ((algebraMap (𝓞 F) F) y) ≠ 0 := mul_ne_zero hιy hιCy
  have hNx : ((coords x).1 : ℝ) ^ 2 + ((coords x).1 : ℝ) * ((coords x).2 : ℝ)
      - 1047551 * ((coords x).2 : ℝ) ^ 2
      = real_embedding_F ((algebraMap (𝓞 F) F) x) *
        realEmbeddingConj ((algebraMap (𝓞 F) F) x) := by
    rw [coe_eq_omegaCoords, emb_prod_emb_omegaCoords]
  have hNy : ((coords y).1 : ℝ) ^ 2 + ((coords y).1 : ℝ) * ((coords y).2 : ℝ)
      - 1047551 * ((coords y).2 : ℝ) ^ 2
      = real_embedding_F ((algebraMap (𝓞 F) F) y) *
        realEmbeddingConj ((algebraMap (𝓞 F) F) y) := by
    rw [coe_eq_omegaCoords, emb_prod_emb_omegaCoords]
  set z₀ : F := (algebraMap (𝓞 F) F) x / (algebraMap (𝓞 F) F) y with hz₀def
  have hz₀y : z₀ * (algebraMap (𝓞 F) F) y = (algebraMap (𝓞 F) F) x := by
    rw [hz₀def]
    exact div_mul_cancel₀ _ hyF
  have hnrR : ((f.1 : ℤ) : ℝ) * (real_embedding_F ((algebraMap (𝓞 F) F) x) *
      realEmbeddingConj ((algebraMap (𝓞 F) F) x))
      = (s : ℝ) * ((g.1 : ℤ) : ℝ) * (real_embedding_F ((algebraMap (𝓞 F) F) y) *
          realEmbeddingConj ((algebraMap (𝓞 F) F) y)) := by
    rw [← hNx, ← hNy]
    exact_mod_cast hnr
  set C2 : ℝ := ((f.1 : ℤ) : ℝ) * ((g.1 : ℤ) : ℝ) with hC2_def
  have hC2pos : (0 : ℝ) < C2 := by rw [hC2_def]; exact_mod_cast (mul_pos haf hag)
  set C : ℝ := |real_embedding_F (z₀ * ((f.1 : ℤ) : F))| with hC_def
  have hz₀ne : z₀ ≠ 0 := by
    intro hc
    exact hxF (by rw [← hz₀y, hc, zero_mul])
  have hz₀ιne : real_embedding_F (z₀ * ((f.1 : ℤ) : F)) ≠ 0 := by
    intro hc
    rw [map_mul, realEmbedding_int, mul_eq_zero] at hc
    rcases hc with hc | hc
    · exact hz₀ne (realEmbedding_inj real_embedding_F (by rw [hc, map_zero]))
    · exact absurd hc (by exact_mod_cast haf0)
  have hCpos : (0 : ℝ) < C := by
    rw [hC_def]
    exact abs_pos.mpr hz₀ιne
  obtain ⟨k, hk1, hk2⟩ := exists_unit_band (Real.sqrt C2 / C)
    (div_pos (Real.sqrt_pos.mpr hC2pos) hCpos)
  set u_eps : 𝓞 F := ((epsilonUnit ^ (k : ℤ) : (𝓞 F)ˣ) : 𝓞 F) with hu_eps_def
  set xu : 𝓞 F := u_eps * x with hxu_def
  set e0 : ℤ := (coords u_eps).1
  set e1 : ℤ := (coords u_eps).2
  rcases hgdvd with ⟨cg, hcg⟩
  have hue_g1_mul : coords (u_eps * omegaOCoords ag 0) = (ag * e0, ag * e1) := by
    rw [omegaOCoords_zero, coords_mul_cast]; rfl
  have hue_g1 : u_eps * omegaOCoords ag 0 =
      (e0 - e1 * Bg) • omegaOCoords ag 0 + (e1 * ag) • omegaOCoords Bg 1 := by
    apply eq_of_coords_eq
    rw [hue_g1_mul, coords_add, coords_smul, coords_smul,
      coords_omegaOCoords, coords_omegaOCoords]
    dsimp only [e0, e1, ag, Bg]
    ext <;> ring
  have hue_g2 : u_eps * omegaOCoords Bg 1 =
      (-e1 * cg) • omegaOCoords ag 0 + (e0 + e1 * Bg + e1) • omegaOCoords Bg 1 := by
    apply eq_of_coords_eq
    rw [coords_mul_alpha, coords_add, coords_smul, coords_smul,
      coords_omegaOCoords, coords_omegaOCoords]
    dsimp only [e0, e1, ag, Bg]
    ext
    · rw [show (-((coords u_eps).2) * cg) * (g.1 : ℤ) +
          ((coords u_eps).1 + (coords u_eps).2 * ((g.2.1 / 2 : ℕ) : ℤ) + (coords u_eps).2) *
            ((g.2.1 / 2 : ℕ) : ℤ) =
          (coords u_eps).1 * ((g.2.1 / 2 : ℕ) : ℤ) +
            ((coords u_eps).2 * (((g.2.1 / 2 : ℕ) : ℤ) ^ 2 + ((g.2.1 / 2 : ℕ) : ℤ)) -
              (coords u_eps).2 * ((g.1 : ℤ) * cg)) by ring, ← hcg]
      ring
    · ring
  set u' : ℤ := m * (e0 - e1 * Bg) + n0 * (-e1 * cg)
  set v' : ℤ := m * (e1 * ag) + n0 * (e0 + e1 * Bg + e1)
  set w' : ℤ := w * (e0 - e1 * Bg) + np * (-e1 * cg)
  set t' : ℤ := w * (e1 * ag) + np * (e0 + e1 * Bg + e1)
  have huv' : u' • (y * omegaOCoords ag 0) + v' • (y * omegaOCoords Bg 1) =
      xu * omegaOCoords af 0 := by
    calc u' • (y * omegaOCoords ag 0) + v' • (y * omegaOCoords Bg 1)
        = y * (m • ((e0 - e1 * Bg) • omegaOCoords ag 0 + (e1 * ag) • omegaOCoords Bg 1) +
            n0 • ((-e1 * cg) • omegaOCoords ag 0 + (e0 + e1 * Bg + e1) • omegaOCoords Bg 1)) := by
              simp only [zsmul_eq_mul, u', v']; ring
      _ = y * (m • (u_eps * omegaOCoords ag 0) + n0 • (u_eps * omegaOCoords Bg 1)) := by
            rw [← hue_g1, ← hue_g2]
      _ = u_eps * (m • (y * omegaOCoords ag 0) + n0 • (y * omegaOCoords Bg 1)) := by
            simp only [zsmul_eq_mul]; ring
      _ = xu * omegaOCoords af 0 := by rw [huv, hxu_def, mul_assoc]
  have hwt' : w' • (y * omegaOCoords ag 0) + t' • (y * omegaOCoords Bg 1) =
      xu * omegaOCoords Bf 1 := by
    calc w' • (y * omegaOCoords ag 0) + t' • (y * omegaOCoords Bg 1)
        = y * (w • ((e0 - e1 * Bg) • omegaOCoords ag 0 + (e1 * ag) • omegaOCoords Bg 1) +
            np • ((-e1 * cg) • omegaOCoords ag 0 + (e0 + e1 * Bg + e1) • omegaOCoords Bg 1)) := by
              simp only [zsmul_eq_mul, w', t']; ring
      _ = y * (w • (u_eps * omegaOCoords ag 0) + np • (u_eps * omegaOCoords Bg 1)) := by
            rw [← hue_g1, ← hue_g2]
      _ = u_eps * (w • (y * omegaOCoords ag 0) + np • (y * omegaOCoords Bg 1)) := by
            simp only [zsmul_eq_mul]; ring
      _ = xu * omegaOCoords Bf 1 := by rw [hwt, hxu_def, mul_assoc]
  set z' : F := (algebraMap (𝓞 F) F) xu / (algebraMap (𝓞 F) F) y with hz'def
  have hz'y : z' * (algebraMap (𝓞 F) F) y = (algebraMap (𝓞 F) F) xu := by
    rw [hz'def]
    exact div_mul_cancel₀ _ hyF
  have h1' := hcomb_F xu y (omegaOCoords ag 0) (omegaOCoords Bg 1)
      (omegaOCoords af 0) u' v' huv' hyF z' hz'y
  have h2' := hcomb_F xu y (omegaOCoords ag 0) (omegaOCoords Bg 1)
      (omegaOCoords Bf 1) w' t' hwt' hyF z' hz'y
  obtain ⟨heq1', heq2'⟩ := coord_equations_raw f g z' u' v' w' t' h1' h2'
  have heq1r : Xcoef u' v' g * Bf + 1047551 * v' = af * Xcoef w' t' g := heq1'
  have heq2r : Xcoef u' v' g + v' * (Bf + 1) = af * t' := heq2'
  have hz'eq : z' = (algebraMap (𝓞 F) F u_eps) * z₀ := by
    rw [hz'def, hxu_def, map_mul, hz₀def]
    field_simp [hyF]
  have hz₀ι : real_embedding_F (z₀ * (af : F)) = real_embedding_F z₀ * (af : ℝ) := by
    rw [map_mul, realEmbedding_int]
  have e1_emb : real_embedding_F (z' * (af : F)) =
      epsilonReal 2048 ^ k * real_embedding_F (z₀ * (af : F)) := by
    rw [hz'eq, map_mul, map_mul, hu_eps_def, realemb_epsilonUnit_zpow, realEmbedding_int, hz₀ι]
    ring
  have hEpos : (0 : ℝ) < epsilonReal 2048 :=
    lt_trans zero_lt_one (one_lt_epsilonReal 2048 (by norm_num))
  have hCk : C * epsilonReal 2048 ^ k = |real_embedding_F (z' * (af : F))| := by
    rw [e1_emb, abs_mul, abs_of_pos (zpow_pos hEpos k), hC_def]
    ring
  have hb1 : Real.sqrt C2 ≤ |real_embedding_F (z' * (af : F))| := by
    rw [← hCk]
    have h1 : C * (Real.sqrt C2 / C) = Real.sqrt C2 := by field_simp
    calc Real.sqrt C2 = C * (Real.sqrt C2 / C) := h1.symm
      _ ≤ C * epsilonReal 2048 ^ k := mul_le_mul_of_nonneg_left hk1 hCpos.le
  have hb2 : |real_embedding_F (z' * (af : F))| < Real.sqrt C2 * epsilonReal 2048 := by
    rw [← hCk]
    calc C * epsilonReal 2048 ^ k
        < C * (Real.sqrt C2 / C * epsilonReal 2048) := mul_lt_mul_of_pos_left hk2 hCpos
      _ = Real.sqrt C2 * epsilonReal 2048 := by
          rw [← mul_assoc C (Real.sqrt C2 / C) (epsilonReal 2048),
            mul_div_cancel₀ (Real.sqrt C2) (ne_of_gt hCpos)]
  have hIexu : real_embedding_F ((algebraMap (𝓞 F) F) xu) =
      epsilonReal 2048 ^ k * real_embedding_F ((algebraMap (𝓞 F) F) x) := by
    rw [hxu_def, map_mul, hu_eps_def, realemb_epsilonUnit_zpow]
  have hCexu : realEmbeddingConj ((algebraMap (𝓞 F) F) xu) =
      epsilonConjReal 2048 ^ k * realEmbeddingConj ((algebraMap (𝓞 F) F) x) := by
    rw [hxu_def, map_mul, hu_eps_def, realembConj_epsilonUnit_zpow]
  have hxuNx : real_embedding_F ((algebraMap (𝓞 F) F) xu) *
      realEmbeddingConj ((algebraMap (𝓞 F) F) xu) =
      real_embedding_F ((algebraMap (𝓞 F) F) x) *
        realEmbeddingConj ((algebraMap (𝓞 F) F) x) := by
    have h1 : (epsilonReal 2048 ^ k) * (epsilonConjReal 2048 ^ k) = 1 := by
      rw [← realemb_epsilonUnit_zpow, ← realembConj_epsilonUnit_zpow]
      exact epsilonUnit_zpow_norm k
    rw [hIexu, hCexu]
    calc (epsilonReal 2048 ^ k * real_embedding_F ((algebraMap (𝓞 F) F) x)) *
        (epsilonConjReal 2048 ^ k * realEmbeddingConj ((algebraMap (𝓞 F) F) x))
        = (epsilonReal 2048 ^ k * epsilonConjReal 2048 ^ k) *
          (real_embedding_F ((algebraMap (𝓞 F) F) x) *
            realEmbeddingConj ((algebraMap (𝓞 F) F) x)) := by ring
      _ = real_embedding_F ((algebraMap (𝓞 F) F) x) *
            realEmbeddingConj ((algebraMap (𝓞 F) F) x) := by rw [h1, one_mul]
  have hN2 : real_embedding_F (z' * (af : F)) *
      realEmbeddingConj (z' * (af : F)) = (s : ℝ) * (ag : ℝ) * (af : ℝ) := by
    have e1' : real_embedding_F (z' * (af : F)) = real_embedding_F z' * (af : ℝ) := by
      rw [map_mul, realEmbedding_int]
    have e2' : realEmbeddingConj (z' * (af : F)) = realEmbeddingConj z' * (af : ℝ) := by
      rw [map_mul, realEmbeddingConj_int]
    apply mul_left_cancel₀ hιyy
    calc (real_embedding_F ((algebraMap (𝓞 F) F) y) *
          realEmbeddingConj ((algebraMap (𝓞 F) F) y)) *
        (real_embedding_F (z' * (af : F)) * realEmbeddingConj (z' * (af : F)))
        = (real_embedding_F z' * real_embedding_F ((algebraMap (𝓞 F) F) y)) *
            (realEmbeddingConj z' * realEmbeddingConj ((algebraMap (𝓞 F) F) y)) *
          ((af : ℝ) * (af : ℝ)) := by rw [e1', e2']; ring
      _ = (real_embedding_F (z' * ((algebraMap (𝓞 F) F) y)) *
            realEmbeddingConj (z' * ((algebraMap (𝓞 F) F) y))) *
          ((af : ℝ) * (af : ℝ)) := by rw [map_mul, map_mul]
      _ = (real_embedding_F ((algebraMap (𝓞 F) F) xu) *
            realEmbeddingConj ((algebraMap (𝓞 F) F) xu)) *
          ((af : ℝ) * (af : ℝ)) := by rw [hz'y]
      _ = (real_embedding_F ((algebraMap (𝓞 F) F) x) *
            realEmbeddingConj ((algebraMap (𝓞 F) F) x)) *
          ((af : ℝ) * (af : ℝ)) := by rw [hxuNx]
      _ = (real_embedding_F ((algebraMap (𝓞 F) F) y) *
            realEmbeddingConj ((algebraMap (𝓞 F) F) y)) *
          ((s : ℝ) * (ag : ℝ) * (af : ℝ)) := by
          have h1' : real_embedding_F ((algebraMap (𝓞 F) F) x) *
              realEmbeddingConj ((algebraMap (𝓞 F) F) x) * (af : ℝ)
              = (s : ℝ) * (ag : ℝ) * (real_embedding_F ((algebraMap (𝓞 F) F) y) *
                  realEmbeddingConj ((algebraMap (𝓞 F) F) y)) := by
            rw [mul_comm]; exact hnrR
          calc _ = (real_embedding_F ((algebraMap (𝓞 F) F) x) *
                realEmbeddingConj ((algebraMap (𝓞 F) F) x) * (af : ℝ)) * (af : ℝ) := by ring
            _ = (s : ℝ) * (ag : ℝ) * (real_embedding_F ((algebraMap (𝓞 F) F) y) *
                  realEmbeddingConj ((algebraMap (𝓞 F) F) y)) * (af : ℝ) := by rw [h1']
            _ = (real_embedding_F ((algebraMap (𝓞 F) F) y) *
                  realEmbeddingConj ((algebraMap (𝓞 F) F) y)) *
                ((s : ℝ) * (ag : ℝ) * (af : ℝ)) := by ring
  have h1xF : z' * (af : F) = ((Xcoef u' v' g : ℤ) : F) + (v' : F) * omegaF := by
    calc z' * (af : F)
        = z' * (algebraMap (𝓞 F) F) (omegaOCoords af 0) := by rw [h_omega0]
      _ = (algebraMap (𝓞 F) F) (u' • omegaOCoords ag 0 + v' • omegaOCoords Bg 1) := h1'
      _ = ((Xcoef u' v' g : ℤ) : F) + (v' : F) * omegaF := by
            rw [RingHom.map_add, algebraMap_smul, algebraMap_smul, h_omega0, h_omega1]
            simp only [Xcoef, Bcoef, ag, Bg]
            push_cast
            ring
  have h1re : real_embedding_F (z' * (af : F)) =
      (Xcoef u' v' g : ℝ) + (v' : ℝ) * ((1 + Real.sqrt 4190205) / 2) := by
    rw [h1xF]
    simp only [map_add, map_mul, realEmbedding_int, realEmbedding_omegaF]
  have h1cj : realEmbeddingConj (z' * (af : F)) =
      (Xcoef u' v' g : ℝ) + (v' : ℝ) * ((1 - Real.sqrt 4190205) / 2) := by
    rw [h1xF]
    simp only [map_add, map_mul, realEmbeddingConj_int, realEmbeddingConj_omegaF]
  have hN1 : real_embedding_F (z' * (af : F)) * realEmbeddingConj (z' * (af : F)) =
      (Xcoef u' v' g : ℝ) ^ 2 + (Xcoef u' v' g : ℝ) * (v' : ℝ) - 1047551 * (v' : ℝ) ^ 2 := by
    have hsum : ((1 + Real.sqrt 4190205 : ℝ) / 2) + ((1 - Real.sqrt 4190205) / 2) = 1 := by ring
    have hprod : ((1 + Real.sqrt 4190205 : ℝ) / 2) * ((1 - Real.sqrt 4190205) / 2) = -1047551 := by
      have hsD2 : Real.sqrt 4190205 ^ 2 = 4190205 := Real.sq_sqrt (by norm_num)
      have hq : ((1 + Real.sqrt 4190205 : ℝ) / 2) * ((1 - Real.sqrt 4190205) / 2) =
          (1 - Real.sqrt 4190205 ^ 2) / 4 := by ring
      rw [hq, hsD2]; norm_num
    rw [h1re, h1cj]
    linear_combination ((Xcoef u' v' g : ℝ) * (v' : ℝ)) * hsum + ((v' : ℝ) ^ 2) * hprod
  have hprodabs : |real_embedding_F (z' * (af : F)) * realEmbeddingConj (z' * (af : F))| = C2 := by
    rw [hN2, abs_mul]
    dsimp only [af, ag]
    rcases hdet with hs1 | hs1
    · rw [hs1]
      simp [hC2_def, abs_of_pos (by exact_mod_cast haf : (0 : ℝ) < ((f.1 : ℤ) : ℝ)),
        abs_of_pos (by exact_mod_cast hag : (0 : ℝ) < ((g.1 : ℤ) : ℝ))]
      ring
    · rw [hs1]
      simp [hC2_def, abs_neg, abs_of_pos (by exact_mod_cast haf : (0 : ℝ) < ((f.1 : ℤ) : ℝ)),
        abs_of_pos (by exact_mod_cast hag : (0 : ℝ) < ((g.1 : ℤ) : ℝ))]
      ring
  have habsne : |real_embedding_F (z' * (af : F))| ≠ 0 := by
    intro hc; rw [hc] at hb1; exact absurd hb1 (not_le.mpr (Real.sqrt_pos.mpr hC2pos))
  have habspos : (0 : ℝ) < |real_embedding_F (z' * (af : F))| :=
    lt_of_le_of_ne (abs_nonneg _) (Ne.symm habsne)
  have hdiv : |realEmbeddingConj (z' * (af : F))| =
      C2 / |real_embedding_F (z' * (af : F))| := by
    rw [eq_div_iff habsne]
    have hsplit := hprodabs
    rw [abs_mul] at hsplit
    rw [mul_comm]
    exact hsplit
  have hb3 : |realEmbeddingConj (z' * (af : F))| ≤ Real.sqrt C2 := by
    calc |realEmbeddingConj (z' * (af : F))|
        = C2 / |real_embedding_F (z' * (af : F))| := hdiv
      _ ≤ Real.sqrt C2 := by
          rw [div_le_iff₀ habspos]
          calc C2 = Real.sqrt C2 * Real.sqrt C2 := (Real.mul_self_sqrt hC2pos.le).symm
            _ ≤ Real.sqrt C2 * |real_embedding_F (z' * (af : F))| :=
                  mul_le_mul_of_nonneg_left hb1 (Real.sqrt_nonneg C2)
  have hdreal : real_embedding_F (z' * (af : F)) - realEmbeddingConj (z' * (af : F)) =
      (v' : ℝ) * Real.sqrt 4190205 := by
    rw [h1re, h1cj]; ring
  have hvsqrt : |(v' : ℝ)| * Real.sqrt 4190205 ≤
      |real_embedding_F (z' * (af : F))| + |realEmbeddingConj (z' * (af : F))| := by
    have h1 : |(v' : ℝ)| * Real.sqrt 4190205 =
        |real_embedding_F (z' * (af : F)) - realEmbeddingConj (z' * (af : F))| := by
      rw [hdreal, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    rw [h1]
    have h2 := abs_add_le (real_embedding_F (z' * (af : F))) (-realEmbeddingConj (z' * (af : F)))
    rw [← sub_eq_add_neg, abs_neg] at h2
    exact h2
  have heps1 : epsilonReal 2048 + 1 = (2049 + Real.sqrt 4190205) / 2 := by
    rw [epsReal_2048_val]; ring
  set S : ℕ := Nat.sqrt (f.1 * g.1)
  have hSlt : f.1 * g.1 < (S + 1) * (S + 1) :=
    (Nat.sqrt_lt (m := f.1 * g.1) (n := S + 1)).mp (Nat.lt_succ_self S)
  have hC2ltZ : af * ag < ((S : ℤ) + 1) ^ 2 := by
    have h1 : af * ag = ((f.1 * g.1 : ℕ) : ℤ) := by
      dsimp only [af, ag]; push_cast; ring
    have h2 : ((S : ℤ) + 1) ^ 2 = (((S + 1) * (S + 1) : ℕ) : ℤ) := by push_cast; ring
    rw [h1, h2]
    exact_mod_cast hSlt
  have hC2lt : C2 < ((S : ℝ) + 1) ^ 2 := by
    rw [hC2_def]
    exact_mod_cast hC2ltZ
  have hsqrtC2lt : Real.sqrt C2 < (S : ℝ) + 1 := by
    calc Real.sqrt C2 < Real.sqrt (((S : ℝ) + 1) ^ 2) :=
          Real.sqrt_lt_sqrt hC2pos.le hC2lt
      _ = (S : ℝ) + 1 := Real.sqrt_sq (by positivity)
  have hSle : (S : ℝ) ≤ 2045 := by
    have hfg : f.1 * g.1 ≤ 2045 * 2045 := Nat.mul_le_mul hf2045 hg2045
    have hS : S ≤ Nat.sqrt (2045 * 2045) := Nat.sqrt_le_sqrt hfg
    have h2045 : Nat.sqrt (2045 * 2045) = 2045 := Nat.sqrt_eq 2045
    rw [h2045] at hS
    exact_mod_cast hS
  have hsqrt_gt : (2046.9 : ℝ) < Real.sqrt 4190205 := by
    calc (2046.9 : ℝ) = Real.sqrt ((2046.9 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ < Real.sqrt 4190205 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hkeyS : |(v' : ℝ)| * Real.sqrt 4190205 < ((S : ℝ) + 3) * Real.sqrt 4190205 := by
    have h1 : |(v' : ℝ)| * Real.sqrt 4190205 < Real.sqrt C2 * (epsilonReal 2048 + 1) := by
      calc |(v' : ℝ)| * Real.sqrt 4190205
          ≤ |real_embedding_F (z' * (af : F))| + |realEmbeddingConj (z' * (af : F))| := hvsqrt
        _ < Real.sqrt C2 * epsilonReal 2048 + Real.sqrt C2 := by linarith
        _ = Real.sqrt C2 * (epsilonReal 2048 + 1) := by ring
    have hepsPos : 0 < epsilonReal 2048 + 1 := by rw [heps1]; positivity
    have h2 : Real.sqrt C2 * (epsilonReal 2048 + 1) <
        ((S : ℝ) + 1) * ((2049 + Real.sqrt 4190205) / 2) := by
      rw [← heps1]
      exact mul_lt_mul_of_pos_right hsqrtC2lt hepsPos
    have hS0 : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
    have h3 : ((S : ℝ) + 1) * ((2049 + Real.sqrt 4190205) / 2) <
        ((S : ℝ) + 3) * Real.sqrt 4190205 := by
      nlinarith [hSle, hsqrt_gt, hS0]
    linarith
  have hvabsS : |(v' : ℝ)| < (S : ℝ) + 3 :=
    lt_of_mul_lt_mul_right hkeyS (Real.sqrt_nonneg 4190205)
  have hvnat : v'.natAbs ≤ S + 2 := by
    have hcast : ((v'.natAbs : ℤ) : ℝ) = |(v' : ℝ)| := by
      rw [← Int.cast_abs]; simp
    have hltR : ((v'.natAbs : ℤ) : ℝ) < ((S + 3 : ℤ) : ℝ) := by
      rw [hcast]; push_cast; exact hvabsS
    have hltZ : (v'.natAbs : ℤ) < (S + 3 : ℤ) := Int.cast_lt.mp hltR
    omega
  have hR : (Xcoef u' v' g : ℝ) ^ 2 + (Xcoef u' v' g : ℝ) * (v' : ℝ) -
      1047551 * (v' : ℝ) ^ 2 = (s : ℝ) * (ag : ℝ) * (af : ℝ) := by
    rw [← hN1, ← hN2]
  have hnormZ : Xcoef u' v' g ^ 2 + Xcoef u' v' g * v' - 1047551 * v' ^ 2 = s * (af * ag) := by
    have hkey : ((Xcoef u' v' g ^ 2 + Xcoef u' v' g * v' - 1047551 * v' ^ 2 : ℤ) : ℝ) =
        ((s * (af * ag) : ℤ) : ℝ) := by
      rw [Int.cast_sub, Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_mul,
        Int.cast_pow, Int.cast_mul, Int.cast_mul, Int.cast_ofNat,
        mul_comm (af : ℝ) (ag : ℝ), ← mul_assoc]
      exact hR
    exact Int.cast_injective hkey
  have hW : (2 * Xcoef u' v' g + v') ^ 2 = 4190205 * v' ^ 2 + 4 * s * (af * ag) := by
    calc (2 * Xcoef u' v' g + v') ^ 2
        = 4 * (Xcoef u' v' g ^ 2 + Xcoef u' v' g * v' - 1047551 * v' ^ 2) +
          4190205 * v' ^ 2 := by ring
      _ = 4 * s * (af * ag) + 4190205 * v' ^ 2 := by rw [hnormZ]; ring
      _ = 4190205 * v' ^ 2 + 4 * s * (af * ag) := by ring
  have hdvd1 : ag ∣ Xcoef u' v' g - v' * Bg := by
    refine ⟨u', ?_⟩
    rw [Xcoef, Bcoef]
    dsimp only [ag, Bg]
    ring
  have hdvdW : af ∣ Xcoef u' v' g + v' * (Bf + 1) := ⟨t', heq2r⟩
  have hdvdX : af ∣ Xcoef u' v' g * Bf + 1047551 * v' := ⟨Xcoef w' t' g, heq1r⟩
  have hdvd2 : ag ∣ (Xcoef u' v' g * Bf + 1047551 * v') / af -
      ((Xcoef u' v' g + v' * (Bf + 1)) / af) * Bg := by
    rw [heq2r, heq1r, Int.mul_ediv_cancel_left t' haf0, Int.mul_ediv_cancel_left (Xcoef w' t' g) haf0]
    refine ⟨w', ?_⟩
    rw [Xcoef, Bcoef]
    dsimp only [ag, Bg]
    ring
  simp only [hasBoundedGeneratorTight, List.any_eq_true]
  refine ⟨v'.natAbs, List.mem_range.mpr (Nat.lt_succ_of_le hvnat), ?_⟩
  rcases le_or_gt 0 v' with hv0 | hv0
  · have hnv : ((v'.natAbs : ℕ) : ℤ) = v' := Int.natAbs_of_nonneg hv0
    refine ⟨Xcoef u' v' g, ?_, ?_⟩
    · rw [hnv]
      simp only [candidateX, List.mem_append]
      obtain hs1 | hs1 := hdet
      · left
        rw [hs1] at hW
        have hvpos : 0 ≤ 4190205 * v' ^ 2 + 4 * af * ag := by
          linarith [hW, sq_nonneg (2 * Xcoef u' v' g + v')]
        rw [if_neg (by omega)]
        exact roots_mem_aux v' (Xcoef u' v' g) _ hvpos (by linear_combination hW)
      · right
        rw [hs1] at hW
        have hvneg : 0 ≤ 4190205 * v' ^ 2 - 4 * af * ag := by
          linarith [hW, sq_nonneg (2 * Xcoef u' v' g + v')]
        rw [if_neg (by omega)]
        exact roots_mem_aux v' (Xcoef u' v' g) _ hvneg (by linear_combination hW)
    · rw [hnv]
      simp only [checkRootDiv]
      rw [if_pos hdvd1, if_pos ⟨hdvdW, hdvdX⟩, decide_eq_true_eq]
      exact hdvd2
  · have hnv : ((v'.natAbs : ℕ) : ℤ) = -v' := Int.natAbs_of_neg hv0
    refine ⟨-Xcoef u' v' g, ?_, ?_⟩
    · rw [hnv]
      simp only [candidateX, List.mem_append]
      have hWneg : (2 * (-Xcoef u' v' g) + (-v')) ^ 2 =
          4190205 * (-v') ^ 2 + 4 * s * (af * ag) := by
        calc (2 * (-Xcoef u' v' g) + (-v')) ^ 2
            = (2 * Xcoef u' v' g + v') ^ 2 := by ring
          _ = 4190205 * v' ^ 2 + 4 * s * (af * ag) := hW
          _ = 4190205 * (-v') ^ 2 + 4 * s * (af * ag) := by ring
      obtain hs1 | hs1 := hdet
      · left
        rw [hs1] at hWneg
        have hvpos : 0 ≤ 4190205 * (-v') ^ 2 + 4 * af * ag := by
          linarith [hWneg, sq_nonneg (2 * (-Xcoef u' v' g) + (-v'))]
        rw [if_neg (by omega)]
        exact roots_mem_aux (-v') (-Xcoef u' v' g) _ hvpos (by linear_combination hWneg)
      · right
        rw [hs1] at hWneg
        have hvneg : 0 ≤ 4190205 * (-v') ^ 2 - 4 * af * ag := by
          linarith [hWneg, sq_nonneg (2 * (-Xcoef u' v' g) + (-v'))]
        rw [if_neg (by omega)]
        exact roots_mem_aux (-v') (-Xcoef u' v' g) _ hvneg (by linear_combination hWneg)
    · rw [hnv]
      simp only [checkRootDiv]
      have hd1n : ag ∣ (-Xcoef u' v' g) - (-v') * Bg := by
        rw [show (-Xcoef u' v' g) - (-v') * Bg = -(Xcoef u' v' g - v' * Bg) by ring]
        exact dvd_neg.mpr hdvd1
      have hdWn : af ∣ (-Xcoef u' v' g) + (-v') * (Bf + 1) := by
        rw [show (-Xcoef u' v' g) + (-v') * (Bf + 1) = -(Xcoef u' v' g + v' * (Bf + 1)) by ring]
        exact dvd_neg.mpr hdvdW
      have hdXn : af ∣ (-Xcoef u' v' g) * Bf + 1047551 * (-v') := by
        rw [show (-Xcoef u' v' g) * Bf + 1047551 * (-v') =
          -(Xcoef u' v' g * Bf + 1047551 * v') by ring]
        exact dvd_neg.mpr hdvdX
      rw [if_pos hd1n, if_pos ⟨hdWn, hdXn⟩, decide_eq_true_eq]
      rw [show (-Xcoef u' v' g) * Bf + 1047551 * (-v') = -(af * Xcoef w' t' g) by linarith [heq1r]]
      rw [show (-Xcoef u' v' g) + (-v') * (Bf + 1) = -(af * t') by linarith [heq2r]]
      rw [show -(af * Xcoef w' t' g) = af * (-Xcoef w' t' g) by ring]
      rw [show -(af * t') = af * (-t') by ring]
      rw [Int.mul_ediv_cancel_left (-Xcoef w' t' g) haf0, Int.mul_ediv_cancel_left (-t') haf0]
      refine ⟨-w', ?_⟩
      rw [Xcoef, Bcoef]
      dsimp only [ag, Bg]
      ring

private lemma prime_409 : Fact (Nat.Prime 409) := ⟨by decide⟩
private lemma prime_683 : Fact (Nat.Prime 683) := ⟨by decide⟩

private lemma pow204Mod409_cast (a : Nat) :
    ((pow204Mod409 a : Nat) : ZMod 409) = (a : ZMod 409) ^ 204 := by
  unfold pow204Mod409
  dsimp only
  simp only [ZMod.natCast_mod, Nat.cast_mul]
  ring

private lemma pow341Mod683_cast (a : Nat) :
    ((pow341Mod683 a : Nat) : ZMod 683) = (a : ZMod 683) ^ 341 := by
  unfold pow341Mod683
  dsimp only
  simp only [ZMod.natCast_mod, Nat.cast_mul]
  ring

private lemma pow204Mod409_eq_one (u r : Nat) (hu : u % 409 ≠ 0)
    (hr : (r * r) % 409 = u % 409) : pow204Mod409 (u % 409) = 1 := by
  haveI := prime_409
  have hru : ((r : ZMod 409)) ^ 2 = (u : ZMod 409) := by
    have h1 : ((r * r : Nat) : ZMod 409) = (u : ZMod 409) :=
      (ZMod.natCast_eq_natCast_iff' (r * r) u 409).2 hr
    simpa [pow_two, Nat.cast_mul] using h1
  have hu0 : (u : ZMod 409) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hu (Nat.mod_eq_zero_of_dvd h0)
  have hr0 : (r : ZMod 409) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hru
    exact hu0 hru.symm
  have hflt : (r : ZMod 409) ^ 408 = 1 := ZMod.pow_card_sub_one_eq_one hr0
  have hcast : ((pow204Mod409 (u % 409) : Nat) : ZMod 409) = ((1 : Nat) : ZMod 409) := by
    calc ((pow204Mod409 (u % 409) : Nat) : ZMod 409)
        = ((u % 409 : Nat) : ZMod 409) ^ 204 := pow204Mod409_cast (u % 409)
      _ = (u : ZMod 409) ^ 204 := by rw [ZMod.natCast_mod]
      _ = ((r : ZMod 409) ^ 2) ^ 204 := by rw [hru]
      _ = (r : ZMod 409) ^ 408 := by ring
      _ = 1 := hflt
      _ = ((1 : Nat) : ZMod 409) := by norm_num
  have hmod : pow204Mod409 (u % 409) % 409 = 1 % 409 :=
    (ZMod.natCast_eq_natCast_iff' _ 1 409).1 hcast
  have hlt : pow204Mod409 (u % 409) < 409 := by
    unfold pow204Mod409
    exact Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt hlt] at hmod
  simpa using hmod

private lemma pow341Mod683_eq_one (u r : Nat) (hu : u % 683 ≠ 0)
    (hr : (r * r) % 683 = u % 683) : pow341Mod683 (u % 683) = 1 := by
  haveI := prime_683
  have hru : ((r : ZMod 683)) ^ 2 = (u : ZMod 683) := by
    have h1 : ((r * r : Nat) : ZMod 683) = (u : ZMod 683) :=
      (ZMod.natCast_eq_natCast_iff' (r * r) u 683).2 hr
    simpa [pow_two, Nat.cast_mul] using h1
  have hu0 : (u : ZMod 683) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact hu (Nat.mod_eq_zero_of_dvd h0)
  have hr0 : (r : ZMod 683) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hru
    exact hu0 hru.symm
  have hflt : (r : ZMod 683) ^ 682 = 1 := ZMod.pow_card_sub_one_eq_one hr0
  have hcast : ((pow341Mod683 (u % 683) : Nat) : ZMod 683) = ((1 : Nat) : ZMod 683) := by
    calc ((pow341Mod683 (u % 683) : Nat) : ZMod 683)
        = ((u % 683 : Nat) : ZMod 683) ^ 341 := pow341Mod683_cast (u % 683)
      _ = (u : ZMod 683) ^ 341 := by rw [ZMod.natCast_mod]
      _ = ((r : ZMod 683) ^ 2) ^ 341 := by rw [hru]
      _ = (r : ZMod 683) ^ 682 := by ring
      _ = 1 := hflt
      _ = ((1 : Nat) : ZMod 683) := by norm_num
  have hmod : pow341Mod683 (u % 683) % 683 = 1 % 683 :=
    (ZMod.natCast_eq_natCast_iff' _ 1 683).1 hcast
  have hlt : pow341Mod683 (u % 683) < 683 := by
    unfold pow341Mod683
    exact Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt hlt] at hmod
  simpa using hmod

private lemma mod3_sq (t : Nat) : (t * t) % 3 = 0 ∨ (t * t) % 3 = 1 := by
  have h : ∀ k : Nat, k < 3 → (k * k) % 3 = 0 ∨ (k * k) % 3 = 1 := by decide
  have hm : (t * t) % 3 = ((t % 3) * (t % 3)) % 3 := by rw [Nat.mul_mod]
  rw [hm]
  exact h (t % 3) (Nat.mod_lt t (by decide))

private lemma mod5_sq (t : Nat) :
    (t * t) % 5 = 0 ∨ (t * t) % 5 = 1 ∨ (t * t) % 5 = 4 := by
  have h : ∀ k : Nat, k < 5 → (k * k) % 5 = 0 ∨ (k * k) % 5 = 1 ∨ (k * k) % 5 = 4 := by decide
  have hm : (t * t) % 5 = ((t % 5) * (t % 5)) % 5 := by rw [Nat.mul_mod]
  rw [hm]
  exact h (t % 5) (Nat.mod_lt t (by decide))

private lemma genusOkPos_of_sq (c4 n r : Nat) (h : r * r = 4190205 * n * n + c4) :
    genusOkPos c4 = true := by
  have hmod : ∀ p : Nat, 4190205 % p = 0 → (r * r) % p = c4 % p := by
    intro p hp
    rw [h, Nat.add_mod, Nat.mul_mod, Nat.mul_mod, hp]
    simp
  have h3 : (c4 % 3 == 0 || c4 % 3 == 1) = true := by
    rw [← hmod 3 (by decide)]
    rcases mod3_sq r with hm | hm <;> simp [hm]
  have h5 : (c4 % 5 == 0 || c4 % 5 == 1 || c4 % 5 == 4) = true := by
    rw [← hmod 5 (by decide)]
    rcases mod5_sq r with hm | hm | hm <;> simp [hm]
  have h409 : (c4 % 409 == 0 || pow204Mod409 (c4 % 409) == 1) = true := by
    by_cases hz : c4 % 409 = 0
    · simp [hz]
    · have hp1 := pow204Mod409_eq_one c4 r hz (hmod 409 (by decide))
      simp [hp1]
  have h683 : (c4 % 683 == 0 || pow341Mod683 (c4 % 683) == 1) = true := by
    by_cases hz : c4 % 683 = 0
    · simp [hz]
    · have hp1 := pow341Mod683_eq_one c4 r hz (hmod 683 (by decide))
      simp [hp1]
  simp [genusOkPos, h3, h5, h409, h683]

private lemma genusOkNeg_of_sq (c4 n r : Nat) (h : r * r + c4 = 4190205 * n * n) :
    genusOkNeg c4 = true := by
  have hsum : ∀ p : Nat, 4190205 % p = 0 → ((r * r) % p + c4 % p) % p = 0 := by
    intro p hp
    rw [← Nat.add_mod, h, Nat.mul_mod, Nat.mul_mod, hp]
    simp
  have hmod3 : (r * r) % 3 = (3 - c4 % 3) % 3 := by
    have hs := hsum 3 (by decide)
    have hr := Nat.mod_lt (r * r) (by decide : 0 < 3)
    have hc := Nat.mod_lt c4 (by decide : 0 < 3)
    omega
  have hmod5 : (r * r) % 5 = (5 - c4 % 5) % 5 := by
    have hs := hsum 5 (by decide)
    have hr := Nat.mod_lt (r * r) (by decide : 0 < 5)
    have hc := Nat.mod_lt c4 (by decide : 0 < 5)
    omega
  have hmod409 : (r * r) % 409 = (409 - c4 % 409) % 409 := by
    have hs := hsum 409 (by decide)
    have hr := Nat.mod_lt (r * r) (by decide : 0 < 409)
    have hc := Nat.mod_lt c4 (by decide : 0 < 409)
    omega
  have hmod683 : (r * r) % 683 = (683 - c4 % 683) % 683 := by
    have hs := hsum 683 (by decide)
    have hr := Nat.mod_lt (r * r) (by decide : 0 < 683)
    have hc := Nat.mod_lt c4 (by decide : 0 < 683)
    omega
  have h3 : (((3 - c4 % 3) % 3) == 0 || ((3 - c4 % 3) % 3) == 1) = true := by
    rw [← hmod3]; rcases mod3_sq r with hm | hm <;> simp [hm]
  have h5 : (((5 - c4 % 5) % 5) == 0 || ((5 - c4 % 5) % 5) == 1 || ((5 - c4 % 5) % 5) == 4) = true := by
    rw [← hmod5]; rcases mod5_sq r with hm | hm | hm <;> simp [hm]
  have h409 : (((409 - c4 % 409) % 409) == 0 || pow204Mod409 ((409 - c4 % 409) % 409) == 1) = true := by
    set u := (409 - c4 % 409) % 409
    have hu : u % 409 = u := Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    by_cases hz : u = 0
    · simp [hz]
    · have hp1 := pow204Mod409_eq_one u r (by rw [hu]; exact hz) (by rw [hu, hmod409])
      rw [hu] at hp1
      simp [hp1]
  have h683 : (((683 - c4 % 683) % 683) == 0 || pow341Mod683 ((683 - c4 % 683) % 683) == 1) = true := by
    set u := (683 - c4 % 683) % 683
    have hu : u % 683 = u := Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
    by_cases hz : u = 0
    · simp [hz]
    · have hp1 := pow341Mod683_eq_one u r (by rw [hu]; exact hz) (by rw [hu, hmod683])
      rw [hu] at hp1
      simp [hp1]
  simp [genusOkNeg, h3, h5, h409, h683]

private lemma checkSquare_of_sq (af ag Bf Bg : ℤ) (nNat vNat : Nat) (X : ℤ)
    (hsq : (2 * X + (nNat : ℤ)) ^ 2 = (vNat : ℤ))
    (hdiv : checkRootDiv af ag Bf Bg (nNat : ℤ) X = true) :
    checkSquare af ag Bf Bg nNat vNat = true := by
  set rNat := (2 * X + (nNat : ℤ)).natAbs
  have hrZ : (rNat : ℤ) * (rNat : ℤ) = (vNat : ℤ) := by
    rcases Int.natAbs_eq (2 * X + (nNat : ℤ)) with he | he
    · have h1 : (rNat : ℤ) = 2 * X + (nNat : ℤ) := he.symm
      rw [h1, ← pow_two, hsq]
    · have h1 : (rNat : ℤ) = -(2 * X + (nNat : ℤ)) := by
        have hneg := congrArg Neg.neg he.symm
        simpa using hneg
      rw [h1]
      calc (-(2 * X + (nNat : ℤ))) * (-(2 * X + (nNat : ℤ)))
          = (2 * X + (nNat : ℤ)) ^ 2 := by ring
        _ = (vNat : ℤ) := hsq
  have hrNat : rNat * rNat = vNat := by exact_mod_cast hrZ
  have hsqMod := isSqModFast_of_sq vNat rNat hrNat
  have hbsq : bsqrt vNat = rNat := by
    rw [bsqrt_eq, ← hrNat]
    exact Nat.sqrt_eq rNat
  unfold checkSquare
  rw [hsqMod]
  rw [if_neg (by decide : ¬((!true) = true))]
  dsimp only
  rw [hbsq]
  have hrneq : (rNat * rNat != vNat) = false := by rw [hrNat]; simp
  rw [if_neg (by rw [hrneq]; decide)]
  rcases Int.natAbs_eq (2 * X + (nNat : ℤ)) with he | he
  · have hsum : 2 * X + (nNat : ℤ) = (rNat : ℤ) := he
    have hm1 : ((-(nNat : ℤ) - (rNat : ℤ)) % 2 != 0) = false := by
      have hz : (-(nNat : ℤ) - (rNat : ℤ)) % 2 = 0 := by omega
      rw [hz]; decide
    have hm2 : ((-(nNat : ℤ) + (rNat : ℤ)) % 2 != 0) = false := by
      have hz : (-(nNat : ℤ) + (rNat : ℤ)) % 2 = 0 := by omega
      rw [hz]; decide
    rw [if_neg (by rw [hm1]; decide), if_neg (by rw [hm2]; decide)]
    have hXeq : (-(nNat : ℤ) + (rNat : ℤ)) / 2 = X := by omega
    rw [hXeq, hdiv, Bool.or_true]
  · have hsum : 2 * X + (nNat : ℤ) = -(rNat : ℤ) := by
      have hneg := congrArg Neg.neg he
      linarith
    have hm1 : ((-(nNat : ℤ) - (rNat : ℤ)) % 2 != 0) = false := by
      have hz : (-(nNat : ℤ) - (rNat : ℤ)) % 2 = 0 := by omega
      rw [hz]; decide
    have hm2 : ((-(nNat : ℤ) + (rNat : ℤ)) % 2 != 0) = false := by
      have hz : (-(nNat : ℤ) + (rNat : ℤ)) % 2 = 0 := by omega
      rw [hz]; decide
    rw [if_neg (by rw [hm1]; decide), if_neg (by rw [hm2]; decide)]
    have hXeq : (-(nNat : ℤ) - (rNat : ℤ)) / 2 = X := by omega
    rw [hXeq, hdiv, Bool.true_or]

private lemma scanPos_of_exists (af ag Bf Bg : ℤ) (c4 : Nat) :
    ∀ rem n j : Nat, j < rem →
      checkSquare af ag Bf Bg (n + j) (4190205 * (n + j) * (n + j) + c4) = true →
      scanPos af ag Bf Bg c4 rem n (4190205 * n * n) (4190205 * (2 * n + 1)) = true
  | 0, _, j, hj, _ => by omega
  | rem + 1, n, 0, _, h => by
    simp only [scanPos, Nat.add_zero] at h ⊢
    rw [if_pos h]
  | rem + 1, n, j + 1, hj, h => by
    simp only [scanPos]
    by_cases h0 : checkSquare af ag Bf Bg n (4190205 * n * n + c4) = true
    · rw [if_pos h0]
    · rw [if_neg h0]
      have hsq : 4190205 * n * n + 4190205 * (2 * n + 1) =
          4190205 * (n + 1) * (n + 1) := by ring
      have hst : 4190205 * (2 * n + 1) + 8380410 =
          4190205 * (2 * (n + 1) + 1) := by ring
      rw [hsq, hst]
      have h' : checkSquare af ag Bf Bg ((n + 1) + j)
          (4190205 * ((n + 1) + j) * ((n + 1) + j) + c4) = true := by
        rwa [show (n + 1) + j = n + (j + 1) by omega]
      exact scanPos_of_exists af ag Bf Bg c4 rem (n + 1) j (by omega) h'

private lemma scanNeg_of_exists (af ag Bf Bg : ℤ) (c4 : Nat) :
    ∀ rem n j : Nat, j < rem →
      c4 ≤ 4190205 * (n + j) * (n + j) →
      checkSquare af ag Bf Bg (n + j) (4190205 * (n + j) * (n + j) - c4) = true →
      scanNeg af ag Bf Bg c4 rem n (4190205 * n * n) (4190205 * (2 * n + 1)) = true
  | 0, _, j, hj, _, _ => by omega
  | rem + 1, n, 0, _, hle, h => by
    simp only [scanNeg, Nat.add_zero] at hle h ⊢
    rw [if_neg (by omega), if_pos h]
  | rem + 1, n, j + 1, hj, hle, h => by
    simp only [scanNeg]
    have hsq : 4190205 * n * n + 4190205 * (2 * n + 1) =
        4190205 * (n + 1) * (n + 1) := by ring
    have hst : 4190205 * (2 * n + 1) + 8380410 =
        4190205 * (2 * (n + 1) + 1) := by ring
    have hle' : c4 ≤ 4190205 * ((n + 1) + j) * ((n + 1) + j) := by
      rwa [show (n + 1) + j = n + (j + 1) by omega]
    have h' : checkSquare af ag Bf Bg ((n + 1) + j)
        (4190205 * ((n + 1) + j) * ((n + 1) + j) - c4) = true := by
      rwa [show (n + 1) + j = n + (j + 1) by omega]
    by_cases hlt : 4190205 * n * n < c4
    · rw [if_pos hlt, hsq, hst]
      exact scanNeg_of_exists af ag Bf Bg c4 rem (n + 1) j (by omega) hle' h'
    · rw [if_neg hlt]
      by_cases h0 : checkSquare af ag Bf Bg n (4190205 * n * n - c4) = true
      · rw [if_pos h0]
      · rw [if_neg h0, hsq, hst]
        exact scanNeg_of_exists af ag Bf Bg c4 rem (n + 1) j (by omega) hle' h'

private lemma hasBoundedGeneratorTight_imp_kernel (f g : ℕ × ℕ × ℤ)
    (h : hasBoundedGeneratorTight f g = true) :
    hasBoundedGeneratorKernel f g = true := by
  simp only [hasBoundedGeneratorTight, List.any_eq_true] at h
  rcases h with ⟨nNat, hnBnd, X, hX, hdiv⟩
  rw [List.mem_range] at hnBnd
  set c4 := 4 * f.1 * g.1
  set af : ℤ := (f.1 : ℤ)
  set ag : ℤ := (g.1 : ℤ)
  set Bf : ℤ := ((f.2.1 / 2 : ℕ) : ℤ)
  set Bg : ℤ := ((g.2.1 / 2 : ℕ) : ℤ)
  set Bnd : ℕ := Nat.sqrt (f.1 * g.1) + 2
  rcases candidateX_spec af ag (nNat : ℤ) X hX with hpos | hneg
  · set vNat := 4190205 * nNat * nNat + c4
    have hvZ : (vNat : ℤ) = 4190205 * (nNat : ℤ) ^ 2 + 4 * af * ag := by
      dsimp only [vNat, c4, af, ag]; push_cast; ring
    have hsqZ : (2 * X + (nNat : ℤ)) ^ 2 = (vNat : ℤ) := by rw [hvZ]; exact hpos
    set rNat := (2 * X + (nNat : ℤ)).natAbs
    have hrNat : rNat * rNat = vNat := by
      have hrZ : (rNat : ℤ) * (rNat : ℤ) = (vNat : ℤ) := by
        rcases Int.natAbs_eq (2 * X + (nNat : ℤ)) with he | he
        · rw [← he, ← pow_two]; exact hsqZ
        · have h1 : (rNat : ℤ) = -(2 * X + (nNat : ℤ)) := by
            have hneg := congrArg Neg.neg he.symm; simpa using hneg
          rw [h1]; calc (-(2 * X + (nNat : ℤ))) * (-(2 * X + (nNat : ℤ))) = (2 * X + (nNat : ℤ)) ^ 2 := by ring
            _ = (vNat : ℤ) := hsqZ
      exact_mod_cast hrZ
    have hgen := genusOkPos_of_sq c4 nNat rNat hrNat
    have hchk := checkSquare_of_sq af ag Bf Bg nNat vNat X hsqZ hdiv
    have hscan : scanPos af ag Bf Bg c4 (Bnd + 1) 0 0 4190205 = true := by
      have h0 := scanPos_of_exists af ag Bf Bg c4 (Bnd + 1) 0 nNat hnBnd
        (by simpa [vNat] using hchk)
      simpa using h0
    unfold hasBoundedGeneratorKernel
    dsimp only
    rw [if_pos hgen, hscan, if_pos rfl]
  · have hc4leZ : (c4 : ℤ) ≤ (4190205 * nNat * nNat : ℕ) := by
      have h1 : 0 ≤ (2 * X + (nNat : ℤ)) ^ 2 := sq_nonneg _
      rw [hneg] at h1
      have h2 : (c4 : ℤ) = 4 * af * ag := by dsimp only [c4, af, ag]; push_cast; ring
      have h3 : ((4190205 * nNat * nNat : ℕ) : ℤ) = 4190205 * (nNat : ℤ) ^ 2 := by push_cast; ring
      linarith
    have hc4le : c4 ≤ 4190205 * nNat * nNat := by exact_mod_cast hc4leZ
    set vNat := 4190205 * nNat * nNat - c4
    have hvZ : (vNat : ℤ) = 4190205 * (nNat : ℤ) ^ 2 - 4 * af * ag := by
      have hsub : ((vNat : ℕ) : ℤ) = ((4190205 * nNat * nNat : ℕ) : ℤ) - (c4 : ℤ) :=
        Int.ofNat_sub hc4le
      rw [hsub]
      dsimp only [c4, af, ag]; push_cast; ring
    have hsqZ : (2 * X + (nNat : ℤ)) ^ 2 = (vNat : ℤ) := by rw [hvZ]; exact hneg
    set rNat := (2 * X + (nNat : ℤ)).natAbs
    have hrNat : rNat * rNat = vNat := by
      have hrZ : (rNat : ℤ) * (rNat : ℤ) = (vNat : ℤ) := by
        rcases Int.natAbs_eq (2 * X + (nNat : ℤ)) with he | he
        · rw [← he, ← pow_two]; exact hsqZ
        · have h1 : (rNat : ℤ) = -(2 * X + (nNat : ℤ)) := by
            have hneg := congrArg Neg.neg he.symm; simpa using hneg
          rw [h1]; calc (-(2 * X + (nNat : ℤ))) * (-(2 * X + (nNat : ℤ))) = (2 * X + (nNat : ℤ)) ^ 2 := by ring
            _ = (vNat : ℤ) := hsqZ
      exact_mod_cast hrZ
    have hsum : rNat * rNat + c4 = 4190205 * nNat * nNat := by omega
    have hgen := genusOkNeg_of_sq c4 nNat rNat hsum
    have hchk := checkSquare_of_sq af ag Bf Bg nNat vNat X hsqZ hdiv
    have hscan : scanNeg af ag Bf Bg c4 (Bnd + 1) 0 0 4190205 = true := by
      have h0 := scanNeg_of_exists af ag Bf Bg c4 (Bnd + 1) 0 nNat hnBnd
        (by simpa using hc4le) (by simpa [vNat] using hchk)
      simpa using h0
    unfold hasBoundedGeneratorKernel
    dsimp only
    rw [if_pos hgen, hscan]
    cases (if genusOkPos c4 then scanPos af ag Bf Bg c4 (Bnd + 1) 0 0 4190205 else false) <;> rfl

theorem no_bounded_generator_between_distinct_cycles :
    ∀ f ∈ cycleReps, ∀ g ∈ cycleReps,
      cycleMin f ≠ cycleMin g → hasBoundedGenerator f g = false := by
  intro f hf g hg hne
  have hf' : f ∈ reducedForms.map cycleMin := by
    simpa only [cycleReps, List.mem_toFinset] using hf
  have hg' : g ∈ reducedForms.map cycleMin := by
    simpa only [cycleReps, List.mem_toFinset] using hg
  have hfe : f ∈ eds := (mem_dedupN _ _).mpr hf'
  have hge : g ∈ eds := (mem_dedupN _ _).mpr hg'
  have h1 := masterFast
  dsimp only at h1
  simp only [Bool.and_eq_true, List.all_eq_true] at h1
  rcases h1 with ⟨hok, hpairs⟩
  have hokf : edsOk f = true := hok f hfe
  have hokg : edsOk g = true := hok g hge
  have hpf : (f, cycleMin f) ∈ eds.map (fun e => (e, cycleMin e)) :=
    List.mem_map.mpr ⟨f, hfe, rfl⟩
  have hpg : (g, cycleMin g) ∈ eds.map (fun e => (e, cycleMin e)) :=
    List.mem_map.mpr ⟨g, hge, rfl⟩
  have hp2 := hpairs (f, cycleMin f) hpf (g, cycleMin g) hpg
  simp only [decide_eq_true_eq, if_neg hne, Bool.not_eq_true'] at hp2
  cases hbg : hasBoundedGenerator f g
  · rfl
  · exfalso
    have htight := hasBoundedGenerator_imp_tight f g hokf hokg hbg
    have hkern := hasBoundedGeneratorTight_imp_kernel f g htight
    rw [hkern] at hp2
    exact absurd hp2 (by decide)

"""


def main() -> int:
    target = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_PATH
    if not target.is_file():
        print(f"ERROR: file not found: {target}", file=sys.stderr)
        return 1

    original = target.read_text(encoding="utf-8")
    lines = original.splitlines(keepends=True)
    print("First 8 lines before patch:")
    for idx, line in enumerate(lines[:8], 1):
        print(f"  {idx}: {line!r}")

    # Remove any stray lines (e.g. accidental '#...' header) before the first 'import Mathlib'.
    import_idx = None
    for idx, line in enumerate(lines):
        if line.strip() == "import Mathlib":
            import_idx = idx
            break
    if import_idx is None:
        print("ERROR: could not find 'import Mathlib'", file=sys.stderr)
        return 2

    prefix_lines = lines[:import_idx]
    if any(l.strip().startswith("#") for l in prefix_lines):
        print(f"Removing {import_idx} stray prefix line(s) before 'import Mathlib'.")
        lines = lines[import_idx:]
    updated = "".join(lines)

    top_pat = re.compile(
        r"def bsqrt \(v : Nat\) : Nat :=.*?(?=def Bcoef \(f : ℕ × ℕ × ℤ\) : ℤ :=)",
        re.DOTALL,
    )
    top_matches = top_pat.findall(updated)
    if len(top_matches) != 1:
        print(f"ERROR: expected 1 top section match, found {len(top_matches)}", file=sys.stderr)
        return 3

    updated = top_pat.sub(lambda _m: TOP_BLOCK, updated, count=1)

    audit_anchor = "/- Axiom audit:"
    if updated.count(audit_anchor) != 1:
        print("ERROR: expected 1 axiom audit anchor", file=sys.stderr)
        return 4

    if "def hasBoundedGeneratorTight " in updated:
        bot_pat = re.compile(
            r"def hasBoundedGeneratorTight .*?(?=/- Axiom audit:)",
            re.DOTALL,
        )
        if len(bot_pat.findall(updated)) != 1:
            print("ERROR: expected 1 existing bottom section match", file=sys.stderr)
            return 5
        updated = bot_pat.sub(lambda _m: BOTTOM_BLOCK, updated, count=1)
    else:
        updated = updated.replace(audit_anchor, BOTTOM_BLOCK + audit_anchor, 1)

    backup = target.with_suffix(target.suffix + ".v3.bak")
    backup.write_text(original, encoding="utf-8")
    target.write_text(updated, encoding="utf-8")

    diff = list(
        difflib.unified_diff(
            original.splitlines(keepends=True),
            updated.splitlines(keepends=True),
            fromfile=str(target),
            tofile=str(target),
        )
    )
    print(f"Patched {target} (backup saved to {backup}, diff lines: {len(diff)}).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())