#!/usr/bin/env python3
"""Patch Imscribing/Millennium/StarkClassNumberLowerBound.lean."""

from pathlib import Path
import difflib
import sys

DEFAULT_PATH = Path("Imscribing/Millennium/StarkClassNumberLowerBound.lean")

PATCHES = [
    (
        "bsqrt half-bit depth",
        r"""def bsqrt (v : Nat) : Nat :=
  let F := Nat.log2 v + 1
  bsqrtGo v F (2 ^ F) 0""",
        r"""def bsqrt (v : Nat) : Nat :=
  let F := Nat.log2 v / 2 + 1
  bsqrtGo v F (2 ^ F) 0""",
    ),
    (
        "bsqrt_eq + isSqMod QR prefilter",
        r"""theorem bsqrt_eq (v : Nat) : bsqrt v = Nat.sqrt v := by
  unfold bsqrt
  refine bsqrtGo_eq v (Nat.log2 v + 1) 0 (Nat.zero_le _) ?_
  have hlt : v < 2 ^ (Nat.log2 v + 1) := by
    rcases Nat.eq_zero_or_pos v with h0 | hpos
    · subst v
      decide
    · have hne : v ≠ 0 := ne_of_gt hpos
      have hx : ¬ (2 ^ (Nat.log2 v + 1) ≤ v) :=
        (Nat.le_log2 hne (k := Nat.log2 v + 1)).not.mp (by omega)
      omega
  exact lt_of_le_of_lt (Nat.sqrt_le_self v) hlt""",
        r"""theorem bsqrt_eq (v : Nat) : bsqrt v = Nat.sqrt v := by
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

def isSqMod (u : Nat) : Bool :=
  let m16 := u % 16
  (m16 == 0 || m16 == 1 || m16 == 4 || m16 == 9) &&
  (let m9 := u % 9; m9 == 0 || m9 == 1 || m9 == 4 || m9 == 7) &&
  (let m5 := u % 5; m5 == 0 || m5 == 1 || m5 == 4) &&
  (let m7 := u % 7; m7 == 0 || m7 == 1 || m7 == 2 || m7 == 4)

private lemma sq_mod16 : ∀ x : Nat, x < 16 →
    let m := (x * x) % 16
    (m == 0 || m == 1 || m == 4 || m == 9) = true := by decide

private lemma sq_mod9 : ∀ x : Nat, x < 9 →
    let m := (x * x) % 9
    (m == 0 || m == 1 || m == 4 || m == 7) = true := by decide

private lemma sq_mod5 : ∀ x : Nat, x < 5 →
    let m := (x * x) % 5
    (m == 0 || m == 1 || m == 4) = true := by decide

private lemma sq_mod7 : ∀ x : Nat, x < 7 →
    let m := (x * x) % 7
    (m == 0 || m == 1 || m == 2 || m == 4) = true := by decide

lemma isSqMod_of_sq (u k : Nat) (h : k * k = u) : isSqMod u = true := by
  have h16 : (u % 16 == 0 || u % 16 == 1 || u % 16 == 4 || u % 16 == 9) = true := by
    have hm : u % 16 = (k % 16 * (k % 16)) % 16 := by rw [← h, Nat.mul_mod]
    rw [hm]
    exact sq_mod16 (k % 16) (Nat.mod_lt k (by decide))
  have h9 : (u % 9 == 0 || u % 9 == 1 || u % 9 == 4 || u % 9 == 7) = true := by
    have hm : u % 9 = (k % 9 * (k % 9)) % 9 := by rw [← h, Nat.mul_mod]
    rw [hm]
    exact sq_mod9 (k % 9) (Nat.mod_lt k (by decide))
  have h5 : (u % 5 == 0 || u % 5 == 1 || u % 5 == 4) = true := by
    have hm : u % 5 = (k % 5 * (k % 5)) % 5 := by rw [← h, Nat.mul_mod]
    rw [hm]
    exact sq_mod5 (k % 5) (Nat.mod_lt k (by decide))
  have h7 : (u % 7 == 0 || u % 7 == 1 || u % 7 == 2 || u % 7 == 4) = true := by
    have hm : u % 7 = (k % 7 * (k % 7)) % 7 := by rw [← h, Nat.mul_mod]
    rw [hm]
    exact sq_mod7 (k % 7) (Nat.mod_lt k (by decide))
  simp [isSqMod, h16, h9, h5, h7]""",
    ),
    (
        "candidateXFast + candidateXFast_eq",
        r"""/-- Kernel-fast twin of `candidateX`: identical list, square-root test by a
    bounded binary search instead of `Nat.sqrt`. -/
def candidateXFast (af ag n : ℤ) : List ℤ :=
  let vpos := 4190205 * n ^ 2 + 4 * af * ag
  let vneg := 4190205 * n ^ 2 - 4 * af * ag
  let roots (v : ℤ) : List ℤ :=
    if v < 0 then []
    else
      let r := Int.ofNat (bsqrt v.natAbs)
      if r * r ≠ v then []
      else if ((-n - r) % 2 != 0) then []
      else if ((-n + r) % 2 != 0) then []
      else [(-n - r) / 2, (-n + r) / 2]
  roots vpos ++ roots vneg

theorem candidateXFast_eq (af ag n : ℤ) :
    candidateXFast af ag n = candidateX af ag n := by
  simp only [candidateXFast, candidateX, bsqrt_eq]""",
        r"""/-- Kernel-fast twin of `candidateX`: identical list, square-root test by a
    QR prefilter and bounded binary search instead of `Nat.sqrt`. -/
def candidateXFast (af ag n : ℤ) : List ℤ :=
  let vpos := 4190205 * n ^ 2 + 4 * af * ag
  let vneg := 4190205 * n ^ 2 - 4 * af * ag
  let roots (v : ℤ) : List ℤ :=
    if v < 0 then []
    else if !isSqMod v.natAbs then []
    else
      let r := Int.ofNat (bsqrt v.natAbs)
      if r * r ≠ v then []
      else if ((-n - r) % 2 != 0) then []
      else if ((-n + r) % 2 != 0) then []
      else [(-n - r) / 2, (-n + r) / 2]
  roots vpos ++ roots vneg

private lemma rootsFast_eq (n v : ℤ) :
    (if v < 0 then ([] : List ℤ)
     else if !isSqMod v.natAbs then []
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
    cases hsq : isSqMod v.natAbs
    · rw [if_pos (by decide : (!false) = true)]
      dsimp only
      by_cases hr : Int.ofNat (Nat.sqrt v.natAbs) * Int.ofNat (Nat.sqrt v.natAbs) = v
      · exfalso
        have hnat : Nat.sqrt v.natAbs * Nat.sqrt v.natAbs = v.natAbs := by
          have h1 := congrArg Int.natAbs hr
          rw [Int.natAbs_mul] at h1
          exact h1
        have htrue := isSqMod_of_sq v.natAbs (Nat.sqrt v.natAbs) hnat
        rw [hsq] at htrue
        exact Bool.false_ne_true htrue
      · rw [if_pos hr]
    · rw [if_neg (by decide : ¬(!true) = true)]

theorem candidateXFast_eq (af ag n : ℤ) :
    candidateXFast af ag n = candidateX af ag n := by
  have h1 := rootsFast_eq n (4190205 * n ^ 2 + 4 * af * ag)
  have h2 := rootsFast_eq n (4190205 * n ^ 2 - 4 * af * ag)
  exact congr (congrArg (· ++ ·) h1) h2""",
    ),
    (
        "dedupN + masterFast options + Bool.not_eq_true'",
        r"""/-- The 64 distinct cycle representatives, as a kernel-computable list. -/
def eds : List (ℕ × ℕ × ℤ) := dedupN (reducedForms.map cycleMin)

/-- The master kernel fact: across all pairs of cycle representatives,
    a bounded generator exists only inside a single cycle. -/
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
theorem masterFast :
    (eds.all (fun e1 =>
      let c1 := cycleMin e1
      eds.all (fun e2 =>
        if decide (c1 = cycleMin e2) then true else !hasBoundedGeneratorFast e1 e2)) = true) := by
  decide +kernel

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
  simp only [List.all_eq_true] at h1
  have hp2 := h1 f hfe g hge
  simp only [decide_eq_true_eq, if_neg hne, Bool.n'] at hp2
  rw [← hasBoundedGeneratorFast_eq f g]
  exact hp2""",
        r"""def beqInt (a b : ℤ) : Bool :=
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

/-- The 64 distinct cycle representatives, as a kernel-computable list. -/
def eds : List (ℕ × ℕ × ℤ) := dedupN (reducedForms.map cycleMin)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000000 in
/-- The master kernel fact: across all pairs of cycle representatives,
    a bounded generator exists only inside a single cycle. -/
theorem masterFast :
    (eds.all (fun e1 =>
      let c1 := cycleMin e1
      eds.all (fun e2 =>
        if decide (c1 = cycleMin e2) then true else !hasBoundedGeneratorFast e1 e2)) = true) := by
  decide +kernel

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
  simp only [List.all_eq_true] at h1
  have hp2 := h1 f hfe g hge
  simp only [decide_eq_true_eq, if_neg hne, Bool.not_eq_true'] at hp2
  rw [← hasBoundedGeneratorFast_eq f g]
  exact hp2""",
    ),
]


def main() -> int:
    target = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT_PATH
    if not target.is_file():
        print(f"ERROR: file not found: {target}", file=sys.stderr)
        return 1

    original = target.read_text(encoding="utf-8")
    updated = original

    for name, old, new in PATCHES:
        count = updated.count(old)
        if count != 1:
            print(
                f"ERROR: expected 1 occurrence of [{name}], found {count}",
                file=sys.stderr,
            )
            return 2
        updated = updated.replace(old, new, 1)

    backup = target.with_suffix(target.suffix + ".bak")
    backup.write_text(original, encoding="utf-8")
    target.write_text(updated, encoding="utf-8")

    diff = difflib.unified_diff(
        original.splitlines(keepends=True),
        updated.splitlines(keepends=True),
        fromfile=str(target),
        tofile=str(target),
    )
    sys.stdout.writelines(diff)
    print(f"\nPatched {target} (backup saved to {backup}).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())