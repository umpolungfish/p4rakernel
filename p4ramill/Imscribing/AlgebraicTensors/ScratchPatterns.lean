import Mathlib

/- STUBS mirroring the real file's zeta-structure -/
def sat3Side (n : ℕ) : ℕ := Nat.sqrt (n / 6)
def sat3EvalProg (n : ℕ) : List ℕ × ℕ := ([1, 2, 3], 0)
theorem sat3EvalProg_spec (n : ℕ) :
    let r := sat3EvalProg n
    True ∧ r.2 < n + sat3Side n + r.1.length ∧ r.1.length ≤ 40 * (n + 1) ^ 2 ∧ True := by
  intro r; refine ⟨trivial, ?_, ?_, trivial⟩ <;> simp [sat3EvalProg] <;> omega

def polyspaceAncilla (n : ℕ) : ℕ :=
  let s := sat3Side n; let W := 40 * (n + 1) ^ 2
  s + W + 1 + (s + 1) + s + (s + 2)

/- Test A: Fin.ext + rw (5825 pattern) -/
example (s K : ℕ) (cnt : Fin (s + 1) → Fin K) (b : Fin K → Bool)
    (ha : b (cnt (⟨0, by omega⟩ : Fin (s + 1))) = true) (i : Fin (s + 1)) (hi : i.val < 1) :
    b (cnt i) = true := by
  have hiv : i.val = 0 := by omega
  have hij : i = ⟨0, by omega⟩ := Fin.ext hiv
  rw [hij]; exact ha

/- Test A2: Fin.ext + subst -/
example (s K : ℕ) (cnt : Fin (s + 1) → Fin K) (b : Fin K → Bool)
    (ha : b (cnt (⟨0, by omega⟩ : Fin (s + 1))) = true) (i : Fin (s + 1)) (hi : i.val < 1) :
    b (cnt i) = true := by
  have hij : i = ⟨0, by omega⟩ := Fin.ext (show i.val = 0 by omega)
  subst hij; exact ha

/- Test B: update_of_ne direction (5834) -/
example (s K : ℕ) (carry : Fin s → Fin K) (h4 : Function.Injective carry) (b2 : Fin K → Bool)
    (j : Fin s) (hj : ¬(j.val = 0)) : True := by
  have hne : carry j ≠ carry (⟨0, by omega⟩ : Fin s) := fun h => hj (congrArg Fin.val (h4 h))
  have : Function.update b2 (carry (⟨0, by omega⟩ : Fin s)) false (carry j) = b2 (carry j) := by
    rw [Function.update_of_ne hne]
  trivial

/- Test C: set + rw pattern asymmetry (6100 style: unapplied pattern) -/
def Ld (K n : ℕ) (b : Fin K → Bool) : Fin K → Bool :=
  fun i => if h : n ≤ i.val ∧ i.val < n + 3 then true else b i

example (K n : ℕ) (b : Fin K → Bool) (i : ℕ) (hi : ¬(n ≤ i ∧ i < n + 3)) (hiK : i < K) :
    True := by
  set b1 := Ld K n b with hb1_def
  have hb1 : Ld K n b = fun i => if h : n ≤ i.val ∧ i.val < n + 3 then true else b i := rfl
  rw [← hb1_def] at hb1
  have h1 : b1 ⟨i, by omega⟩ = b ⟨i, by omega⟩ := by
    rw [hb1]; simp [hi]
  have h2 : (if h : i < K then b1 ⟨i, h⟩ else false) = b ⟨i, by omega⟩ := by
    simp [show i < K by omega, hb1, hi]
  trivial

/- Test C2: set + rw pattern (6110 style: applied pattern) -/
example (K n : ℕ) (b : Fin K → Bool) (j : Fin K) : True := by
  set b2 := Ld K n b with hb2_def
  have hpr : ∀ j : Fin K, Ld K n b j = b j := fun j => by simp [Ld]
  have : b2 j = b j := by rw [hpr j]
  trivial

/- Test D: dsimp at False through lets (6004/6064 copyC) -/
example (n : ℕ) : True := by
  let s := sat3Side n
  let W := 40 * (n + 1) ^ 2
  let a := polyspaceAncilla n
  let K := n + a + 1
  let r0 := sat3EvalProg n
  have hsp0 := sat3EvalProg_spec n
  let ctrl : Fin K := ⟨n + s + W, by dsimp [K, a, polyspaceAncilla]; omega⟩
  let out0 : Fin K := ⟨r0.2, by have := hsp0.2.1; have := hsp0.2.2.1; dsimp [K, a, polyspaceAncilla]; omega⟩
  have hcontra : False := by
    have this : out0.val = ctrl.val := rfl
    have := hsp0.2.1; have := hsp0.2.2.1
    dsimp [ctrl, out0, W] at this
    omega
  exact absurd trivial (fun _ => hcontra)

/- Test E: omega zeta for hibound (6122) -/
example (n : ℕ) (A : ℕ) (hA : n + sat3Side n + 40 * (n + 1) ^ 2 ≤ A) :
    n + sat3Side n + (sat3EvalProg n).1.length ≤ A := by
  let s := sat3Side n
  let W := 40 * (n + 1) ^ 2
  let a := polyspaceAncilla n
  let K := n + a + 1
  let r0 := sat3EvalProg n
  have hsp0 := sat3EvalProg_spec n
  have hibound : n + s + r0.1.length ≤ A := by have := hsp0.2.2.1; omega
  exact hibound

/- Test F: out0 omega with dsimp (5993) -/
example (n : ℕ) : True := by
  let s := sat3Side n
  let W := 40 * (n + 1) ^ 2
  let a := polyspaceAncilla n
  let K := n + a + 1
  let r0 := sat3EvalProg n
  have hsp0 := sat3EvalProg_spec n
  let out0 : Fin K := ⟨r0.2, by have := hsp0.2.1; have := hsp0.2.2.1; dsimp [K, a, polyspaceAncilla]; omega⟩
  trivial

/- Test G: hK_or (6071) -/
def foldOr (off : ℕ) (idxs : List ℕ) : List ℕ × ℕ := (idxs, off + idxs.length + 1)
theorem foldOr_length (off : ℕ) (idxs : List ℕ) : (foldOr off idxs).1.length = idxs.length + 1 := rfl

example (n : ℕ) : True := by
  let s := sat3Side n
  let W := 40 * (n + 1) ^ 2
  let a := polyspaceAncilla n
  let K := n + a + 1
  let cnt : Fin (s + 1) → Fin K := fun j => ⟨n + s + W + 1 + j.val, by dsimp [K, a, polyspaceAncilla]; omega⟩
  let orOff := n + s + W + 1 + (s + 1) + s
  let rOr := foldOr orOff ((List.finRange (s + 1)).map fun j => (cnt j).val)
  have hK_or : orOff + rOr.1.length ≤ K := by
    have h2 : rOr.1.length = s + 2 := by simp [rOr, foldOr_length]; omega
    rw [h2]; dsimp [orOff, K, a, polyspaceAncilla]; omega
  trivial

/- Test H: squeeze_zero + const_mul (6288) -/
example (d : ℕ) : True := by
  have h0 := tendsto_pow_const_div_const_pow_of_one_lt (2 * d) (by norm_num : (1 : ℝ) < 2)
  have hscaled : Filter.Tendsto (fun m : ℕ => ((8 : ℝ) ^ d) * ((m : ℝ) ^ (2 * d) / (2 : ℝ) ^ m)) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using h0.const_mul ((8 : ℝ) ^ d)
  have hgoal : Filter.Tendsto (fun m : ℕ => ((7 * (m : ℝ) ^ 2 + 1) ^ d) / (2 : ℝ) ^ m) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun m => by positivity) (fun m hm => ?_) hscaled
    dsimp
    calc (7 * (m : ℝ) ^ 2 + 1) ^ d / (2 : ℝ) ^ m
        ≤ (8 : ℝ) ^ d * (m : ℝ) ^ (2 * d) / (2 : ℝ) ^ m := div_le_div_of_nonneg_right hm (by positivity)
      _ = (8 : ℝ) ^ d * ((m : ℝ) ^ (2 * d) / (2 : ℝ) ^ m) := (mul_div_assoc' _ _ _).symm
  trivial

/- Test I: revGateBounded iota -/
inductive RG (K : ℕ) where
  | x : Fin K → RG K
  | cnot : (c t : Fin K) → c ≠ t → RG K
  | ccnot : (c₁ c₂ t : Fin K) → c₁ ≠ c₂ → c₁ ≠ t → c₂ ≠ t → RG K

private def rgBounded (B : ℕ) : {k : ℕ} → RG k → Prop
  | _, .x t => t.val < B
  | _, .cnot c t _ => c.val < B ∧ t.val < B
  | _, .ccnot c₁ c₂ t _ _ _ => c₁.val < B ∧ c₂.val < B ∧ t.val < B

example (K n : ℕ) (t : Fin K) : rgBounded (n + 1) (RG.x t) := by
  dsimp [rgBounded]; omega

example (K n : ℕ) (c t : Fin K) (h : c ≠ t) : rgBounded (n + 1) (RG.cnot c t h) := by
  dsimp [rgBounded]; exact ⟨by omega, by omega⟩

/- Test J: hb3_eq false-case -/
example (K : ℕ) (b2 : Fin K → Bool) (c : Fin K) (hbc : b2 c = false) :
    b2 = Function.update b2 c false := by
  rw [← hbc]; exact (Function.update_eq_self c b2).symm

/- Test J2: hb3_eq true-case -/
example (K : ℕ) (b2 : Fin K → Bool) (c : Fin K) (hbc : b2 c = false) :
    Function.update b2 c true = Function.update b2 c true := by
  simp [Function.update_eq_self, hbc]

/- Test K: hcongr neg case (6120) -/
example (K : ℕ) (u v : Fin K → Bool) (o : ℕ) (g : Fin K → Bool → Bool)
    (hg : g u = g v) (h : ∀ i < o, u i = v i) (w : Fin K) (hj : ∀ j : Fin K, j = ⟨o, by omega⟩ ∨ True) : True := by
  have : Function.update u ⟨o, by omega⟩ (g u) w = Function.update v ⟨o, by omega⟩ (g v) w := by
    by_cases hjo : w = ⟨o, by omega⟩
    · subst hjo; simp [hg]
    · rw [Function.update_of_ne hjo, Function.update_of_ne hjo]
      exact h w (by omega)
  trivial

/- Test L: rwa mul_assoc (6297) -/
example (c m d : ℕ) (hc : (0:ℝ) < (c:ℝ) + 1) (hdist : ((7 * (m:ℝ)^2 + 1)^d) / (2:ℝ)^m < ((c:ℝ)+1)⁻¹) :
    ((c:ℝ) + 1) * ((7 * (m:ℝ)^2 + 1)^d) < (2:ℝ)^m := by
  have := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity : (0:ℝ) < (2:ℝ)^m)).mp hdist) hc
  rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at this

/- Test M: hle_c (6298-6302) -/
example (c m d : ℕ) :
    (c:ℝ) * ((6 * (m:ℝ) * m + 1)^d) < ((c:ℝ) + 1) * ((7 * (m:ℝ)^2 + 1)^d) := by
  have hsq : (6:ℝ) * (m:ℝ) * m = 6 * (m:ℝ)^2 := by ring
  rw [hsq]
  have h2 : (6 * (m:ℝ)^2 + 1)^d ≤ (7 * (m:ℝ)^2 + 1)^d :=
    pow_le_pow_left₀ (by positivity) (by linarith [show 0 ≤ (m:ℝ)^2 by positivity]) d
  have hpos : (0:ℝ) < (7 * (m:ℝ)^2 + 1)^d := by positivity
  have hsplit : ((c:ℝ) + 1) * ((7 * (m:ℝ)^2 + 1)^d) = (c:ℝ) * ((7 * (m:ℝ)^2 + 1)^d) + (7 * (m:ℝ)^2 + 1)^d := by ring
  have hmono : (c:ℝ) * ((6 * (m:ℝ)^2 + 1)^d) ≤ (c:ℝ) * ((7 * (m:ℝ)^2 + 1)^d) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/- Test N: exact_mod_cast (6302) -/
example (c m d : ℕ) (h1 : (c:ℝ) * ((6 * (m:ℝ) * m + 1)^d) < ((c:ℝ) + 1) * ((7 * (m:ℝ)^2 + 1)^d))
    (h2 : ((c:ℝ) + 1) * ((7 * (m:ℝ)^2 + 1)^d) < (2:ℝ)^m) :
    c * (6 * m * m + 1)^d < 2^m := by
  exact_mod_cast lt_trans h1 h2

/- Test O: hpoly beta ascription (6306) -/
example (c d M : ℕ) (hpoly : ∀ n : ℕ, (fun n => 2 ^ sat3Side n) n ≤ c * (n + 1) ^ d)
    (hM : ∀ m ≥ M, c * (6 * m * m + 1)^d < 2^m) : False := by
  have hle : 2 ^ sat3Side (6 * (M + 1) * (M + 1)) ≤ c * (6 * (M + 1) * (M + 1) + 1)^d := hpoly _
  rw [sat3Side_of_six_mul_sq_test] at hle
  have hgt := hM (M + 1) (by omega)
  omega
where sat3Side_of_six_mul_sq_test : ∀ M : ℕ, sat3Side (6 * M * M) = M := fun M => by
  simp only [sat3Side]; rw [show 6 * M * M = 6 * (M * M) by ring, Nat.mul_div_right _ (by norm_num), Nat.sqrt_eq]

/- Test P: Nat.le_mul_of_pos_right + le_trans (6312-6315) -/
example (c d n : ℕ) (h : (fun n => 2 ^ sat3Side n * (248 * (n + 1)^2 + 1) + (3 * sat3Side n + 7)) n ≤ c * (n + 1)^d) :
    2 ^ sat3Side n * (248 * (n + 1)^2 + 1) + (3 * sat3Side n + 7) ≤ c * (n + 1)^d := by
  show 2 ^ sat3Side n * (248 * (n + 1)^2 + 1) + (3 * sat3Side n + 7) ≤ c * (n + 1)^d
  have hle1 : 2 ^ sat3Side n ≤ 2 ^ sat3Side n * (248 * (n + 1)^2 + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  exact le_trans hle1 (le_trans (Nat.le_add_right _ _) (h n))

/- Test Q: nil-case conjunction (6094) -/
def bitsToNat {m : ℕ} (f : Fin m → Bool) : ℕ := ∑ i : Fin m, if f i then 2 ^ i.val else 0
example (s : ℕ) (b : Fin 5 → Bool) (hz : ∀ i : Fin 5, 0 ≤ i.val → i.val ≤ s → b i = false) :
    (∀ i : Fin 5, 0 ≤ i.val → i.val ≤ s → b i = false) ∧ bitsToNat (fun j => b j) = bitsToNat (fun j => b j) % 2^(s+1) := by
  have hlt : ∀ m (f : Fin m → Bool), bitsToNat f < 2 ^ m := fun m f => by
    induction m with | zero => simp [bitsToNat] | succ m ih =>
      dsimp [bitsToNat] at ih ⊢; rw [Fin.sum_univ_castSucc, pow_succ]; have := ih (fun i => f i.castSucc); cases f (Fin.last m) <;> simp <;> omega
  exact ⟨fun i h1 h2 => hz i h1 (by omega), (Nat.mod_eq_of_lt (hlt (s + 1) _)).symm⟩
