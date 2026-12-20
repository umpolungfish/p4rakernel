#!/usr/bin/env python3
import pathlib
import sys


def replace_exact(src: str, old: str, new: str, label: str) -> str:
    count = src.count(old)
    if count != 1:
        raise RuntimeError(
            f"Expected exactly 1 match for block '{label}', found {count}."
        )
    return src.replace(old, new, 1)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def compute_certificate_data():
    s = 2046
    D = 4190205

    reduced = []
    for ai in range(s):
        a = ai + 1
        for bi in range((s + 1) // 2):
            b = 2 * bi + 1
            if b <= s:
                num = b * b - D
                den = 4 * a
                if num % den == 0:
                    c = num // den
                    if c != 0 and s - b < 2 * a and 2 * a < s + b:
                        reduced.append((a, b, c))
    assert len(reduced) == 398, f"Expected 398 reduced forms, got {len(reduced)}"

    def key(f):
        return f[0] * 100000000 + f[1] * 10000 + abs(f[2])

    def rho(f):
        m = abs(f[2])
        den = 2 * m
        r = (-f[1]) % den
        lo = s - 2 * m + 1
        k = (lo - r + den - 1) // den
        bp = r + den * k
        num = bp * bp - D
        return (m, abs(bp), num // (4 * m))

    def cycle_min_and_len(f):
        g = f
        best = f
        for step in range(1, s + 1):
            g = rho(g)
            if g == f:
                return best, step
            if key(g) < key(best):
                best = g
        raise RuntimeError(f"Cycle did not close for {f}")

    eds = []
    seen = set()
    max_len = 0
    for f in reduced:
        cm, clen = cycle_min_and_len(f)
        if clen > max_len:
            max_len = clen
        if cm not in seen:
            seen.add(cm)
            eds.append(cm)
    assert len(eds) == 64, f"Expected 64 cycle reps, got {len(eds)}"

    primes45 = [p for p in range(2, 46) if is_prime(p)]
    primes1023 = [p for p in range(2, 1024) if is_prime(p)]
    primes2046 = [p for p in range(2, 2047) if is_prime(p)]

    bi_certs = []
    distinct_qs = set()
    for bi in range(1023):
        M = 1047551 - bi * (bi + 1)
        assert M >= 2045
        rem = M
        ps = []
        for p in primes2046:
            if p * p > rem and rem > 2046:
                break
            e = 0
            while rem % p == 0:
                rem //= p
                e += 1
            if e > 0:
                ps.append((p, e))
        if rem > 1:
            if rem <= 2046:
                raise RuntimeError(f"Unexpected small cofactor {rem}")
            assert rem >= 2047 and is_prime(rem) and rem < 1024 * 1024
            distinct_qs.add(rem)
        bi_certs.append((bi, ps, rem))

    return reduced, eds, max_len, primes45, primes1023, bi_certs, sorted(distinct_qs)


def fmt_form(f):
    return f"({f[0]}, {f[1]}, {f[2]})"


def fmt_form_list(fs):
    return "[" + ", ".join(fmt_form(f) for f in fs) + "]"


def fmt_bicert(e):
    bi, ps, q = e
    ps_s = "[" + ", ".join(f"({p}, {ex})" for p, ex in ps) + "]"
    return f"({bi}, {ps_s}, {q})"


def fmt_bicert_list(es):
    return "[" + ", ".join(fmt_bicert(e) for e in es) + "]"


OLD_BLOCK_1 = r"""def isSqModFast (u : Nat) : Bool :=
  let m16 := u % 16
  (m16 == 0 || m16 == 1 || m16 == 4 || m16 == 9) &&
  (let m9 := u % 9; m9 == 0 || m9 == 1 || m9 == 4 || m9 == 7) &&
  (let m7 := u % 7; m7 == 0 || m7 == 1 || m7 == 2 || m7 == 4) &&
  (let m11 := u % 11; m11 == 0 || m11 == 1 || m11 == 3 || m11 == 4 || m11 == 5 || m11 == 9) &&
  (let m13 := u % 13; m13 == 0 || m13 == 1 || m13 == 3 || m13 == 4 || m13 == 9 || m13 == 10 || m13 == 12)

private lemma sq_mod16 : ∀ x : Nat, x < 16 →
    ((x * x) % 16 == 0 || (x * x) % 16 == 1 || (x * x) % 16 == 4 || (x * x) % 16 == 9) = true := by
  decide

private lemma sq_mod9 : ∀ x : Nat, x < 9 →
    ((x * x) % 9 == 0 || (x * x) % 9 == 1 || (x * x) % 9 == 4 || (x * x) % 9 == 7) = true := by
  decide

private lemma sq_mod7 : ∀ x : Nat, x < 7 →
    ((x * x) % 7 == 0 || (x * x) % 7 == 1 || (x * x) % 7 == 2 || (x * x) % 7 == 4) = true := by
  decide

private lemma sq_mod11 : ∀ x : Nat, x < 11 →
    ((x * x) % 11 == 0 || (x * x) % 11 == 1 || (x * x) % 11 == 3 ||
     (x * x) % 11 == 4 || (x * x) % 11 == 5 || (x * x) % 11 == 9) = true := by
  decide

private lemma sq_mod13 : ∀ x : Nat, x < 13 →
    ((x * x) % 13 == 0 || (x * x) % 13 == 1 || (x * x) % 13 == 3 ||
     (x * x) % 13 == 4 || (x * x) % 13 == 9 || (x * x) % 13 == 10 || (x * x) % 13 == 12) = true := by
  decide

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
  simp [isSqModFast, h16, h9, h7, h11, h13]"""

NEW_BLOCK_1 = r"""def bsqrt11 (v : Nat) : Nat := bsqrtGo v 11 2048 0

def bsqrt22 (v : Nat) : Nat := bsqrtGo v 22 4194304 0

theorem bsqrt11_eq (v : Nat) (hv : v < 2 ^ 22) : bsqrt11 v = Nat.sqrt v := by
  change bsqrtGo v 11 (2 ^ 11) 0 = Nat.sqrt v
  refine bsqrtGo_eq v 11 0 (Nat.zero_le _) ?_
  rw [Nat.zero_add]
  refine (Nat.sqrt_lt (m := v) (n := 2 ^ 11)).2 ?_
  rw [← Nat.pow_add, show (11 + 11 : Nat) = 22 from rfl]
  exact hv

theorem bsqrt22_eq (v : Nat) (hv : v < 2 ^ 44) : bsqrt22 v = Nat.sqrt v := by
  change bsqrtGo v 22 (2 ^ 22) 0 = Nat.sqrt v
  refine bsqrtGo_eq v 22 0 (Nat.zero_le _) ?_
  rw [Nat.zero_add]
  refine (Nat.sqrt_lt (m := v) (n := 2 ^ 22)).2 ?_
  rw [← Nat.pow_add, show (22 + 22 : Nat) = 44 from rfl]
  exact hv

def isSqModFast (u : Nat) : Bool :=
  Nat.beq ((0x0202021202030213 / 2 ^ (u % 64)) % 2) 1 &&
  Nat.beq ((147 / 2 ^ (u % 9)) % 2) 1 &&
  Nat.beq ((23 / 2 ^ (u % 7)) % 2) 1 &&
  Nat.beq ((571 / 2 ^ (u % 11)) % 2) 1 &&
  Nat.beq ((5659 / 2 ^ (u % 13)) % 2) 1

private lemma sq_mod64 : ∀ x : Nat, x < 64 →
    Nat.beq ((0x0202021202030213 / 2 ^ ((x * x) % 64)) % 2) 1 = true := by
  decide

private lemma sq_mod9 : ∀ x : Nat, x < 9 →
    Nat.beq ((147 / 2 ^ ((x * x) % 9)) % 2) 1 = true := by
  decide

private lemma sq_mod7 : ∀ x : Nat, x < 7 →
    Nat.beq ((23 / 2 ^ ((x * x) % 7)) % 2) 1 = true := by
  decide

private lemma sq_mod11 : ∀ x : Nat, x < 11 →
    Nat.beq ((571 / 2 ^ ((x * x) % 11)) % 2) 1 = true := by
  decide

private lemma sq_mod13 : ∀ x : Nat, x < 13 →
    Nat.beq ((5659 / 2 ^ ((x * x) % 13)) % 2) 1 = true := by
  decide

lemma isSqModFast_of_sq (u k : Nat) (h : k * k = u) : isSqModFast u = true := by
  have h64 : Nat.beq ((0x0202021202030213 / 2 ^ (u % 64)) % 2) 1 = true := by
    have hm : u % 64 = (k % 64 * (k % 64)) % 64 := by rw [← h, Nat.mul_mod]
    rw [hm]; exact sq_mod64 (k % 64) (Nat.mod_lt k (by decide))
  have h9 : Nat.beq ((147 / 2 ^ (u % 9)) % 2) 1 = true := by
    have hm : u % 9 = (k % 9 * (k % 9)) % 9 := by rw [← h, Nat.mul_mod]
    rw [hm]; exact sq_mod9 (k % 9) (Nat.mod_lt k (by decide))
  have h7 : Nat.beq ((23 / 2 ^ (u % 7)) % 2) 1 = true := by
    have hm : u % 7 = (k % 7 * (k % 7)) % 7 := by rw [← h, Nat.mul_mod]
    rw [hm]; exact sq_mod7 (k % 7) (Nat.mod_lt k (by decide))
  have h11 : Nat.beq ((571 / 2 ^ (u % 11)) % 2) 1 = true := by
    have hm : u % 11 = (k % 11 * (k % 11)) % 11 := by rw [← h, Nat.mul_mod]
    rw [hm]; exact sq_mod11 (k % 11) (Nat.mod_lt k (by decide))
  have h13 : Nat.beq ((5659 / 2 ^ (u % 13)) % 2) 1 = true := by
    have hm : u % 13 = (k % 13 * (k % 13)) % 13 := by rw [← h, Nat.mul_mod]
    rw [hm]; exact sq_mod13 (k % 13) (Nat.mod_lt k (by decide))
  simp [isSqModFast, h64, h9, h7, h11, h13]"""


OLD_DEDUP = r"""    cases hx : memForm x acc with
    | false =>
      rw [mem_dedupNAux y xs (x :: acc)]
      simp only [List.mem_cons]
      tauto
    | true =>
      rw [mem_dedupNAux y xs acc]"""

NEW_DEDUP = r"""    cases hx : memForm x acc with
    | false =>
      dsimp only [cond]
      rw [mem_dedupNAux y xs (x :: acc)]
      simp only [List.mem_cons]
      tauto
    | true =>
      dsimp only [cond]
      rw [mem_dedupNAux y xs acc]"""


OLD_BLOCK_2 = r"""def checkSquare (af ag Bf Bg : ℤ) (nNat v : Nat) : Bool :=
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
  decide +kernel"""


OLD_ROOTS_SPEC = r"""          simp only [List.mem_cons, List.mem_singleton] at hX
          rcases hX with rfl | rfl"""

NEW_ROOTS_SPEC = r"""          simp only [List.mem_cons, List.not_mem_nil, or_false] at hX
          rcases hX with rfl | rfl"""


OLD_COORDS_OMEGA = r"""private lemma coords_omegaOCoords (a b : ℤ) : coords (omegaOCoords a b) = (a, b) :=
  coords_unique (omegaOCoords a b) a b rfl"""

NEW_COORDS_OMEGA = r"""private lemma coords_omegaOCoords (a b : ℤ) : coords (omegaOCoords a b) = (a, b) :=
  coords_unique a b (omegaOCoords a b) rfl"""


OLD_IMP_TIGHT_TAIL = r"""    rcases hnorm0 with hn | hn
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
    have hcast : ((v'.natAbs : ℕ) : ℝ) = |(v' : ℝ)| := by
      rcases le_or_gt 0 v' with h0 | h0
      · rw [abs_of_nonneg (by exact_mod_cast h0), ← Int.cast_natCast, Int.natAbs_of_nonneg h0]
      · rw [abs_of_neg (by exact_mod_cast h0), ← Int.cast_natCast, Int.natAbs_of_neg h0,
          Int.cast_neg]
    have hltR : ((v'.natAbs : ℕ) : ℝ) < ((S + 3 : ℕ) : ℝ) := by
      rw [hcast]; push_cast; exact hvabsS
    have hltN : v'.natAbs < S + 3 := Nat.cast_lt.mp hltR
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
      rw [show (-Xcoef u' v' g) * Bf + 1047551 * (-v') = -(af * Xcoef w' t' g) by
        linear_combination -heq1r]
      rw [show (-Xcoef u' v' g) + (-v') * (Bf + 1) = -(af * t') by
        linear_combination -heq2r]
      rw [show -(af * Xcoef w' t' g) = af * (-Xcoef w' t' g) by ring]
      rw [show -(af * t') = af * (-t') by ring]
      rw [Int.mul_ediv_cancel_left (-Xcoef w' t' g) haf0, Int.mul_ediv_cancel_left (-t') haf0]
      refine ⟨-w', ?_⟩
      rw [Xcoef, Bcoef]
      dsimp only [ag, Bg]
      ring"""

NEW_IMP_TIGHT_TAIL = r"""    rcases hnorm0 with hn | hn
    · left
      have hmul : (f.1 : ℤ) * (f.1 : ℤ) * (g.1 : ℤ) * (s - 1) = 0 := by
        calc (f.1 : ℤ) * (f.1 : ℤ) * (g.1 : ℤ) * (s - 1)
            = s * (g.1 : ℤ) * ((f.1 : ℤ) ^ 2 + (f.1 : ℤ) * 0 - 1047551 * 0 ^ 2) -
                (f.1 : ℤ) * ((f.1 : ℤ) * (g.1 : ℤ)) := by ring
          _ = (f.1 : ℤ) * (X0 ^ 2 + X0 * n0 - 1047551 * n0 ^ 2) -
                (f.1 : ℤ) * ((f.1 : ℤ) * (g.1 : ℤ)) := by rw [← hnr]
          _ = 0 := by rw [hn]; ring
      rcases Int.mul_eq_zero.mp hmul with hfg | hs1
      · exfalso
        have hfZ : (0 : ℤ) < (f.1 : ℤ) := haf
        have hgZ : (0 : ℤ) < (g.1 : ℤ) := hag
        nlinarith [hfZ, hgZ]
      · omega
    · right
      have hmul : (f.1 : ℤ) * (f.1 : ℤ) * (g.1 : ℤ) * (s + 1) = 0 := by
        calc (f.1 : ℤ) * (f.1 : ℤ) * (g.1 : ℤ) * (s + 1)
            = s * (g.1 : ℤ) * ((f.1 : ℤ) ^ 2 + (f.1 : ℤ) * 0 - 1047551 * 0 ^ 2) +
                (f.1 : ℤ) * ((f.1 : ℤ) * (g.1 : ℤ)) := by ring
          _ = (f.1 : ℤ) * (X0 ^ 2 + X0 * n0 - 1047551 * n0 ^ 2) +
                (f.1 : ℤ) * ((f.1 : ℤ) * (g.1 : ℤ)) := by rw [← hnr]
          _ = 0 := by rw [hn]; ring
      rcases Int.mul_eq_zero.mp hmul with hfg | hs1
      · exfalso
        have hfZ : (0 : ℤ) < (f.1 : ℤ) := haf
        have hgZ : (0 : ℤ) < (g.1 : ℤ) := hag
        nlinarith [hfZ, hgZ]
      · omega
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
  have hC2pos : (0 : ℝ) < C2 := by
    rw [hC2_def]
    exact_mod_cast Nat.mul_pos hfpos hgpos
  set C : ℝ := |real_embedding_F (z₀ * ((f.1 : ℤ) : F))| with hC_def
  have hz₀ne : z₀ ≠ 0 := by
    intro hc
    exact hxF (by rw [← hz₀y, hc, zero_mul])
  have hz₀ιne : real_embedding_F (z₀ * ((f.1 : ℤ) : F)) ≠ 0 := by
    intro hc
    rw [map_mul, realEmbedding_int, mul_eq_zero] at hc
    rcases hc with hc | hc
    · exact hz₀ne (realEmbedding_inj real_embedding_F (by rw [hc, map_zero]))
    · exact absurd hc (Int.cast_ne_zero.mpr haf0)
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
    rw [omegaOCoords_zero, coords_mul_cast]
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
              simp only [zsmul_eq_mul, u', v']; push_cast; ring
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
              simp only [zsmul_eq_mul, w', t']; push_cast; ring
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
    rw [hxu_def, map_mul, map_mul, hu_eps_def, realemb_epsilonUnit_zpow]
  have hCexu : realEmbeddingConj ((algebraMap (𝓞 F) F) xu) =
      epsilonConjReal 2048 ^ k * realEmbeddingConj ((algebraMap (𝓞 F) F) x) := by
    rw [hxu_def, map_mul, map_mul, hu_eps_def, realembConj_epsilonUnit_zpow]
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
      simp [hC2_def, abs_of_pos (by exact_mod_cast hfpos : (0 : ℝ) < ((f.1 : ℤ) : ℝ)),
        abs_of_pos (by exact_mod_cast hgpos : (0 : ℝ) < ((g.1 : ℤ) : ℝ))]
      ring
    · rw [hs1]
      simp [hC2_def, abs_neg, abs_of_pos (by exact_mod_cast hfpos : (0 : ℝ) < ((f.1 : ℤ) : ℝ)),
        abs_of_pos (by exact_mod_cast hgpos : (0 : ℝ) < ((g.1 : ℤ) : ℝ))]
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
    have hR : ((f.1 : ℤ) : ℝ) * ((g.1 : ℤ) : ℝ) = ((af * ag : ℤ) : ℝ) := by
      dsimp only [af, ag]; push_cast; ring
    rw [hR]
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
    have hcast : ((v'.natAbs : ℕ) : ℝ) = |(v' : ℝ)| := by
      rcases le_or_gt 0 v' with h0 | h0
      · rw [abs_of_nonneg (by exact_mod_cast h0), ← Int.cast_natCast, Int.natAbs_of_nonneg h0]
      · rw [abs_of_neg (by exact_mod_cast h0), ← Int.cast_natCast,
          show (v'.natAbs : ℤ) = -v' by omega, Int.cast_neg]
    have hltR : ((v'.natAbs : ℕ) : ℝ) < ((S + 3 : ℕ) : ℝ) := by
      rw [hcast]; push_cast; exact hvabsS
    have hltN : v'.natAbs < S + 3 := Nat.cast_lt.mp hltR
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
        rw [if_neg (by dsimp only [af, ag] at hvpos ⊢; omega)]
        exact roots_mem_aux v' (Xcoef u' v' g) _ hvpos (by linear_combination hW)
      · right
        rw [hs1] at hW
        have hvneg : 0 ≤ 4190205 * v' ^ 2 - 4 * af * ag := by
          linarith [hW, sq_nonneg (2 * Xcoef u' v' g + v')]
        rw [if_neg (by dsimp only [af, ag] at hvneg ⊢; omega)]
        exact roots_mem_aux v' (Xcoef u' v' g) _ hvneg (by linear_combination hW)
    · rw [hnv]
      simp only [checkRootDiv]
      rw [if_pos hdvd1, if_pos ⟨hdvdW, hdvdX⟩, decide_eq_true_eq]
      exact hdvd2
  · have hnv : ((v'.natAbs : ℕ) : ℤ) = -v' := by omega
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
        rw [if_neg (by dsimp only [af, ag] at hvpos ⊢; omega)]
        exact roots_mem_aux (-v') (-Xcoef u' v' g) _ hvpos (by linear_combination hWneg)
      · right
        rw [hs1] at hWneg
        have hvneg : 0 ≤ 4190205 * (-v') ^ 2 - 4 * af * ag := by
          linarith [hWneg, sq_nonneg (2 * (-Xcoef u' v' g) + (-v'))]
        rw [if_neg (by dsimp only [af, ag] at hvneg ⊢; omega)]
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
      rw [show (-Xcoef u' v' g) * Bf + 1047551 * (-v') = -(af * Xcoef w' t' g) by
        linear_combination -heq1r]
      rw [show (-Xcoef u' v' g) + (-v') * (Bf + 1) = -(af * t') by
        linear_combination -heq2r]
      rw [show -(af * Xcoef w' t' g) = af * (-Xcoef w' t' g) by ring]
      rw [show -(af * t') = af * (-t') by ring]
      rw [Int.mul_ediv_cancel_left (-Xcoef w' t' g) haf0, Int.mul_ediv_cancel_left (-t') haf0]
      refine ⟨-w', ?_⟩
      rw [Xcoef, Bcoef]
      ring"""


OLD_GENUS_MOD = r"""private lemma genusOkPos_of_sq (c4 n r : Nat) (h : r * r = 4190205 * n * n + c4) :
    genusOkPos c4 = true := by
  have hmod : ∀ p : Nat, 4190205 % p = 0 → (r * r) % p = c4 % p := by
    intro p hp
    rw [h, Nat.add_mod, Nat.mul_mod, Nat.mul_mod, hp]
    simp"""

NEW_GENUS_MOD = r"""private lemma genusOkPos_of_sq (c4 n r : Nat) (h : r * r = 4190205 * n * n + c4) :
    genusOkPos c4 = true := by
  have hmod : ∀ p : Nat, 4190205 % p = 0 → (r * r) % p = c4 % p := by
    intro p hp
    rw [h, Nat.add_mod, Nat.mul_mod (4190205 * n) n p, Nat.mul_mod 4190205 n p, hp]
    simp"""


OLD_GENUS_NEG_MOD = r"""private lemma genusOkNeg_of_sq (c4 n r : Nat) (h : r * r + c4 = 4190205 * n * n) :
    genusOkNeg c4 = true := by
  have hsum : ∀ p : Nat, 4190205 % p = 0 → ((r * r) % p + c4 % p) % p = 0 := by
    intro p hp
    rw [← Nat.add_mod, h, Nat.mul_mod, Nat.mul_mod, hp]
    simp"""

NEW_GENUS_NEG_MOD = r"""private lemma genusOkNeg_of_sq (c4 n r : Nat) (h : r * r + c4 = 4190205 * n * n) :
    genusOkNeg c4 = true := by
  have hsum : ∀ p : Nat, 4190205 % p = 0 → ((r * r) % p + c4 % p) % p = 0 := by
    intro p hp
    rw [← Nat.add_mod, h, Nat.mul_mod (4190205 * n) n p, Nat.mul_mod 4190205 n p, hp]
    simp"""


OLD_BLOCK_3 = r"""private lemma checkSquare_of_sq (af ag Bf Bg : ℤ) (nNat vNat : Nat) (X : ℤ)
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
    exact absurd hp2 (by decide)"""


def build_new_block_2(reduced, eds, max_len, primes45, primes1023, bi_certs, distinct_qs):
    lines = []
    lines.append(r"""def checkSquare (af ag Bf Bg : ℤ) (nNat v : Nat) : Bool :=
  match isSqModFast v with
  | false => false
  | true =>
    let rNat := bsqrt22 v
    match Nat.beq (rNat * rNat) v with
    | false => false
    | true =>
      match Nat.beq ((nNat + rNat) % 2) 0 with
      | false => false
      | true =>
        let n : ℤ := (nNat : ℤ)
        let r : ℤ := (rNat : ℤ)
        checkRootDiv af ag Bf Bg n ((-n - r) / 2) ||
        checkRootDiv af ag Bf Bg n ((-n + r) / 2)

def anyInPow2Bounded (bnd : Nat) (p : Nat → Bool) : Nat → Nat → Bool
  | 0, n => if n ≤ bnd then p n else false
  | d + 1, n =>
    if n ≤ bnd then
      match anyInPow2Bounded bnd p d n with
      | true => true
      | false =>
        let mid := n + 2 ^ d
        if mid ≤ bnd then anyInPow2Bounded bnd p d mid else false
    else false

def allInPow2Bounded (bnd : Nat) (p : Nat → Bool) (d : Nat) : Bool :=
  !anyInPow2Bounded bnd (fun x => !p x) d 0

def hasBoundedGeneratorKernel (f g : ℕ × ℕ × ℤ) : Bool :=
  let c4 := 4 * f.1 * g.1
  let Bnd := bsqrt11 (f.1 * g.1) + 2
  let af : ℤ := (f.1 : ℤ)
  let ag : ℤ := (g.1 : ℤ)
  let Bf : ℤ := ((f.2.1 / 2 : ℕ) : ℤ)
  let Bg : ℤ := ((g.2.1 / 2 : ℕ) : ℤ)
  let posHit :=
    if genusOkPos c4 then
      if c4 % 8 == 0 then
        anyInPow2Bounded (Bnd / 2)
          (fun k => checkSquare af ag Bf Bg (2 * k) (16760820 * k * k + c4)) 10 0
      else
        anyInPow2Bounded Bnd
          (fun n => checkSquare af ag Bf Bg n (4190205 * n * n + c4)) 11 0
    else false
  if posHit then true
  else if genusOkNeg c4 then
    if c4 % 8 == 0 then
      anyInPow2Bounded (Bnd / 2)
        (fun k =>
          let sq := 16760820 * k * k
          if sq < c4 then false else checkSquare af ag Bf Bg (2 * k) (sq - c4)) 10 0
    else
      anyInPow2Bounded Bnd
        (fun n =>
          let sq := 4190205 * n * n
          if sq < c4 then false else checkSquare af ag Bf Bg n (sq - c4)) 11 0
  else false

def edsOk (e : ℕ × ℕ × ℤ) : Bool :=
  decide (0 < e.1) && decide (e.1 ≤ 2045) &&
  decide (((e.1 : ℤ)) ∣ ((e.2.1 / 2 : ℕ) : ℤ) ^ 2 + ((e.2.1 / 2 : ℕ) : ℤ) - 1047551)""")

    rf_chunks = [reduced[i:i + 50] for i in range(0, len(reduced), 50)]
    assert len(rf_chunks) == 8
    for idx, ch in enumerate(rf_chunks):
        lines.append(f"def reducedFormsChunk{idx} : List (ℕ × ℕ × ℤ) := {fmt_form_list(ch)}")
    rf_concat = " ++ ".join(f"reducedFormsChunk{idx}" for idx in range(8))
    lines.append(f"def reducedFormsLit : List (ℕ × ℕ × ℤ) := {rf_concat}")

    eds_chunks = [eds[i:i + 4] for i in range(0, 64, 4)]
    assert len(eds_chunks) == 16
    for idx, ch in enumerate(eds_chunks):
        lines.append(f"def edsChunk{idx} : List (ℕ × ℕ × ℤ) := {fmt_form_list(ch)}")
    eds_concat = " ++ ".join(f"edsChunk{idx}" for idx in range(16))
    lines.append(f"def edsLit : List (ℕ × ℕ × ℤ) := {eds_concat}")

    lines.append(f"private def primes45 : List Nat := [{', '.join(map(str, primes45))}]")
    lines.append(f"private def primes1023 : List Nat := [{', '.join(map(str, primes1023))}]")

    q_chunks = [distinct_qs[i:i + 80] for i in range(0, len(distinct_qs), 80)]
    for idx, ch in enumerate(q_chunks):
        lines.append(f"private def qChunk{idx} : List Nat := [{', '.join(map(str, ch))}]")
    q_concat = " ++ ".join(f"qChunk{idx}" for idx in range(len(q_chunks)))
    lines.append(f"private def distinctQs : List Nat := {q_concat}")

    bi_chunks = [bi_certs[i:i + 64] for i in range(0, len(bi_certs), 64)]
    assert len(bi_chunks) == 16
    for idx, ch in enumerate(bi_chunks):
        lines.append(f"private def biChunk{idx} : List (Nat × List (Nat × Nat) × Nat) := {fmt_bicert_list(ch)}")

    fuel = max_len + 2
    helper_defs = r"""def prodPow : List (Nat × Nat) → Nat
  | [] => 1
  | (p, e) :: rest => p ^ e * prodPow rest

def mulPowList (p : Nat) : Nat → List Nat → List Nat
  | 0, ds => ds
  | e + 1, ds => ds ++ mulPowList p e (ds.map (· * p))

def divisorsFromFactors : List (Nat × Nat) → List Nat
  | [] => [1]
  | (p, e) :: rest => mulPowList p e (divisorsFromFactors rest)

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => Nat.beq x y || memNat x ys

def isPrimeSmallBool (p : Nat) : Bool :=
  decide (2 ≤ p) && decide (p ≤ 2046) &&
  primes45.all (fun q => p == q || p % q != 0)

def isGoodQBool (Q : Nat) : Bool :=
  (Q == 1) || (decide (2047 ≤ Q) && decide (Q < 1024 * 1024) &&
    primes1023.all (fun p => Q % p != 0))

def checkBiCert (e : Nat × List (Nat × Nat) × Nat) : Bool :=
  let bi := e.1
  let ps := e.2.1
  let Q := e.2.2
  let b := 2 * bi + 1
  let M := 1047551 - bi * (bi + 1)
  decide (prodPow ps * Q = M) &&
  ps.all (fun pe => isPrimeSmallBool pe.1) &&
  (Q == 1 || memNat Q distinctQs) &&
  (divisorsFromFactors ps).all (fun a =>
    if decide (1 ≤ a) && decide (a ≤ 2046) && decide (2046 - b < 2 * a) && decide (2 * a < 2046 + b) then
      let m := M / a
      memForm (a, b, -(m : ℤ)) reducedFormsLit
    else true)

def biBucketOk : Nat → Nat → List (Nat × List (Nat × Nat) × Nat) → Bool
  | _, 0, [] => true
  | _, 0, _ :: _ => false
  | _, _ + 1, [] => false
  | base, len + 1, e :: es =>
    decide (e.1 = base) && checkBiCert e && biBucketOk (base + 1) len es

def cycleMinBounded (f g : ℕ × ℕ × ℤ) : Nat → (ℕ × ℕ × ℤ) → Option (ℕ × ℕ × ℤ)
  | 0, _ => none
  | fuel + 1, best =>
    let g' := rho g
    if g' = f then some best
    else cycleMinBounded f g' fuel (if key g' < key best then g' else best)

def checkCycleMinBatch (l : List (ℕ × ℕ × ℤ)) : Bool :=
  l.all (fun f =>
    match cycleMinBounded f f __FUEL__ f with
    | some m => memForm m edsLit
    | none => false)

def edsAllPairsLit (l : List (ℕ × ℕ × ℤ)) : Bool :=
  l.all (fun f => edsLit.all (fun g => if beqForm f g then true else !hasBoundedGeneratorKernel f g))"""
    lines.append(helper_defs.replace("__FUEL__", str(fuel)))

    for idx in range(len(q_chunks)):
        lines.append(f"""set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem qChunkCert{idx} : qChunk{idx}.all isGoodQBool = true := by
  decide +kernel""")

    q_and = " && ".join(f"qChunk{idx}.all isGoodQBool" for idx in range(len(q_chunks)))
    q_rw = ", ".join(f"qChunkCert{idx}" for idx in range(len(q_chunks)))
    lines.append(f"""private lemma distinctQs_ok : distinctQs.all isGoodQBool = true := by
  have h : ({q_and}) = true := by
    rw [{q_rw}]
    rfl
  simpa only [distinctQs, List.all_append] using h""")

    for idx, ch in enumerate(bi_chunks):
        base = idx * 64
        ln = len(ch)
        lines.append(f"""set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem biChunkCert{idx} : biBucketOk {base} {ln} biChunk{idx} = true := by
  decide +kernel""")

    for idx in range(8):
        lines.append(f"""set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem cycleMinCert{idx} : checkCycleMinBatch reducedFormsChunk{idx} = true := by
  decide +kernel""")

    lines.append("""set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem eds_ok_cert : edsLit.all edsOk = true := by
  decide +kernel""")

    for idx in range(16):
        lines.append(f"""set_option maxRecDepth 200000 in
set_option maxHeartbeats 200000000 in
private theorem masterChunk{idx} : edsAllPairsLit edsChunk{idx} = true := by
  decide +kernel""")

    chunks_all = ", ".join(f"masterChunk{idx}" for idx in range(16))
    lines.append(f"""/-- The master kernel fact: across all pairs of cycle representatives,
    a bounded generator exists only inside a single cycle. -/
theorem masterFast : (edsLit.all edsOk && edsAllPairsLit edsLit) = true := by
  have hp : edsAllPairsLit edsLit = true := by
    have h0 : ({' && '.join(f'edsAllPairsLit edsChunk{i}' for i in range(16))}) = true := by
      rw [{chunks_all}]
      rfl
    simpa only [edsLit, edsAllPairsLit, List.all_append] using h0
  rw [eds_ok_cert, hp]
  rfl""")

    return "\n\n".join(lines), fuel


NEW_BLOCK_3_TEMPLATE = r"""private lemma mod8_sq_five_aux :
    ((List.range 8).all fun a => (List.range 8).all fun b =>
      if (a * a) % 8 == (5 * b * b) % 8 then b % 2 == 0 else true) = true := by
  decide

private lemma mod8_sq_five (a b : Nat) (ha : a < 8) (hb : b < 8)
    (h : (a * a) % 8 = (5 * b * b) % 8) : b % 2 = 0 := by
  have h1 := mod8_sq_five_aux
  simp only [List.all_eq_true, List.mem_range] at h1
  have h2 := h1 a ha b hb
  rw [if_pos (beq_iff_eq.mpr h)] at h2
  exact beq_iff_eq.mp h2

private lemma checkSquare_of_sq (af ag Bf Bg : ℤ) (nNat vNat : Nat) (X : ℤ)
    (hv : vNat < 2 ^ 44)
    (hsq : (2 * X + (nNat : ℤ)) ^ 2 = (vNat : ℤ))
    (hdiv : checkRootDiv af ag Bf Bg (nNat : ℤ) X = true) :
    checkSquare af ag Bf Bg nNat vNat = true := by
  set rNat := (2 * X + (nNat : ℤ)).natAbs
  have hrZ : (rNat : ℤ) * (rNat : ℤ) = (vNat : ℤ) := by
    rcases Int.natAbs_eq (2 * X + (nNat : ℤ)) with he | he
    · rw [show (rNat : ℤ) = 2 * X + (nNat : ℤ) from he.symm, ← pow_two, hsq]
    · have h1 : (rNat : ℤ) = -(2 * X + (nNat : ℤ)) := by omega
      rw [h1]
      calc (-(2 * X + (nNat : ℤ))) * (-(2 * X + (nNat : ℤ)))
          = (2 * X + (nNat : ℤ)) ^ 2 := by ring
        _ = (vNat : ℤ) := hsq
  have hrNat : rNat * rNat = vNat := by exact_mod_cast hrZ
  have hsqMod := isSqModFast_of_sq vNat rNat hrNat
  have hbsq : bsqrt22 vNat = rNat := by
    rw [bsqrt22_eq vNat hv, ← hrNat]
    exact Nat.sqrt_eq rNat
  unfold checkSquare
  rw [hsqMod]
  dsimp only
  rw [hbsq]
  rw [show Nat.beq (rNat * rNat) vNat = true from Nat.beq_eq.mpr hrNat]
  dsimp only
  rcases Int.natAbs_eq (2 * X + (nNat : ℤ)) with he | he
  · have hparZ : ((nNat + rNat : Nat) : ℤ) = 2 * (X + (nNat : ℤ)) := by
      push_cast; linarith
    have hpar : (nNat + rNat) % 2 = 0 := by zify; omega
    rw [show Nat.beq ((nNat + rNat) % 2) 0 = true from Nat.beq_eq.mpr hpar]
    dsimp only
    rw [show (-(nNat : ℤ) + (rNat : ℤ)) / 2 = X by omega, hdiv, Bool.or_true]
  · have hparZ : ((nNat + rNat : Nat) : ℤ) = -2 * X := by
      push_cast; linarith
    have hpar : (nNat + rNat) % 2 = 0 := by zify; omega
    rw [show Nat.beq ((nNat + rNat) % 2) 0 = true from Nat.beq_eq.mpr hpar]
    dsimp only
    rw [show (-(nNat : ℤ) - (rNat : ℤ)) / 2 = X by omega, hdiv, Bool.true_or]

private lemma anyInPow2Bounded_of_exists (bnd : Nat) (p : Nat → Bool) :
    ∀ d lo n : Nat, lo ≤ n → n < lo + 2 ^ d → n ≤ bnd → p n = true →
      anyInPow2Bounded bnd p d lo = true
  | 0, lo, n, hlo, hlt, hbnd, hp => by
    have hEq : lo = n := by omega
    subst hEq
    simp [anyInPow2Bounded, hbnd, hp]
  | d + 1, lo, n, hlo, hlt, hbnd, hp => by
    have hlo_bnd : lo ≤ bnd := by omega
    simp only [anyInPow2Bounded]
    rw [if_pos hlo_bnd]
    by_cases hmid : n < lo + 2 ^ d
    · have ih := anyInPow2Bounded_of_exists bnd p d lo n hlo hmid hbnd hp
      rw [ih]
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      have hmid_le : lo + 2 ^ d ≤ n := by omega
      have hmid_bnd : lo + 2 ^ d ≤ bnd := by omega
      have hlt' : n < (lo + 2 ^ d) + 2 ^ d := by omega
      have ih := anyInPow2Bounded_of_exists bnd p d (lo + 2 ^ d) n hmid_le hlt' hbnd hp
      cases hleft : anyInPow2Bounded bnd p d lo
      · dsimp only
        rw [if_pos hmid_bnd, ih]
      · rfl

private lemma allInPow2Bounded_spec (bnd : Nat) (p : Nat → Bool) (d : Nat)
    (h : allInPow2Bounded bnd p d = true) :
    ∀ n : Nat, n < 2 ^ d → n ≤ bnd → p n = true := by
  intro n hn hbnd
  cases hpn : p n with
  | true => rfl
  | false =>
    have hnp' : (!p n) = true := by rw [hpn]; rfl
    have hany := anyInPow2Bounded_of_exists bnd (fun x => !p x) d 0 n (Nat.zero_le _)
      (by simpa using hn) hbnd hnp'
    simp [allInPow2Bounded, hany] at h

private lemma hasBoundedGeneratorTight_imp_kernel (f g : ℕ × ℕ × ℤ)
    (hfok : edsOk f = true) (hgok : edsOk g = true)
    (h : hasBoundedGeneratorTight f g = true) :
    hasBoundedGeneratorKernel f g = true := by
  simp only [edsOk, Bool.and_eq_true, decide_eq_true_eq] at hfok hgok
  rcases hfok with ⟨⟨_, hf2045⟩, _⟩
  rcases hgok with ⟨⟨_, hg2045⟩, _⟩
  simp only [hasBoundedGeneratorTight, List.any_eq_true] at h
  rcases h with ⟨nNat, hnBnd, X, hX, hdiv⟩
  rw [List.mem_range] at hnBnd
  set c4 := 4 * f.1 * g.1
  set af : ℤ := (f.1 : ℤ)
  set ag : ℤ := (g.1 : ℤ)
  set Bf : ℤ := ((f.2.1 / 2 : ℕ) : ℤ)
  set Bg : ℤ := ((g.2.1 / 2 : ℕ) : ℤ)
  set Bnd : ℕ := Nat.sqrt (f.1 * g.1) + 2
  have hfg_lt : f.1 * g.1 < 2 ^ 22 := by
    have h1 : f.1 * g.1 ≤ 2045 * 2045 := Nat.mul_le_mul hf2045 hg2045
    exact lt_of_le_of_lt h1 (by decide)
  have hBnd_eq : bsqrt11 (f.1 * g.1) + 2 = Bnd := by
    dsimp only [Bnd]
    rw [bsqrt11_eq _ hfg_lt]
  have hBnd_le : Bnd ≤ 2047 := by
    have hS : Nat.sqrt (f.1 * g.1) ≤ Nat.sqrt (2045 * 2045) :=
      Nat.sqrt_le_sqrt (Nat.mul_le_mul hf2045 hg2045)
    rw [Nat.sqrt_eq 2045] at hS
    dsimp only [Bnd]
    omega
  have hnle : nNat ≤ 2047 := by omega
  have hn_bnd : nNat ≤ Bnd := by omega
  have hn_pow : nNat < 0 + 2 ^ 11 := by omega
  rcases candidateX_spec af ag (nNat : ℤ) X hX with hpos | hneg
  · set vNat := 4190205 * nNat * nNat + c4
    have hv_lt : vNat < 2 ^ 44 := by
      have h1 : nNat * nNat ≤ 2047 * 2047 := Nat.mul_le_mul hnle hnle
      have h2 : f.1 * g.1 ≤ 2045 * 2045 := Nat.mul_le_mul hf2045 hg2045
      have hc4_le : c4 ≤ 4 * (2045 * 2045) := by
        dsimp only [c4]
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 4 h2
      have hm1 : 4190205 * nNat * nNat ≤ 4190205 * (2047 * 2047) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 4190205 h1
      exact lt_of_le_of_lt (Nat.add_le_add hm1 hc4_le) (by decide)
    have hvZ : (vNat : ℤ) = 4190205 * (nNat : ℤ) ^ 2 + 4 * af * ag := by
      dsimp only [vNat, c4, af, ag]; push_cast; ring
    have hsqZ : (2 * X + (nNat : ℤ)) ^ 2 = (vNat : ℤ) := by rw [hvZ]; exact hpos
    set rNat := (2 * X + (nNat : ℤ)).natAbs
    have hrNat : rNat * rNat = vNat := by
      have hrZ : (rNat : ℤ) * (rNat : ℤ) = (vNat : ℤ) := by
        rcases Int.natAbs_eq (2 * X + (nNat : ℤ)) with he | he
        · rw [← he, ← pow_two]; exact hsqZ
        · have h1 : (rNat : ℤ) = -(2 * X + (nNat : ℤ)) := by omega
          rw [h1]; calc (-(2 * X + (nNat : ℤ))) * (-(2 * X + (nNat : ℤ))) = (2 * X + (nNat : ℤ)) ^ 2 := by ring
            _ = (vNat : ℤ) := hsqZ
      exact_mod_cast hrZ
    have hgen := genusOkPos_of_sq c4 nNat rNat hrNat
    have hchk := checkSquare_of_sq af ag Bf Bg nNat vNat X hv_lt hsqZ hdiv
    unfold hasBoundedGeneratorKernel
    dsimp only
    have hpos_branch :
        (if (4 * f.1 * g.1 % 8 == 0) = true then
          anyInPow2Bounded (Bnd / 2)
            (fun k => checkSquare (f.1 : ℤ) (g.1 : ℤ) ((f.2.1 / 2 : ℕ) : ℤ) ((g.2.1 / 2 : ℕ) : ℤ)
              (2 * k) (16760820 * k * k + 4 * f.1 * g.1)) 10 0
         else
          anyInPow2Bounded Bnd
            (fun n => checkSquare (f.1 : ℤ) (g.1 : ℤ) ((f.2.1 / 2 : ℕ) : ℤ) ((g.2.1 / 2 : ℕ) : ℤ)
              n (4190205 * n * n + 4 * f.1 * g.1)) 11 0) = true := by
      by_cases hc4_8 : c4 % 8 = 0
      · have hm : ((rNat % 8) * (rNat % 8)) % 8 = (5 * (nNat % 8) * (nNat % 8)) % 8 := by
          have hL : ((rNat % 8) * (rNat % 8)) % 8 = (rNat * rNat) % 8 :=
            (Nat.mul_mod rNat rNat 8).symm
          have hR1 : (4190205 * nNat * nNat + c4) % 8 = (4190205 * nNat * nNat) % 8 := by
            rw [Nat.add_mod, hc4_8, Nat.add_zero, Nat.mod_mod]
          have hR2 : (4190205 * nNat * nNat) % 8 = (5 * (nNat % 8) * (nNat % 8)) % 8 := by
            have h419 : 4190205 % 8 = 5 := by decide
            calc (4190205 * nNat * nNat) % 8
                = ((4190205 * nNat) % 8 * (nNat % 8)) % 8 := Nat.mul_mod _ _ 8
              _ = (((4190205 % 8 * (nNat % 8)) % 8) * (nNat % 8)) % 8 := by
                  rw [Nat.mul_mod 4190205 nNat 8]
              _ = (((5 * (nNat % 8)) % 8) * (nNat % 8 % 8)) % 8 := by
                  rw [h419, Nat.mod_mod]
              _ = (5 * (nNat % 8) * (nNat % 8)) % 8 :=
                  (Nat.mul_mod (5 * (nNat % 8)) (nNat % 8) 8).symm
          rw [hL, hrNat, hR1, hR2]
        have hb2 := mod8_sq_five (rNat % 8) (nNat % 8)
          (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hm
        have hnEven : nNat % 2 = 0 := by omega
        set kNat := nNat / 2
        have hk2 : 2 * kNat = nNat := by omega
        have hk_bnd : kNat ≤ Bnd / 2 := by omega
        have hk_pow : kNat < 0 + 2 ^ 10 := by omega
        have hsq_eq : 16760820 * kNat * kNat = 4190205 * nNat * nNat := by rw [← hk2]; ring
        have hscan := anyInPow2Bounded_of_exists (Bnd / 2)
          (fun k => checkSquare af ag Bf Bg (2 * k) (16760820 * k * k + c4))
          10 0 kNat (Nat.zero_le _) hk_pow hk_bnd
          (by dsimp only; rw [hk2, hsq_eq]; exact hchk)
        dsimp only [af, ag, Bf, Bg, c4] at hscan hc4_8
        rw [if_pos (by simp [hc4_8]), hscan]
      · have hscan := anyInPow2Bounded_of_exists Bnd
          (fun n => checkSquare af ag Bf Bg n (4190205 * n * n + c4))
          11 0 nNat (Nat.zero_le _) hn_pow hn_bnd (by exact hchk)
        dsimp only [af, ag, Bf, Bg, c4] at hscan hc4_8
        rw [if_neg (by simp [hc4_8]), hscan]
    dsimp only [c4] at hgen
    rw [hBnd_eq, if_pos hgen, hpos_branch]
    simp only [if_true]
  · have hc4leZ : (c4 : ℤ) ≤ (4190205 * nNat * nNat : ℕ) := by
      have h1 : 0 ≤ (2 * X + (nNat : ℤ)) ^ 2 := sq_nonneg _
      rw [hneg] at h1
      have h2 : (c4 : ℤ) = 4 * af * ag := by dsimp only [c4, af, ag]; push_cast; ring
      have h3 : ((4190205 * nNat * nNat : ℕ) : ℤ) = 4190205 * (nNat : ℤ) ^ 2 := by push_cast; ring
      linarith
    have hc4le : c4 ≤ 4190205 * nNat * nNat := by exact_mod_cast hc4leZ
    set vNat := 4190205 * nNat * nNat - c4
    have hv_lt : vNat < 2 ^ 44 := by
      have h1 : nNat * nNat ≤ 2047 * 2047 := Nat.mul_le_mul hnle hnle
      have hm1 : 4190205 * nNat * nNat ≤ 4190205 * (2047 * 2047) := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 4190205 h1
      exact lt_of_le_of_lt (Nat.le_trans (Nat.sub_le _ _) hm1) (by decide)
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
        · have h1 : (rNat : ℤ) = -(2 * X + (nNat : ℤ)) := by omega
          rw [h1]; calc (-(2 * X + (nNat : ℤ))) * (-(2 * X + (nNat : ℤ))) = (2 * X + (nNat : ℤ)) ^ 2 := by ring
            _ = (vNat : ℤ) := hsqZ
      exact_mod_cast hrZ
    have hsum : rNat * rNat + c4 = 4190205 * nNat * nNat := by omega
    have hgen := genusOkNeg_of_sq c4 nNat rNat hsum
    have hchk := checkSquare_of_sq af ag Bf Bg nNat vNat X hv_lt hsqZ hdiv
    unfold hasBoundedGeneratorKernel
    dsimp only
    rw [hBnd_eq]
    have hneg_branch :
        (if (4 * f.1 * g.1 % 8 == 0) = true then
          anyInPow2Bounded (Bnd / 2)
            (fun k =>
              let sq := 16760820 * k * k
              if sq < 4 * f.1 * g.1 then false
              else checkSquare (f.1 : ℤ) (g.1 : ℤ) ((f.2.1 / 2 : ℕ) : ℤ) ((g.2.1 / 2 : ℕ) : ℤ)
                (2 * k) (sq - 4 * f.1 * g.1)) 10 0
         else
          anyInPow2Bounded Bnd
            (fun n =>
              let sq := 4190205 * n * n
              if sq < 4 * f.1 * g.1 then false
              else checkSquare (f.1 : ℤ) (g.1 : ℤ) ((f.2.1 / 2 : ℕ) : ℤ) ((g.2.1 / 2 : ℕ) : ℤ)
                n (sq - 4 * f.1 * g.1)) 11 0) = true := by
      by_cases hc4_8 : c4 % 8 = 0
      · have hm : ((rNat % 8) * (rNat % 8)) % 8 = (5 * (nNat % 8) * (nNat % 8)) % 8 := by
          have hL : ((rNat % 8) * (rNat % 8)) % 8 = (rNat * rNat + c4) % 8 := by
            rw [← Nat.mul_mod, Nat.add_mod, hc4_8, Nat.add_zero, Nat.mod_mod]
          have hR2 : (4190205 * nNat * nNat) % 8 = (5 * (nNat % 8) * (nNat % 8)) % 8 := by
            have h419 : 4190205 % 8 = 5 := by decide
            calc (4190205 * nNat * nNat) % 8
                = ((4190205 * nNat) % 8 * (nNat % 8)) % 8 := Nat.mul_mod _ _ 8
              _ = (((4190205 % 8 * (nNat % 8)) % 8) * (nNat % 8)) % 8 := by
                  rw [Nat.mul_mod 4190205 nNat 8]
              _ = (((5 * (nNat % 8)) % 8) * (nNat % 8 % 8)) % 8 := by
                  rw [h419, Nat.mod_mod]
              _ = (5 * (nNat % 8) * (nNat % 8)) % 8 :=
                  (Nat.mul_mod (5 * (nNat % 8)) (nNat % 8) 8).symm
          rw [hL, hsum, hR2]
        have hb2 := mod8_sq_five (rNat % 8) (nNat % 8)
          (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hm
        have hnEven : nNat % 2 = 0 := by omega
        set kNat := nNat / 2
        have hk2 : 2 * kNat = nNat := by omega
        have hk_bnd : kNat ≤ Bnd / 2 := by omega
        have hk_pow : kNat < 0 + 2 ^ 10 := by omega
        have hsq_eq : 16760820 * kNat * kNat = 4190205 * nNat * nNat := by rw [← hk2]; ring
        have hp : (let sq := 16760820 * kNat * kNat
            if sq < c4 then false else checkSquare af ag Bf Bg (2 * kNat) (sq - c4)) = true := by
          dsimp only
          rw [if_neg (by omega), hk2, hsq_eq]
          exact hchk
        have hscan := anyInPow2Bounded_of_exists (Bnd / 2)
          (fun k =>
            let sq := 16760820 * k * k
            if sq < c4 then false else checkSquare af ag Bf Bg (2 * k) (sq - c4))
          10 0 kNat (Nat.zero_le _) hk_pow hk_bnd hp
        dsimp only [af, ag, Bf, Bg, c4] at hscan hc4_8
        rw [if_pos (by simp [hc4_8]), hscan]
      · have hp : (let sq := 4190205 * nNat * nNat
            if sq < c4 then false else checkSquare af ag Bf Bg nNat (sq - c4)) = true := by
          dsimp only
          rw [if_neg (by omega)]
          exact hchk
        have hscan := anyInPow2Bounded_of_exists Bnd
          (fun n =>
            let sq := 4190205 * n * n
            if sq < c4 then false else checkSquare af ag Bf Bg n (sq - c4))
          11 0 nNat (Nat.zero_le _) hn_pow hn_bnd hp
        dsimp only [af, ag, Bf, Bg, c4] at hscan hc4_8
        rw [if_neg (by simp [hc4_8]), hscan]
    dsimp only [c4] at hgen
    rw [if_pos hgen, hneg_branch]
    split <;> rfl

private lemma memNat_eq_true (x : Nat) : ∀ l : List Nat, memNat x l = true ↔ x ∈ l
  | [] => by simp [memNat]
  | y :: ys => by simp [memNat, Bool.or_eq_true, Nat.beq_eq, memNat_eq_true x ys]

private lemma prime_of_lt_dvd_mod (q : Nat) (hq2 : 2 ≤ q)
    (h : ∀ d : Nat, d < q → 2 ≤ d → q % d ≠ 0) : Nat.Prime q := by
  by_contra hnp
  have h1 : q ≠ 1 := by omega
  set d := q.minFac
  have hd_prime : Nat.Prime d := Nat.minFac_prime h1
  have hd_dvd : d ∣ q := Nat.minFac_dvd q
  have hd_lt : d < q := by
    rcases lt_or_eq_of_le (Nat.le_of_dvd (by omega) hd_dvd) with hlt | heq
    · exact hlt
    · rw [← heq] at hnp; exact absurd hd_prime hnp
  exact h d hd_lt hd_prime.two_le (Nat.mod_eq_zero_of_dvd hd_dvd)

private lemma prime_of_no_dvd_45 (p : Nat) (hp2 : 2 ≤ p) (hp_le : p ≤ 2046)
    (hdvd : ∀ d : Nat, 2 ≤ d → d ≤ 45 → ¬ (d ∣ p)) : Nat.Prime p := by
  by_contra hnp
  have h1 : p ≠ 1 := by omega
  set q := p.minFac
  have hq_prime : Nat.Prime q := Nat.minFac_prime h1
  have hq_dvd : q ∣ p := Nat.minFac_dvd p
  rcases hq_dvd with ⟨r, hr⟩
  have hr2 : 2 ≤ r := by
    rcases Nat.lt_trichotomy r 1 with hr0 | hr1 | hrgt
    · have : r = 0 := by omega
      rw [this, mul_zero] at hr; omega
    · rw [hr1, mul_one] at hr; subst hr; exact absurd hq_prime hnp
    · exact hrgt
  set q2 := r.minFac
  have hq2_prime : Nat.Prime q2 := Nat.minFac_prime (by omega)
  have hq2_dvd_r : q2 ∣ r := Nat.minFac_dvd r
  have hq2_dvd_p : q2 ∣ p := dvd_trans hq2_dvd_r ⟨q, by rw [hr, mul_comm]⟩
  have hq_le_q2 : q ≤ q2 := Nat.minFac_le_of_dvd hq2_prime.two_le hq2_dvd_p
  have hq2_le_r : q2 ≤ r := Nat.le_of_dvd (by omega) hq2_dvd_r
  have hqq : q * q ≤ 2046 := by nlinarith
  have hq45 : q ≤ 45 := by nlinarith
  exact hdvd q hq_prime.two_le hq45 ⟨r, hr⟩

private lemma primes45_all_prime : ∀ q ∈ primes45, Nat.Prime q := by
  have hchk : primes45.all (fun q =>
      decide (2 ≤ q) &&
      allInPow2Bounded (q - 1) (fun d => if 2 ≤ d then q % d != 0 else true) 6) = true := by
    decide
  rw [List.all_eq_true] at hchk
  intro q hq
  have hq1 := hchk q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq1
  rcases hq1 with ⟨hq2, hcov⟩
  have hqle : q ≤ 43 := by
    simp only [primes45, List.mem_cons, List.mem_nil_iff, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      omega
  have hspec := allInPow2Bounded_spec (q - 1)
    (fun d => if 2 ≤ d then q % d != 0 else true) 6 hcov
  refine prime_of_lt_dvd_mod q hq2 ?_
  intro d hdlt hd2
  have hlt64 : d < 2 ^ 6 := by omega
  have hnd := hspec d hlt64 (by omega)
  rw [if_pos hd2] at hnd
  intro hmod
  rw [hmod] at hnd
  exact absurd hnd (by decide)

private lemma primes45_covers : ∀ d : Nat, d ≤ 45 → 2 ≤ d → ∃ q ∈ primes45, q ∣ d := by
  have hchk : allInPow2Bounded 45
      (fun d => if 2 ≤ d then primes45.any (fun q => d % q == 0) else true) 6 = true := by
    decide
  have hspec := allInPow2Bounded_spec 45 _ 6 hchk
  intro d hd45 hd2
  have hd := hspec d (by omega) hd45
  rw [if_pos hd2, List.any_eq_true] at hd
  rcases hd with ⟨q, hq, hmod⟩
  exact ⟨q, hq, Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)⟩

private lemma primes1023_covers : ∀ d : Nat, d ≤ 1023 → 2 ≤ d → ∃ q ∈ primes1023, q ∣ d := by
  have hchk : allInPow2Bounded 1023
      (fun d => if 2 ≤ d then primes1023.any (fun q => d % q == 0) else true) 10 = true := by
    decide +kernel
  have hspec := allInPow2Bounded_spec 1023 _ 10 hchk
  intro d hd1023 hd2
  have hd := hspec d (by omega) hd1023
  rw [if_pos hd2, List.any_eq_true] at hd
  rcases hd with ⟨q, hq, hmod⟩
  exact ⟨q, hq, Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)⟩

private lemma prime_of_isPrimeSmallBool (p : Nat) (h : isPrimeSmallBool p = true) :
    Nat.Prime p := by
  simp only [isPrimeSmallBool, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨hp2, hp2046⟩, hrem⟩
  by_cases hmem : p ∈ primes45
  · exact primes45_all_prime p hmem
  · refine prime_of_no_dvd_45 p hp2 hp2046 ?_
    intro d hd2 hd45 hdvd
    rcases primes45_covers d hd45 hd2 with ⟨q, hq, hqd⟩
    have hqp := dvd_trans hqd hdvd
    have h1 := hrem q hq
    have hne : (p == q) = false := by
      cases heq : p == q
      · rfl
      · exact absurd (beq_iff_eq.mp heq) (fun hpq => hmem (hpq ▸ hq))
    rw [hne, Bool.false_or] at h1
    have hmod0 : p % q = 0 := Nat.mod_eq_zero_of_dvd hqp
    rw [hmod0] at h1
    exact absurd h1 (by decide)

private lemma coprime_of_isGoodQBool (a Q : Nat) (ha1 : 1 ≤ a) (ha2 : a ≤ 2046)
    (hQ : isGoodQBool Q = true) : Nat.Coprime a Q := by
  simp only [isGoodQBool, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, List.all_eq_true] at hQ
  rcases hQ with rfl | ⟨⟨hQlo, hQhi⟩, hQpr⟩
  · exact Nat.coprime_one_right a
  · by_contra hnc
    set g := Nat.gcd a Q
    have hg1 : g ≠ 1 := fun h1 => hnc (Nat.coprime_iff_gcd_eq_one.mpr h1)
    have hga : g ∣ a := Nat.gcd_dvd_left a Q
    have hgQ : g ∣ Q := Nat.gcd_dvd_right a Q
    have hg0 : g ≠ 0 := fun h0 => by
      rw [h0, zero_dvd_iff] at hga
      omega
    set p := g.minFac
    have hp_prime : Nat.Prime p := Nat.minFac_prime hg1
    have hp_dvd_g : p ∣ g := Nat.minFac_dvd g
    have hp_dvd_a : p ∣ a := dvd_trans hp_dvd_g hga
    have hp_dvd_Q : p ∣ Q := dvd_trans hp_dvd_g hgQ
    have hp_le : p ≤ 2046 := le_trans (Nat.le_of_dvd (by omega) hp_dvd_a) ha2
    by_cases hp1023 : p ≤ 1023
    · rcases primes1023_covers p hp1023 hp_prime.two_le with ⟨q, hq, hqp⟩
      have hqQ : q ∣ Q := dvd_trans hqp hp_dvd_Q
      have h1 := hQpr q hq
      rw [Nat.mod_eq_zero_of_dvd hqQ] at h1
      exact absurd h1 (by decide)
    · rcases hp_dvd_Q with ⟨r, hr⟩
      have hr_lt : r < 1024 := by nlinarith
      have hr2 : 2 ≤ r := by
        rcases Nat.lt_trichotomy r 1 with hr0 | hr1 | hrgt
        · have : r = 0 := by omega
          rw [this, mul_zero] at hr; omega
        · rw [hr1, mul_one] at hr; omega
        · exact hrgt
      rcases primes1023_covers r (by omega) hr2 with ⟨q, hq, hqr⟩
      have hqQ : q ∣ Q := dvd_trans hqr ⟨p, by rw [hr, mul_comm]⟩
      have h1 := hQpr q hq
      rw [Nat.mod_eq_zero_of_dvd hqQ] at h1
      exact absurd h1 (by decide)

private lemma mem_mulPowList_of_dvd {p : Nat} :
    ∀ (k e : Nat) (ds : List Nat) (d : Nat),
      d ∈ ds → k ≤ e → d * p ^ k ∈ mulPowList p e ds
  | 0, e, ds, d, hd, _ => by
    rw [pow_zero, mul_one]
    cases e with
    | zero => exact hd
    | succ e' => exact List.mem_append_left _ hd
  | k + 1, 0, _, _, _, hk => by omega
  | k + 1, e + 1, ds, d, hd, hk => by
    simp only [mulPowList]
    apply List.mem_append_right
    have hdp : d * p ∈ ds.map (· * p) := List.mem_map.mpr ⟨d, hd, rfl⟩
    have hEq : d * p ^ (k + 1) = (d * p) * p ^ k := by rw [pow_succ']; ring
    rw [hEq]
    exact mem_mulPowList_of_dvd k e (ds.map (· * p)) (d * p) hdp (by omega)

private lemma dvd_prime_pow_mul {p e R a : Nat} (hp : Nat.Prime p)
    (h : a ∣ p ^ e * R) : ∃ k ≤ e, ∃ y, y ∣ R ∧ a = y * p ^ k := by
  induction e generalizing a with
  | zero =>
    rw [pow_zero, one_mul] at h
    exact ⟨0, le_rfl, a, h, by ring⟩
  | succ e ih =>
    by_cases hpa : p ∣ a
    · rcases hpa with ⟨a', ha'⟩
      have ha'_dvd : a' ∣ p ^ e * R := by
        rcases h with ⟨t, ht⟩
        refine ⟨t, ?_⟩
        have hp0 : 0 < p := hp.pos
        have heq : p * (p ^ e * R) = p * (a' * t) := by
          calc p * (p ^ e * R) = p ^ (e + 1) * R := by rw [pow_succ']; ring
            _ = a * t := ht
            _ = p * (a' * t) := by rw [ha']; ring
        exact Nat.mul_left_cancel hp0 heq
      rcases ih ha'_dvd with ⟨k, hk, y, hy, ha'eq⟩
      refine ⟨k + 1, Nat.succ_le_succ hk, y, hy, ?_⟩
      rw [ha', ha'eq, pow_succ]
      ring
    · have hcop : Nat.Coprime a p := (hp.coprime_iff_not_dvd.mpr hpa).symm
      have hcop_pow : Nat.Coprime a (p ^ (e + 1)) := hcop.pow_right (e + 1)
      have haR : a ∣ R := hcop_pow.dvd_of_dvd_mul_left h
      exact ⟨0, Nat.zero_le _, a, haR, by ring⟩

private lemma mem_divisorsFromFactors_of_dvd :
    ∀ (ps : List (Nat × Nat)) (a : Nat),
      (∀ pe ∈ ps, Nat.Prime pe.1) → a ∣ prodPow ps → a ∈ divisorsFromFactors ps
  | [], a, _, ha => by
    simp only [prodPow] at ha
    have ha1 : a = 1 := Nat.eq_one_of_dvd_one ha
    subst ha1
    simp [divisorsFromFactors]
  | (p, e) :: rest, a, hpr, ha => by
    have hp : Nat.Prime p := hpr (p, e) (List.mem_cons_self)
    have hrest : ∀ pe ∈ rest, Nat.Prime pe.1 := fun pe hpe => hpr pe (List.mem_cons_of_mem _ hpe)
    simp only [prodPow] at ha
    rcases dvd_prime_pow_mul hp ha with ⟨k, hk, y, hy_dvd, ha_eq⟩
    have hy_mem : y ∈ divisorsFromFactors rest :=
      mem_divisorsFromFactors_of_dvd rest y hrest hy_dvd
    rw [ha_eq]
    exact mem_mulPowList_of_dvd k e (divisorsFromFactors rest) y hy_mem hk

private lemma checkBiCert_of_biBucketOk :
    ∀ (len base : Nat) (es : List (Nat × List (Nat × Nat) × Nat)),
      biBucketOk base len es = true →
      ∀ bi : Nat, base ≤ bi → bi < base + len →
        ∃ ps Q, checkBiCert (bi, ps, Q) = true
  | 0, _, [], _, _, h1, h2 => by omega
  | 0, _, _ :: _, h, _, _, _ => by simp [biBucketOk] at h
  | _ + 1, _, [], h, _, _, _ => by simp [biBucketOk] at h
  | len + 1, base, e :: es, h, bi, h1, h2 => by
    simp only [biBucketOk, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨he1, heok⟩, hrest⟩
    by_cases hEq : bi = base
    · subst hEq
      refine ⟨e.2.1, e.2.2, ?_⟩
      have he : (e.1, e.2.1, e.2.2) = e := rfl
      rw [he1] at he
      rwa [he]
    · exact checkBiCert_of_biBucketOk len (base + 1) es hrest bi (by omega) (by omega)

private lemma exists_biCert (bi : Nat) (hbi : bi < 1023) :
    ∃ ps Q, checkBiCert (bi, ps, Q) = true := by
  by_cases h512 : bi < 512
  · by_cases h256 : bi < 256
    · by_cases h128 : bi < 128
      · by_cases h64 : bi < 64
        · exact checkBiCert_of_biBucketOk 64 0 biChunk0 biChunkCert0 bi (by omega) (by omega)
        · exact checkBiCert_of_biBucketOk 64 64 biChunk1 biChunkCert1 bi (by omega) (by omega)
      · by_cases h192 : bi < 192
        · exact checkBiCert_of_biBucketOk 64 128 biChunk2 biChunkCert2 bi (by omega) (by omega)
        · exact checkBiCert_of_biBucketOk 64 192 biChunk3 biChunkCert3 bi (by omega) (by omega)
    · by_cases h384 : bi < 384
      · by_cases h320 : bi < 320
        · exact checkBiCert_of_biBucketOk 64 256 biChunk4 biChunkCert4 bi (by omega) (by omega)
        · exact checkBiCert_of_biBucketOk 64 320 biChunk5 biChunkCert5 bi (by omega) (by omega)
      · by_cases h448 : bi < 448
        · exact checkBiCert_of_biBucketOk 64 384 biChunk6 biChunkCert6 bi (by omega) (by omega)
        · exact checkBiCert_of_biBucketOk 64 448 biChunk7 biChunkCert7 bi (by omega) (by omega)
  · by_cases h768 : bi < 768
    · by_cases h640 : bi < 640
      · by_cases h576 : bi < 576
        · exact checkBiCert_of_biBucketOk 64 512 biChunk8 biChunkCert8 bi (by omega) (by omega)
        · exact checkBiCert_of_biBucketOk 64 576 biChunk9 biChunkCert9 bi (by omega) (by omega)
      · by_cases h704 : bi < 704
        · exact checkBiCert_of_biBucketOk 64 640 biChunk10 biChunkCert10 bi (by omega) (by omega)
        · exact checkBiCert_of_biBucketOk 64 704 biChunk11 biChunkCert11 bi (by omega) (by omega)
    · by_cases h896 : bi < 896
      · by_cases h832 : bi < 832
        · exact checkBiCert_of_biBucketOk 64 768 biChunk12 biChunkCert12 bi (by omega) (by omega)
        · exact checkBiCert_of_biBucketOk 64 832 biChunk13 biChunkCert13 bi (by omega) (by omega)
      · by_cases h960 : bi < 960
        · exact checkBiCert_of_biBucketOk 64 896 biChunk14 biChunkCert14 bi (by omega) (by omega)
        · exact checkBiCert_of_biBucketOk 63 960 biChunk15 biChunkCert15 bi (by omega) (by omega)

private lemma mem_reducedFormsLit_of_mem_reducedForms (f : ℕ × ℕ × ℤ)
    (hf : f ∈ reducedForms) : f ∈ reducedFormsLit := by
  have hs : s = 2046 := by decide
  have hD : D = 4190205 := by decide
  unfold reducedForms at hf
  rw [List.mem_flatMap] at hf
  rcases hf with ⟨ai, hai, hf⟩
  rw [List.mem_range, hs] at hai
  rw [List.mem_filterMap] at hf
  rcases hf with ⟨bi, hbi, hf⟩
  rw [List.mem_range, hs] at hbi
  have hbi1023 : bi < 1023 := by omega
  dsimp only at hf
  rw [hs, hD] at hf
  have hb_le : 2 * bi + 1 ≤ 2046 := by omega
  rw [dif_pos hb_le] at hf
  split at hf
  swap
  · cases hf
  rename_i hdiv
  split at hf
  swap
  · cases hf
  rename_i hcond
  have hfEq : (ai + 1, 2 * bi + 1,
      (((2 * bi + 1 : ℕ) : ℤ) ^ 2 - (4190205 : ℤ)) / ((4 * (ai + 1) : ℕ) : ℤ)) = f :=
    Option.some.inj hf
  set a : ℕ := ai + 1
  set b : ℕ := 2 * bi + 1
  set num : ℤ := (b : ℤ) ^ 2 - (4190205 : ℤ)
  set den : ℤ := ((4 * a : ℕ) : ℤ)
  set c : ℤ := num / den
  have ha1 : 1 ≤ a := by omega
  have ha2046 : a ≤ 2046 := by omega
  have hdiv0 : num % den = 0 := beq_iff_eq.mp hdiv
  have hmul_c : den * c = num := by
    have he := Int.mul_ediv_add_emod num den
    rw [hdiv0, add_zero] at he
    exact he
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hcond
  rcases hcond with ⟨⟨hc_ne, hlo⟩, hhi⟩
  set M : ℕ := 1047551 - bi * (bi + 1)
  have hbi_mul : bi * (bi + 1) ≤ 1045506 := by nlinarith
  have hM_pos : 1 ≤ M := by omega
  have hM_cast : (M : ℤ) = 1047551 - (bi : ℤ) * ((bi : ℤ) + 1) := by
    rw [Int.ofNat_sub (by omega)]; push_cast; ring
  have hnum_eq : num = -4 * (M : ℤ) := by
    dsimp only [num, b]
    push_cast
    rw [hM_cast]
    ring
  have hden_eq : den = 4 * (a : ℤ) := by dsimp only [den]; push_cast; ring
  have hamZ : (a : ℤ) * (-c) = (M : ℤ) := by
    have h4 : 4 * ((a : ℤ) * (-c)) = 4 * (M : ℤ) := by
      calc 4 * ((a : ℤ) * (-c)) = -(den * c) := by rw [hden_eq]; ring
        _ = -num := by rw [hmul_c]
        _ = 4 * (M : ℤ) := by rw [hnum_eq]; ring
    linarith
  have hc_neg : 0 ≤ -c := by nlinarith
  set mNat : ℕ := (-c).natAbs
  have hmNatZ : (mNat : ℤ) = -c := Int.natAbs_of_nonneg hc_neg
  have ham : a * mNat = M := by
    have : ((a * mNat : ℕ) : ℤ) = (M : ℤ) := by
      push_cast; rw [hmNatZ]; exact hamZ
    exact_mod_cast this
  have ha_dvd_M : a ∣ M := ⟨mNat, ham.symm⟩
  have hm_div : M / a = mNat := by
    rw [← ham, Nat.mul_div_cancel_left mNat (by omega)]
  have hc_eq : c = -(mNat : ℤ) := by linarith
  rcases exists_biCert bi hbi1023 with ⟨ps, Q, hcert⟩
  simp only [checkBiCert, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq, List.all_eq_true] at hcert
  rcases hcert with ⟨⟨⟨hprod, hps⟩, hQmem⟩, hdivs⟩
  have hQgood : isGoodQBool Q = true := by
    rcases hQmem with rfl | hQm
    · simp [isGoodQBool]
    · have hmem : Q ∈ distinctQs := (memNat_eq_true Q distinctQs).mp hQm
      have hok := distinctQs_ok
      rw [List.all_eq_true] at hok
      exact hok Q hmem
  have hcop : Nat.Coprime a Q := coprime_of_isGoodQBool a Q ha1 ha2046 hQgood
  have ha_dvd_prod : a ∣ prodPow ps := by
    dsimp only [M] at ha_dvd_M
    rw [← hprod] at ha_dvd_M
    exact hcop.dvd_of_dvd_mul_right ha_dvd_M
  have hpr : ∀ pe ∈ ps, Nat.Prime pe.1 := fun pe hpe =>
    prime_of_isPrimeSmallBool pe.1 (hps pe hpe)
  have ha_mem : a ∈ divisorsFromFactors ps :=
    mem_divisorsFromFactors_of_dvd ps a hpr ha_dvd_prod
  have hda := hdivs a ha_mem
  have hcond_a : (decide (1 ≤ a) && decide (a ≤ 2046) &&
      decide (2046 - b < 2 * a) && decide (2 * a < 2046 + b)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨ha1, ha2046⟩, hlo⟩, hhi⟩
  rw [if_pos hcond_a] at hda
  have hmem_rf : (a, b, -(mNat : ℤ)) ∈ reducedFormsLit := by
    have h1 := (memForm_eq_true (a, b, -((M / a : ℕ) : ℤ)) reducedFormsLit).mp hda
    rwa [hm_div] at h1
  rwa [← hfEq, ← hc_eq]

private lemma cycleMinGo_of_bounded (f : ℕ × ℕ × ℤ) :
    ∀ (fuel n : Nat) (g best m : ℕ × ℕ × ℤ),
      fuel ≤ n → cycleMinBounded f g fuel best = some m →
      cycleMin.go f g n best = m
  | 0, _, _, _, _, _, h => by simp [cycleMinBounded] at h
  | fuel + 1, n, g, best, m, hle, h => by
    have hn0 : n ≠ 0 := by omega
    conv_lhs => unfold cycleMin.go
    rw [if_neg hn0]
    dsimp only
    simp only [cycleMinBounded] at h
    by_cases hgf : rho g = f
    · rw [if_pos hgf]
      rw [if_pos hgf] at h
      exact Option.some.inj h
    · rw [if_neg hgf]
      rw [if_neg hgf] at h
      exact cycleMinGo_of_bounded f fuel (n - 1) (rho g)
        (if key (rho g) < key best then rho g else best) m (by omega) h

private lemma mem_edsLit_of_batch {l : List (ℕ × ℕ × ℤ)}
    (hbatch : checkCycleMinBatch l = true) {f : ℕ × ℕ × ℤ} (hf : f ∈ l) :
    cycleMin f ∈ edsLit := by
  have hs : s = 2046 := by decide
  unfold checkCycleMinBatch at hbatch
  rw [List.all_eq_true] at hbatch
  have h1 := hbatch f hf
  try dsimp only at h1
  cases hcb : cycleMinBounded f f __FUEL__ f with
  | none =>
    rw [hcb] at h1
    try dsimp only at h1
    exact absurd h1 (by decide)
  | some m =>
    rw [hcb] at h1
    try dsimp only at h1
    have hmem : m ∈ edsLit := (memForm_eq_true m edsLit).mp h1
    have hcm : cycleMin f = m := by
      unfold cycleMin
      rw [hs]
      exact cycleMinGo_of_bounded f __FUEL__ 2046 f f m (by decide) hcb
    rwa [hcm]

private lemma mem_edsLit_of_mem_reducedForms (f : ℕ × ℕ × ℤ)
    (hf : f ∈ reducedForms) : cycleMin f ∈ edsLit := by
  have hrl := mem_reducedFormsLit_of_mem_reducedForms f hf
  simp only [reducedFormsLit, List.mem_append] at hrl
  rcases hrl with (((((((h | h) | h) | h) | h) | h) | h) | h)
  · exact mem_edsLit_of_batch cycleMinCert0 h
  · exact mem_edsLit_of_batch cycleMinCert1 h
  · exact mem_edsLit_of_batch cycleMinCert2 h
  · exact mem_edsLit_of_batch cycleMinCert3 h
  · exact mem_edsLit_of_batch cycleMinCert4 h
  · exact mem_edsLit_of_batch cycleMinCert5 h
  · exact mem_edsLit_of_batch cycleMinCert6 h
  · exact mem_edsLit_of_batch cycleMinCert7 h

theorem no_bounded_generator_between_distinct_cycles :
    ∀ f ∈ cycleReps, ∀ g ∈ cycleReps,
      cycleMin f ≠ cycleMin g → hasBoundedGenerator f g = false := by
  intro f hf g hg hne
  have hf' : f ∈ reducedForms.map cycleMin := by
    simpa only [cycleReps, List.mem_toFinset] using hf
  have hg' : g ∈ reducedForms.map cycleMin := by
    simpa only [cycleReps, List.mem_toFinset] using hg
  have hfe : f ∈ edsLit := by
    rcases List.mem_map.mp hf' with ⟨f0, hf0, rfl⟩
    exact mem_edsLit_of_mem_reducedForms f0 hf0
  have hge : g ∈ edsLit := by
    rcases List.mem_map.mp hg' with ⟨g0, hg0, rfl⟩
    exact mem_edsLit_of_mem_reducedForms g0 hg0
  have h1 := masterFast
  dsimp only [edsAllPairsLit] at h1
  simp only [Bool.and_eq_true, List.all_eq_true] at h1
  rcases h1 with ⟨hok, hpairs⟩
  have hokf : edsOk f = true := hok f hfe
  have hokg : edsOk g = true := hok g hge
  have hne_fg : f ≠ g := fun heq => hne (congrArg cycleMin heq)
  have hbeq_false : beqForm f g = false := by
    cases hb : beqForm f g
    · rfl
    · exact absurd ((beqForm_eq_true f g).mp hb) hne_fg
  have hp2 := hpairs f hfe g hge
  rw [if_neg (by simp [hbeq_false])] at hp2
  simp only [Bool.not_eq_true'] at hp2
  cases hbg : hasBoundedGenerator f g
  · rfl
  · exfalso
    have htight := hasBoundedGenerator_imp_tight f g hokf hokg hbg
    have hkern := hasBoundedGeneratorTight_imp_kernel f g hokf hokg htight
    rw [hkern] at hp2
    exact absurd hp2 (by decide)"""


def build_new_block_3(fuel: int) -> str:
    return NEW_BLOCK_3_TEMPLATE.replace("__FUEL__", str(fuel))


def main() -> None:
    if len(sys.argv) != 2:
        sys.exit("Usage: python3 patch_lower_bound_final.py <path/to/StarkClassNumberLowerBound.lean>")

    path = pathlib.Path(sys.argv[1])
    bak = path.with_suffix(path.suffix + ".bak")
    src_path = bak if bak.exists() else path
    src = src_path.read_text(encoding="utf-8")
    eol = "\r\n" if "\r\n" in src else "\n"
    norm = src.replace("\r\n", "\n")

    reduced, eds, max_len, primes45, primes1023, bi_certs, distinct_qs = compute_certificate_data()
    print(f"Computed {len(reduced)} reduced forms, {len(eds)} cycle reps, "
          f"max cycle length {max_len}, {len(distinct_qs)} distinct Q cofactors.")

    new_block_2, fuel = build_new_block_2(
        reduced, eds, max_len, primes45, primes1023, bi_certs, distinct_qs
    )
    new_block_3 = build_new_block_3(fuel)

    patched = replace_exact(norm, OLD_BLOCK_1, NEW_BLOCK_1, "bsqrt11/bsqrt22 + isSqModFast")
    patched = replace_exact(patched, OLD_DEDUP, NEW_DEDUP, "mem_dedupNAux cond fix")
    patched = replace_exact(patched, OLD_BLOCK_2, new_block_2, "literal eds + certs")
    patched = replace_exact(patched, OLD_ROOTS_SPEC, NEW_ROOTS_SPEC, "roots_mem_spec")
    patched = replace_exact(patched, OLD_COORDS_OMEGA, NEW_COORDS_OMEGA, "coords_omegaOCoords")
    patched = replace_exact(patched, OLD_IMP_TIGHT_TAIL, NEW_IMP_TIGHT_TAIL, "hasBoundedGenerator_imp_tight fixes")
    patched = replace_exact(patched, OLD_GENUS_MOD, NEW_GENUS_MOD, "genusOkPos_of_sq")
    patched = replace_exact(patched, OLD_GENUS_NEG_MOD, NEW_GENUS_NEG_MOD, "genusOkNeg_of_sq")
    patched = replace_exact(patched, OLD_BLOCK_3, new_block_3, "proofs + no_bounded_generator")

    if not bak.exists():
        bak.write_text(src, encoding="utf-8")
    path.write_text(patched.replace("\n", eol), encoding="utf-8")
    print(f"Wrote patched {path} (original preserved at {bak}).")


if __name__ == "__main__":
    main()