#!/usr/bin/env python3
from pathlib import Path
import subprocess
import sys

ROOT = Path.cwd()
PATCHER = ROOT / "patch_d12_decide.py"
src = PATCHER.read_text()

replacements = [
    # 1. gcdSafe_dvd: only rewrite RHS of ∣
    (
        "      have hdiv : b = a * (b / a) + b % a := (Nat.div_add_mod b a).symm\n"
        "      rw [hdiv]\n",
        "      have hdiv : b = a * (b / a) + b % a := (Nat.div_add_mod b a).symm\n"
        "      conv_rhs => rw [hdiv]\n",
    ),
    # 2. kmulZ_valid: don't run `simp only [zeroK16Z]` on non-zero branches
    (
        "private lemma kmulZ_valid (a b : K16Z) (ha : a.Valid) (hb : b.Valid) : (kmulZ a b).Valid := by\n"
        "  dsimp only [K16Z.Valid, kmulZ] at ha hb ⊢\n"
        "  split_ifs <;> simp only [zeroK16Z] <;> nlinarith\n",
        "private lemma kmulZ_valid (a b : K16Z) (ha : a.Valid) (hb : b.Valid) : (kmulZ a b).Valid := by\n"
        "  dsimp only [K16Z.Valid, kmulZ] at ha hb ⊢\n"
        "  split_ifs <;> first\n"
        "    | exact zeroK16Z_valid\n"
        "    | exact ha\n"
        "    | exact hb\n"
        "    | exact Nat.mul_pos ha hb\n",
    ),
    # 3. phi_insertAdd & phiZ_insertAddZ: rw [hk] instead of subst hk so k' stays in scope
    (
        "          simp only [phi_cons]; subst hk; linear_combination -hz\n"
        "        · rename_i hw\n"
        "          simp only [phi_cons]; subst hk\n",
        "          simp only [phi_cons]; rw [hk]; linear_combination -hz\n"
        "        · rename_i hw\n"
        "          simp only [phi_cons]; rw [hk]\n",
    ),
    (
        "      simp only [phiZ_cons]; subst hk; linear_combination -hz2\n"
        "    · have hk : k = k' := beq_iff_eq.mp hkk\n"
        "      simp only [phiZ_cons]; subst hk\n",
        "      simp only [phiZ_cons]; rw [hk]; linear_combination -hz2\n"
        "    · have hk : k = k' := beq_iff_eq.mp hkk\n"
        "      simp only [phiZ_cons]; rw [hk]\n",
    ),
    # 4. reduceREltZ_valid & phiZ_reduceREltZ: avoid whnf unfolding reduceDen / gcdSafe 256
    (
        "private lemma reduceREltZ_valid (A : REltZ) (hA : REltZ.Valid A) : REltZ.Valid (reduceREltZ A) := by\n"
        "  intro p hp\n"
        "  simp only [reduceREltZ, List.mem_map] at hp\n"
        "  rcases hp with ⟨q, hq, rfl⟩\n"
        "  have h := hA q hq\n"
        "  exact ⟨h.1, reduceDen_valid q.2 h.2⟩\n"
        "\n"
        "private lemma phiZ_reduceREltZ (A : REltZ) (hA : REltZ.Valid A) : phiZ (reduceREltZ A) = phiZ A := by\n"
        "  induction A with\n"
        "  | nil => simp [reduceREltZ]\n"
        "  | cons q rest ih =>\n"
        "    have hq := hA q (by simp)\n"
        "    change phiZ ((q.1, reduceDen q.2) :: reduceREltZ rest) = evalKeyZ q.1 q.2 + phiZ rest\n"
        "    rw [phiZ_cons, ih (fun r hr => hA r (List.mem_cons_of_mem _ hr))]\n"
        "    simp only [evalKeyZ, evalK16Z_reduceDen g0C q.2 hq.2]\n",
        "set_option maxHeartbeats 2000000 in\n"
        "private lemma reduceREltZ_valid (A : REltZ) (hA : REltZ.Valid A) : REltZ.Valid (reduceREltZ A) := by\n"
        "  intro p hp\n"
        "  rw [reduceREltZ, List.mem_map] at hp\n"
        "  rcases hp with ⟨q, hq, hpq⟩\n"
        "  have h := hA q hq\n"
        "  have hp1 : p.1 = q.1 := (congrArg Prod.fst hpq).symm\n"
        "  have hp2 : p.2 = reduceDen q.2 := (congrArg Prod.snd hpq).symm\n"
        "  rw [hp1, hp2]\n"
        "  exact ⟨h.1, reduceDen_valid q.2 h.2⟩\n"
        "\n"
        "set_option maxHeartbeats 2000000 in\n"
        "private lemma phiZ_reduceREltZ (A : REltZ) (hA : REltZ.Valid A) : phiZ (reduceREltZ A) = phiZ A := by\n"
        "  induction A with\n"
        "  | nil => rfl\n"
        "  | cons q rest ih =>\n"
        "    have hq := hA q (by simp)\n"
        "    have hL : phiZ (reduceREltZ (q :: rest)) = evalKeyZ q.1 (reduceDen q.2) + phiZ (reduceREltZ rest) := rfl\n"
        "    have hR : phiZ (q :: rest) = evalKeyZ q.1 q.2 + phiZ rest := rfl\n"
        "    rw [hL, hR, ih (fun r hr => hA r (List.mem_cons_of_mem _ hr))]\n"
        "    congr 1\n"
        "    unfold evalKeyZ\n"
        "    rw [evalK16Z_reduceDen g0C q.2 hq.2]\n",
    ),
    # 5. red2Z_bounds & red2_bounds: project tuple components before omega
    (
        "  simp only [red2Z]\n  split_ifs\n",
        "  dsimp only [red2Z]\n  split_ifs <;> dsimp only\n",
    ),
    (
        "  simp only [red2]\n  split_ifs <;> exact ⟨hcov, by omega, he5, he1⟩\n",
        "  dsimp only [red2]\n  split_ifs <;> dsimp only <;> exact ⟨hcov, by omega, he5, he1⟩\n",
    ),
    # 6. covCorrZ_valid & evalK16Z_covCorrZ: branch on m = 0 before splitting inner ifs
    (
        "private lemma covCorrZ_valid (m : ℕ) (c : K16Z) (hc : c.Valid) : (covCorrZ m c).Valid := by\n"
        "  unfold covCorrZ\n"
        "  split_ifs\n"
        "  · exact hc\n"
        "  · have hr : List.range 4 = [0, 1, 2, 3] := rfl\n"
        "    rw [hr]\n"
        "    simp only [List.foldl_cons, List.foldl_nil]\n"
        "    have s0 := covCorrZ_step m 0 c hc\n"
        "    have s1 := covCorrZ_step m 1 _ s0.1\n"
        "    have s2 := covCorrZ_step m 2 _ s1.1\n"
        "    have s3 := covCorrZ_step m 3 _ s2.1\n"
        "    exact s3.1\n"
        "\n"
        "private lemma evalK16Z_covCorrZ (m : ℕ) (c : K16Z) (hc : c.Valid) :\n"
        "    evalK16Z g0C (covCorrZ m c) = evalK16Z g0C c *\n"
        "      ((if (m >>> 0) &&& 1 == 1 then evalK16 g0C (covK 0) else 1) *\n"
        "       (if (m >>> 1) &&& 1 == 1 then evalK16 g0C (covK 1) else 1) *\n"
        "       (if (m >>> 2) &&& 1 == 1 then evalK16 g0C (covK 2) else 1) *\n"
        "       (if (m >>> 3) &&& 1 == 1 then evalK16 g0C (covK 3) else 1)) := by\n"
        "  unfold covCorrZ\n"
        "  split_ifs with hm\n"
        "  · have hm0 : m = 0 := beq_iff_eq.mp hm\n"
        "    subst hm0; simp\n"
        "  · have hr : List.range 4 = [0, 1, 2, 3] := rfl\n"
        "    rw [hr]\n"
        "    simp only [List.foldl_cons, List.foldl_nil]\n"
        "    have s0 := covCorrZ_step m 0 c hc\n"
        "    have s1 := covCorrZ_step m 1 _ s0.1\n"
        "    have s2 := covCorrZ_step m 2 _ s1.1\n"
        "    have s3 := covCorrZ_step m 3 _ s2.1\n"
        "    rw [s3.2, s2.2, s1.2, s0.2]\n"
        "    ring\n",
        "private lemma covCorrZ_valid (m : ℕ) (c : K16Z) (hc : c.Valid) : (covCorrZ m c).Valid := by\n"
        "  by_cases hm : m = 0\n"
        "  · subst hm; simp [covCorrZ, hc]\n"
        "  · unfold covCorrZ\n"
        "    rw [if_neg (by simpa using hm)]\n"
        "    have hr : List.range 4 = [0, 1, 2, 3] := rfl\n"
        "    rw [hr]\n"
        "    simp only [List.foldl_cons, List.foldl_nil]\n"
        "    have s0 := covCorrZ_step m 0 c hc\n"
        "    have s1 := covCorrZ_step m 1 _ s0.1\n"
        "    have s2 := covCorrZ_step m 2 _ s1.1\n"
        "    have s3 := covCorrZ_step m 3 _ s2.1\n"
        "    exact s3.1\n"
        "\n"
        "private lemma evalK16Z_covCorrZ (m : ℕ) (c : K16Z) (hc : c.Valid) :\n"
        "    evalK16Z g0C (covCorrZ m c) = evalK16Z g0C c *\n"
        "      ((if (m >>> 0) &&& 1 == 1 then evalK16 g0C (covK 0) else 1) *\n"
        "       (if (m >>> 1) &&& 1 == 1 then evalK16 g0C (covK 1) else 1) *\n"
        "       (if (m >>> 2) &&& 1 == 1 then evalK16 g0C (covK 2) else 1) *\n"
        "       (if (m >>> 3) &&& 1 == 1 then evalK16 g0C (covK 3) else 1)) := by\n"
        "  by_cases hm : m = 0\n"
        "  · subst hm\n"
        "    simp [covCorrZ]\n"
        "  · unfold covCorrZ\n"
        "    rw [if_neg (by simpa using hm)]\n"
        "    have hr : List.range 4 = [0, 1, 2, 3] := rfl\n"
        "    rw [hr]\n"
        "    simp only [List.foldl_cons, List.foldl_nil]\n"
        "    have s0 := covCorrZ_step m 0 c hc\n"
        "    have s1 := covCorrZ_step m 1 _ s0.1\n"
        "    have s2 := covCorrZ_step m 2 _ s1.1\n"
        "    have s3 := covCorrZ_step m 3 _ s2.1\n"
        "    rw [s3.2, s2.2, s1.2, s0.2]\n"
        "    ring\n",
    ),
    # 7. norm_num already closes rS1S5Z_phi, rS5Z_phi, zetaZ_phi, rX31cZ_phi
    ("  norm_num [scov_0]\n  ring\n", "  norm_num [scov_0]\n  try ring\n"),
    ("  norm_num [scov_2]\n  ring\n", "  norm_num [scov_2]\n  try ring\n"),
    ("  norm_num [scov_6]\n  ring\n", "  norm_num [scov_6]\n  try ring\n"),
    # 8. rSQZ_valid .. rZBZ_phi maxRecDepth + rw [rUPHZ, rUPH] before zpowZ_phi
    (
        "private lemma rSQZ_valid (k : ℕ) : REltZ.Valid (rSQZ k) := by\n",
        "section BuildTowerZ\nset_option maxRecDepth 8192\nset_option maxHeartbeats 2000000\n\nprivate lemma rSQZ_valid (k : ℕ) : REltZ.Valid (rSQZ k) := by\n",
    ),
    (
        "  · exact zpowZ_phi (by norm_num)\n",
        "  · rw [rUPHZ, rUPH]; exact zpowZ_phi (by norm_num)\n",
    ),
    (
        "private def modKZ : ℕ → K16Z\n",
        "end BuildTowerZ\n\nprivate def modKZ : ℕ → K16Z\n",
    ),
    # 9. Vec12 & Vec12.get newline formatting
    (
        "private structure Vec12 (α : Type) where\n"
        "  v0 : α; v1 : α; v2 : α; v3 : α; v4 : α; v5 : α\n"
        "  v6 : α; v7 : α; v8 : α; v9 : α; v10 : α; v11 : α\n"
        "\n"
        "private def Vec12.get {α : Type} (v : Vec12 α) : ℕ → α\n"
        "  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3 | 4 => v.v4 | 5 => v.v5\n"
        "  | 6 => v.v6 | 7 => v.v7 | 8 => v.v8 | 9 => v.v9 | 10 => v.v10 | _ => v.v11\n",
        "private structure Vec12 (α : Type) where\n"
        "  v0 : α\n  v1 : α\n  v2 : α\n  v3 : α\n  v4 : α\n  v5 : α\n"
        "  v6 : α\n  v7 : α\n  v8 : α\n  v9 : α\n  v10 : α\n  v11 : α\n"
        "\n"
        "private def Vec12.get {α : Type} (v : Vec12 α) : ℕ → α\n"
        "  | 0 => v.v0\n  | 1 => v.v1\n  | 2 => v.v2\n  | 3 => v.v3\n  | 4 => v.v4\n  | 5 => v.v5\n"
        "  | 6 => v.v6\n  | 7 => v.v7\n  | 8 => v.v8\n  | 9 => v.v9\n  | 10 => v.v10\n  | _ => v.v11\n",
    ),
]

for old, new in replacements:
    assert old in src, f"Pattern not found:\n{old}"
    src = src.replace(old, new)

PATCHER.write_text(src)
print("Patched patch_d12_decide.py successfully.")
raise SystemExit(subprocess.run([sys.executable, str(PATCHER)], cwd=ROOT).returncode)