#!/usr/bin/env python3
from pathlib import Path
import subprocess
import sys

ROOT = Path.cwd()
PATCHER = ROOT / "patch_d12_decide.py"
src = PATCHER.read_text()

replacements = [
    # 1. Mark heavy integer-scaled defs @[irreducible] to block Meta.whnf expansion
    ("private def gcdSafe :", "@[irreducible] private def gcdSafe :"),
    ("private def kaddZ (", "@[irreducible] private def kaddZ ("),
    ("private def kmulZ (", "@[irreducible] private def kmulZ ("),
    ("private def gcdAcc (", "@[irreducible] private def gcdAcc ("),
    ("private def gcdE8 (", "@[irreducible] private def gcdE8 ("),
    ("private def reduceDen (", "@[irreducible] private def reduceDen ("),
    ("private def ofPairListAux :", "@[irreducible] private def ofPairListAux :"),
    ("private def ofPairList (", "@[irreducible] private def ofPairList ("),
    # 2. Use `unfold` (not `dsimp only`) on @[irreducible] defs inside their own lemmas
    ("  dsimp only [kaddZ]\n", "  unfold kaddZ\n"),
    ("  dsimp only [kmulZ]\n", "  unfold kmulZ\n"),
    ("  dsimp only [gcdE8]\n", "  unfold gcdE8\n"),
    ("  dsimp only [reduceDen]\n", "  unfold reduceDen\n"),
    (
        "private lemma ofPairListAux_valid (i : ℕ) (ps : List (ℤ × ℕ)) (hps : ∀ p ∈ ps, 0 < p.2) :\n"
        "    (ofPairListAux i ps).Valid := by\n"
        "  induction ps generalizing i with\n"
        "  | nil => exact zeroK16Z_valid\n",
        "private lemma ofPairListAux_valid (i : ℕ) (ps : List (ℤ × ℕ)) (hps : ∀ p ∈ ps, 0 < p.2) :\n"
        "    (ofPairListAux i ps).Valid := by\n"
        "  induction ps generalizing i with\n"
        "  | nil => simp only [ofPairListAux]; exact zeroK16Z_valid\n",
    ),
    (
        "private lemma ofPairList_valid (ps : List (ℤ × ℕ)) (h : pairsValid ps = true) :\n"
        "    (ofPairList ps).Valid :=\n"
        "  ofPairListAux_valid 0 ps (pairsValid_spec h).2\n",
        "private lemma ofPairList_valid (ps : List (ℤ × ℕ)) (h : pairsValid ps = true) :\n"
        "    (ofPairList ps).Valid := by\n"
        "  unfold ofPairList\n"
        "  exact ofPairListAux_valid 0 ps (pairsValid_spec h).2\n",
    ),
    (
        "private lemma evalK16Z_ofPairList (ps : List (ℤ × ℕ)) (h : pairsValid ps = true) :\n"
        "    evalK16Z g0C (ofPairList ps) = evalK16 g0C (ps.map fun p => (p.1 : ℚ) / (p.2 : ℚ)) := by\n"
        "  have hs := pairsValid_spec h\n",
        "private lemma evalK16Z_ofPairList (ps : List (ℤ × ℕ)) (h : pairsValid ps = true) :\n"
        "    evalK16Z g0C (ofPairList ps) = evalK16 g0C (ps.map fun p => (p.1 : ℚ) / (p.2 : ℚ)) := by\n"
        "  unfold ofPairList\n"
        "  have hs := pairsValid_spec h\n",
    ),
    # 3. Eliminate `congr 1` in phiZ_reduceREltZ
    (
        "    dsimp only\n"
        "    congr 1\n"
        "    unfold evalKeyZ\n"
        "    rw [evalK16Z_reduceDen g0C q.2 hq.2]\n",
        "    dsimp only\n"
        "    have hev : evalKeyZ q.1 (reduceDen q.2) = evalKeyZ q.1 q.2 := by\n"
        "      unfold evalKeyZ; rw [evalK16Z_reduceDen g0C q.2 hq.2]\n"
        "    rw [hev]\n",
    ),
    # 4. Explicit args to kmulZ_valid in rSQZ_valid / rSQZ_phi
    ("kmulZ_valid _ _ CM7Z_valid IN5VZ_valid", "kmulZ_valid CM7Z IN5VZ CM7Z_valid IN5VZ_valid"),
    ("kmulZ_valid _ _ CM8Z_valid IN0VZ_valid", "kmulZ_valid CM8Z IN0VZ CM8Z_valid IN0VZ_valid"),
    ("kmulZ_valid _ _ CM10Z_valid IN0VZ_valid", "kmulZ_valid CM10Z IN0VZ CM10Z_valid IN0VZ_valid"),
    ("kmulZ_valid _ _ CM11Z_valid IN1VZ_valid", "kmulZ_valid CM11Z IN1VZ CM11Z_valid IN1VZ_valid"),
    # 5. Kernel decide (`decide +kernel`) on K16Z/REltZ checks (zero extra axioms)
    (
        "private theorem e2_unit_Z :\n"
        "    isOneKZ (kaddZ (kmulZ C2HZ C2HZ) (kmulZ S2HZ S2HZ)) = true := by decide\n"
        "\n"
        "private theorem D5V_cert_eq_Z :\n"
        "    eqK16Z\n"
        "      (kaddZ (kmulZ OA5Z OA5Z) (kscaleZ (-4) OB5Z))\n"
        "      (kaddZ (kmulZ (ofPairList [(4017146108179, 2000000000000), (1, 1)]) (ofPairList qD5VP))\n"
        "             (ofPairList [pmD5VP])) = true := by decide\n",
        "private theorem e2_unit_Z :\n"
        "    isOneKZ (kaddZ (kmulZ C2HZ C2HZ) (kmulZ S2HZ S2HZ)) = true := by decide +kernel\n"
        "\n"
        "private theorem D5V_cert_eq_Z :\n"
        "    eqK16Z\n"
        "      (kaddZ (kmulZ OA5Z OA5Z) (kscaleZ (-4) OB5Z))\n"
        "      (kaddZ (kmulZ (ofPairList [(4017146108179, 2000000000000), (1, 1)]) (ofPairList qD5VP))\n"
        "             (ofPairList [pmD5VP])) = true := by decide +kernel\n",
    ),
    (
        "private theorem u1_unitZ : isOneREltZ (rmulZ rU1Z rU1iZ) = true := by decide\n",
        "private theorem u1_unitZ : isOneREltZ (rmulZ rU1Z rU1iZ) = true := by decide +kernel\n",
    ),
    (
        "private theorem coord_moduli_Z :\n"
        "    (List.range 12).all (fun k => eqREltModK (rmulZ (rZBZ k) (rZZ k)) (modKZ k)) = true := by\n"
        "  decide\n"
        "\n"
        "private theorem zeta_pow12_Z : isOneREltZ (zpowZ 12) = true := by decide\n",
        "private theorem coord_moduli_Z :\n"
        "    (List.range 12).all (fun k => eqREltModK (rmulZ (rZBZ k) (rZZ k)) (modKZ k)) = true := by\n"
        "  decide +kernel\n"
        "\n"
        "private theorem zeta_pow12_Z : isOneREltZ (zpowZ 12) = true := by decide +kernel\n",
    ),
    (
        'f"private theorem stratumZ_{i} : checkStratumZ {i} = true := by decide"',
        'f"private theorem stratumZ_{i} : checkStratumZ {i} = true := by decide +kernel"',
    ),
]

for old, new in replacements:
    assert old in src, f"Pattern not found:\n{old}"
    src = src.replace(old, new)

PATCHER.write_text(src)
print("Patched patch_d12_decide.py (v3) successfully.")
raise SystemExit(subprocess.run([sys.executable, str(PATCHER)], cwd=ROOT).returncode)