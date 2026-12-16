#!/usr/bin/env python3
from pathlib import Path
import subprocess
import sys

ROOT = Path.cwd()
PATCHER = ROOT / "patch_d12_decide.py"
src = PATCHER.read_text()

replacements = [
    # 1. Make K16Z.Valid a structure so isDefEq matches it without unfolding reduceDen / ofPairListAux
    (
        "private def K16Z.Valid (v : K16Z) : Prop := 0 < v.den\n",
        "private structure K16Z.Valid (v : K16Z) : Prop where\n  den_pos : 0 < v.den\n",
    ),
    (
        "private lemma zeroK16Z_valid : zeroK16Z.Valid := by simp [zeroK16Z, K16Z.Valid]\n"
        "private lemma oneK16Z_valid : oneK16Z.Valid := by simp [oneK16Z, K16Z.Valid]\n"
        "\n"
        "private lemma kscaleZ_valid (c : ℤ) (v : K16Z) (hv : v.Valid) : (kscaleZ c v).Valid := hv\n"
        "private lemma div2Z_valid (v : K16Z) (hv : v.Valid) : (div2Z v).Valid := by\n"
        "  simp only [K16Z.Valid, div2Z] at hv ⊢\n"
        "  omega\n"
        "\n"
        "private lemma kaddZ_valid (x y : K16Z) (hx : x.Valid) (hy : y.Valid) : (kaddZ x y).Valid := by\n"
        "  dsimp only [K16Z.Valid, kaddZ] at hx hy ⊢\n"
        "  split_ifs\n"
        "  · exact hx\n"
        "  · set d := gcdSafe 256 x.den y.den\n"
        "    have hd_pos : 0 < d := gcdSafe_pos 256 x.den y.den hy\n"
        "    have hg2 : d ∣ y.den := (gcdSafe_dvd 256 x.den y.den).2\n"
        "    have hsx_pos : 0 < y.den / d := Nat.div_pos (Nat.le_of_dvd hy hg2) hd_pos\n"
        "    exact Nat.mul_pos hsx_pos hx\n"
        "\n"
        "private lemma kmulZ_valid (a b : K16Z) (ha : a.Valid) (hb : b.Valid) : (kmulZ a b).Valid := by\n"
        "  dsimp only [K16Z.Valid, kmulZ] at ha hb ⊢\n"
        "  split_ifs <;> first\n"
        "    | exact zeroK16Z_valid\n"
        "    | exact ha\n"
        "    | exact hb\n"
        "    | exact Nat.mul_pos ha hb\n",
        "private lemma zeroK16Z_valid : zeroK16Z.Valid := ⟨by simp [zeroK16Z]⟩\n"
        "private lemma oneK16Z_valid : oneK16Z.Valid := ⟨by simp [oneK16Z]⟩\n"
        "\n"
        "private lemma kscaleZ_valid (c : ℤ) (v : K16Z) (hv : v.Valid) : (kscaleZ c v).Valid := ⟨hv.den_pos⟩\n"
        "private lemma div2Z_valid (v : K16Z) (hv : v.Valid) : (div2Z v).Valid := by\n"
        "  refine ⟨?_⟩\n"
        "  have hv' := hv.den_pos\n"
        "  dsimp only [div2Z]\n"
        "  omega\n"
        "\n"
        "private lemma kaddZ_valid (x y : K16Z) (hx : x.Valid) (hy : y.Valid) : (kaddZ x y).Valid := by\n"
        "  refine ⟨?_⟩\n"
        "  have hx' := hx.den_pos\n"
        "  have hy' := hy.den_pos\n"
        "  dsimp only [kaddZ]\n"
        "  split_ifs\n"
        "  · exact hx'\n"
        "  · set d := gcdSafe 256 x.den y.den\n"
        "    have hd_pos : 0 < d := gcdSafe_pos 256 x.den y.den hy'\n"
        "    have hg2 : d ∣ y.den := (gcdSafe_dvd 256 x.den y.den).2\n"
        "    have hsx_pos : 0 < y.den / d := Nat.div_pos (Nat.le_of_dvd hy' hg2) hd_pos\n"
        "    exact Nat.mul_pos hsx_pos hx'\n"
        "\n"
        "private lemma kmulZ_valid (a b : K16Z) (ha : a.Valid) (hb : b.Valid) : (kmulZ a b).Valid := by\n"
        "  have ha' := ha.den_pos\n"
        "  have hb' := hb.den_pos\n"
        "  dsimp only [kmulZ]\n"
        "  split_ifs <;> first\n"
        "    | exact zeroK16Z_valid\n"
        "    | exact ha\n"
        "    | exact hb\n"
        "    | exact ⟨Nat.mul_pos ha' hb'⟩\n",
    ),
    (
        "  dsimp only [K16Z.Valid] at hx hy\n",
        "  have hx := hx.den_pos\n  have hy := hy.den_pos\n",
    ),
    (
        "  dsimp only [K16Z.Valid] at ha hb\n",
        "  have ha := ha.den_pos\n  have hb := hb.den_pos\n",
    ),
    (
        "private lemma reduceDen_valid (v : K16Z) (hv : v.Valid) : (reduceDen v).Valid := by\n"
        "  dsimp only [K16Z.Valid, reduceDen] at hv ⊢\n"
        "  set g1 := gcdE8 v.den v.even\n"
        "  set g  := gcdE8 g1 v.odd\n"
        "  split_ifs with h\n"
        "  · exact hv\n"
        "  · have hg1_pos : 0 < g1 := gcdE8_pos hv _\n"
        "    have hg_pos  : 0 < g  := gcdE8_pos hg1_pos _\n"
        "    have hg_dvd  : g ∣ v.den := Nat.dvd_trans (gcdE8_dvd_init _ _) (gcdE8_dvd_init _ _)\n"
        "    exact Nat.div_pos (Nat.le_of_dvd hv hg_dvd) hg_pos\n",
        "private lemma reduceDen_valid (v : K16Z) (hv : v.Valid) : (reduceDen v).Valid := by\n"
        "  refine ⟨?_⟩\n"
        "  have hv' := hv.den_pos\n"
        "  dsimp only [reduceDen]\n"
        "  set g1 := gcdE8 v.den v.even\n"
        "  set g  := gcdE8 g1 v.odd\n"
        "  split_ifs with h\n"
        "  · exact hv'\n"
        "  · have hg1_pos : 0 < g1 := gcdE8_pos hv' _\n"
        "    have hg_pos  : 0 < g  := gcdE8_pos hg1_pos _\n"
        "    have hg_dvd  : g ∣ v.den := Nat.dvd_trans (gcdE8_dvd_init _ _) (gcdE8_dvd_init _ _)\n"
        "    exact Nat.div_pos (Nat.le_of_dvd hv' hg_dvd) hg_pos\n",
    ),
    (
        "  dsimp only [K16Z.Valid] at hv\n",
        "  have hv := hv.den_pos\n",
    ),
    (
        "private lemma singlePairK16Z_valid (i : ℕ) (nd : ℤ × ℕ) (hd : 0 < nd.2) :\n"
        "    (singlePairK16Z i nd).Valid := by\n"
        "  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>\n"
        "    exact hd\n",
        "private lemma singlePairK16Z_valid (i : ℕ) (nd : ℤ × ℕ) (hd : 0 < nd.2) :\n"
        "    (singlePairK16Z i nd).Valid := by\n"
        "  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>\n"
        "    exact ⟨hd⟩\n",
    ),
    # 2. phiZ_reduceREltZ: use List.map_cons + phiZ_cons instead of rfl on phiZ
    (
        "    have hL : phiZ (reduceREltZ (q :: rest)) = evalKeyZ q.1 (reduceDen q.2) + phiZ (reduceREltZ rest) := rfl\n"
        "    have hR : phiZ (q :: rest) = evalKeyZ q.1 q.2 + phiZ rest := rfl\n"
        "    rw [hL, hR, ih (fun r hr => hA r (List.mem_cons_of_mem _ hr))]\n"
        "    congr 1\n",
        "    have hL : reduceREltZ (q :: rest) = (q.1, reduceDen q.2) :: reduceREltZ rest := by\n"
        "      simp only [reduceREltZ, List.map_cons]\n"
        "    rw [hL, phiZ_cons, phiZ_cons, ih (fun r hr => hA r (List.mem_cons_of_mem _ hr))]\n"
        "    dsimp only\n"
        "    congr 1\n",
    ),
    # 3. rUPHZ_valid case 11: dsimp only [rUPHZ]
    (
        "  · simp only [rUPHZ]\n"
        "    exact rnegZ_valid _ (rmulZ_valid _ _ rP1Z_valid (rmulZ_valid _ _ rX15Z_valid rU1Z_valid))\n",
        "  · dsimp only [rUPHZ]\n"
        "    exact rnegZ_valid _ (rmulZ_valid _ _ rP1Z_valid (rmulZ_valid _ _ rX15Z_valid rU1Z_valid))\n",
    ),
]

for old, new in replacements:
    assert old in src, f"Pattern not found:\n{old}"
    src = src.replace(old, new)

# 4. rUPHZ_phi case 0 only (first occurrence)
old_case0 = "  · rw [rUPHZ, rUPH, roneZ_phi, phi_rone]\n"
new_case0 = (
    "  · have h1 : rUPHZ 0 = roneZ := rfl\n"
    "    have h2 : rUPH 0 = rone := rfl\n"
    "    rw [h1, h2, roneZ_phi, phi_rone]\n"
)
assert old_case0 in src, "Pattern not found for rUPHZ_phi case 0"
src = src.replace(old_case0, new_case0, 1)

PATCHER.write_text(src)
print("Patched patch_d12_decide.py (v2) successfully.")
raise SystemExit(subprocess.run([sys.executable, str(PATCHER)], cwd=ROOT).returncode)