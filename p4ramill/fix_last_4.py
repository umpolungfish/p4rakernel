#!/usr/bin/env python3
import pathlib
import sys


def replace_exact(src: str, old: str, new: str, label: str) -> str:
    count = src.count(old)
    if count != 1:
        raise RuntimeError(
            f"Expected exactly 1 match for '{label}', found {count}."
        )
    return src.replace(old, new, 1)


def main() -> None:
    if len(sys.argv) != 2:
        sys.exit("Usage: python3 fix_last_4.py <path/to/StarkClassNumberLowerBound.lean>")

    path = pathlib.Path(sys.argv[1])
    src = path.read_text(encoding="utf-8")
    eol = "\r\n" if "\r\n" in src else "\n"
    norm = src.replace("\r\n", "\n")

    norm = replace_exact(
        norm,
        "    dsimp only [c4] at hgen\n    rw [if_pos hgen, hneg_branch]\n    split <;> rfl",
        "    dsimp only [c4] at hgen\n    rw [if_pos hgen, hneg_branch]\n    simp only [ite_self]",
        "ite_self at end of hasBoundedGeneratorTight_imp_kernel",
    )
    norm = replace_exact(
        norm,
        "    · rw [hr1, mul_one] at hr; subst hr; exact absurd hq_prime hnp",
        "    · rw [hr1, mul_one] at hr; rw [← hr] at hq_prime; exact absurd hq_prime hnp",
        "subst hr in prime_of_no_dvd_45",
    )
    norm = replace_exact(
        norm,
        "  have hnd := hspec d hlt64 (by omega)\n  rw [if_pos hd2] at hnd",
        "  have hnd := hspec d hlt64 (by omega)\n  dsimp only at hnd\n  rw [if_pos hd2] at hnd",
        "dsimp in primes45_all_prime",
    )
    norm = replace_exact(
        norm,
        """  have hda := hdivs a ha_mem
  have hcond_a : (decide (1 ≤ a) && decide (a ≤ 2046) &&
      decide (2046 - b < 2 * a) && decide (2 * a < 2046 + b)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨ha1, ha2046⟩, hlo⟩, hhi⟩
  rw [if_pos hcond_a] at hda""",
        """  have hda := hdivs a ha_mem
  have hlo' : 2046 - (2 * bi + 1) < 2 * a := hlo
  have hhi' : 2 * a < 2046 + (2 * bi + 1) := hhi
  rw [if_pos ⟨⟨⟨ha1, ha2046⟩, hlo'⟩, hhi'⟩] at hda""",
        "if_pos in mem_reducedFormsLit_of_mem_reducedForms",
    )

    path.write_text(norm.replace("\n", eol), encoding="utf-8")
    print(f"Applied 4 fixes to {path}.")


if __name__ == "__main__":
    main()