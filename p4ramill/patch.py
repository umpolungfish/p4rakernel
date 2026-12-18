from pathlib import Path

candidates = [
    Path("/home/mrnob0dy666/imsgct/p4rakernel/p4ramill/Imscribing/SpecZOverF1Trilattice.lean"),
    Path("Imscribing/SpecZOverF1Trilattice.lean"),
]
path = next((p for p in candidates if p.exists()), None)
if path is None:
    raise FileNotFoundError("Could not locate Imscribing/SpecZOverF1Trilattice.lean")

src = path.read_text(encoding="utf-8")

old = """private theorem mat8EqB_sound {A B : Fin 8 → Fin 8 → Int} (h : mat8EqB A B = true) :
    A = B := by
  funext x y
  rcases x with ⟨i, hi⟩
  rcases y with ⟨j, hj⟩
  have hrow := allLt_true h i hi
  have hcell := allLt_true hrow j hj
  dsimp only at hcell
  rw [dif_pos hi, dif_pos hj] at hcell
  exact beq_iff_eq.mp hcell"""

new = """private theorem mat8EqB_sound {A B : Fin 8 → Fin 8 → Int} (h : mat8EqB A B = true) :
    A = B := by
  funext x y
  rcases x with ⟨i, hi⟩
  rcases y with ⟨j, hj⟩
  have hrow := allLt_true h i hi
  have hcell := allLt_true hrow j hj
  change (if hi' : i < 8 then if hj' : j < 8 then
      A ⟨i, hi'⟩ ⟨j, hj'⟩ == B ⟨i, hi'⟩ ⟨j, hj'⟩ else true else true) = true at hcell
  rw [dif_pos hi, dif_pos hj] at hcell
  exact beq_iff_eq.mp hcell"""

count = src.count(old)
if count != 1:
    raise ValueError(f"Expected 1 match, found {count}")

path.write_text(src.replace(old, new, 1), encoding="utf-8")
print(f"Patched mat8EqB_sound in {path}")