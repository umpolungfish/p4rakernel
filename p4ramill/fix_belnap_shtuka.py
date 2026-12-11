import re
from pathlib import Path

NEW_BLOCK = r'''/-- Concrete `TrilatticeShtuka Type` instantiation on `BelnapVal`
    (`BelnapVal ⊗ BelnapVal = Sixteen3`). -/
def belnapShtuka : TrilatticeShtuka Type where
  carrier := BelnapVal
  mul := ↾(fun p : BelnapVal ⊗ BelnapVal => sixteen3Mu (p.1, p.2))
  comul := ↾(fun x : BelnapVal => ((sixteen3Delta x).1, (sixteen3Delta x).2))
  lossless := by
    first
    | (ext x
       try simp only [CategoryTheory.types_comp_apply, CategoryTheory.types_id_apply]
       exact sixteen3_lossless x)
    | (apply TypeCat.Hom.ext
       apply TypeCat.Fun.ext
       funext x
       exact sixteen3_lossless x)
  leg_asymmetry := by
    intro h
    have h_val := congrArg
      (fun k : BelnapVal ⊗ BelnapVal ⟶ BelnapVal ⊗ BelnapVal =>
        (ConcreteCategory.hom k ((BelnapVal.t, BelnapVal.t) : BelnapVal ⊗ BelnapVal)).2) h
    simp only [CategoryTheory.types_comp_apply, CategoryTheory.types_id_apply] at h_val
    change BelnapVal.f = BelnapVal.t at h_val
    exact BelnapVal.noConfusion h_val'''

p = Path("Imscribing/AbsoluteShtukaTower.lean")
s = p.read_text(encoding="utf-8")
pat = re.compile(
    r"private theorem type_hom_ext.*?(?=\nnamespace BelnapVal)",
    flags=re.DOTALL,
)
assert pat.search(s), "belnapShtuka block not found"
p.write_text(pat.sub(NEW_BLOCK + "\n", s, count=1), encoding="utf-8")
print("Updated belnapShtuka cleanly.")
