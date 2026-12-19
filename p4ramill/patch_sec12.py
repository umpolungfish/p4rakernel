import re
from pathlib import Path

SECTION_12_CLEAN = r'''/-! ## 12. Diagonal Comparison: Factorization through `clinkToStarkMulEquiv` -/

/-- The diagonal Galois homomorphism `dualDiagonalSubgroup →* Gal(E_d/ℚ)`
    factoring through `clinkToStarkGalois S`. -/
def starkDiagonalGaloisHom {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    dualDiagonalSubgroup →* (E ≃ₐ[ℚ] E) :=
  (clinkToStarkGalois S).comp (Subgroup.subtype dualDiagonalSubgroup)

/-- **Comparison Theorem**: `starkDiagonalGaloisHom` factors definitionally through
    `clinkToStarkMulEquiv` via the canonical inclusion `dualDiagonalSubgroup ≤ WalkPolarity`. -/
theorem starkDiagonal_factors_through_clinkToStarkMulEquiv {d : ℕ} (hd : 4 ≤ d)
    {E : Type*} [Field E] [CharZero E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    starkDiagonalGaloisHom S =
      (clinkToStarkMulEquiv hd S : WalkPolarity →* (E ≃ₐ[ℚ] E)).comp
        (Subgroup.subtype dualDiagonalSubgroup) :=
  rfl

theorem starkDiagonalGaloisHom_eq_comp {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    starkDiagonalGaloisHom S =
      (clinkToStarkGalois S).comp (Subgroup.subtype dualDiagonalSubgroup) :=
  rfl

/-- Evaluation of `starkDiagonalGaloisHom` on the generator `α_d`. -/
theorem starkDiagonalGaloisHom_apply_alpha {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) (p : dualDiagonalSubgroup) :
    (starkDiagonalGaloisHom S p) S.alpha =
      if p.1.negT then -S.alpha⁻¹ else S.alpha := by
  rcases p with ⟨⟨t, f⟩, hp⟩
  change t = f at hp
  unfold starkDiagonalGaloisHom clinkToStarkGalois
  simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply]
  cases t <;> cases f <;>
  simp_all [S.sigmaT_alpha, S.sigmaF_alpha, inv_neg]

/-- Injectivity of the factored diagonal homomorphism. -/
theorem starkDiagonalGaloisHom_injective {d : ℕ} (hd : 4 ≤ d)
    {E : Type*} [Field E] [CharZero E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    Function.Injective (starkDiagonalGaloisHom S) :=
  (clinkToStarkGalois_injective hd S).comp Subtype.val_injective

/-- Image subgroup of the diagonal embedding in `Gal(E_d/ℚ)`. -/
def starkDiagonalRange {d : ℕ} {E : Type*} [Field E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) : Subgroup (E ≃ₐ[ℚ] E) :=
  (starkDiagonalGaloisHom S).range

/-- Isomorphism between `dualDiagonalSubgroup` and its image in `Gal(E_d/ℚ)`. -/
noncomputable def starkDiagonalMulEquivRange {d : ℕ} (hd : 4 ≤ d)
    {E : Type*} [Field E] [CharZero E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    dualDiagonalSubgroup ≃* starkDiagonalRange S :=
  MulEquiv.ofBijective ((starkDiagonalGaloisHom S).rangeRestrict)
    ⟨fun x y h => (starkDiagonalGaloisHom_injective hd S) (congrArg Subtype.val h),
     fun ⟨y, hy⟩ => by
       rcases hy with ⟨x, rfl⟩
       exact ⟨x, rfl⟩⟩

theorem starkDiagonalRange_card {d : ℕ} (hd : 4 ≤ d)
    {E : Type*} [Field E] [CharZero E] [Algebra ℚ E]
    (S : ConcreteStarkTowerField d E) :
    Nat.card (starkDiagonalRange S) = 2 := by
  rw [← Nat.card_congr (starkDiagonalMulEquivRange hd S).toEquiv,
      dualDiagonal_card]

/-- Concrete factorization of the diagonal action through `clinkToStark2048` at `d = 2048`. -/
theorem starkDiagonal_factors_2048 :
    starkDiagonalGaloisHom starkTower2048 =
      (clinkToStark2048 : WalkPolarity →*
        (AdjoinRoot (generalStarkPoly 2048) ≃ₐ[ℚ]
         AdjoinRoot (generalStarkPoly 2048))).comp
          (Subgroup.subtype dualDiagonalSubgroup) :=
  rfl

theorem starkDiagonal_2048_apply_alpha (p : dualDiagonalSubgroup) :
    (starkDiagonalGaloisHom starkTower2048 p) starkTower2048.alpha =
      if p.1.negT then -starkTower2048.alpha⁻¹ else starkTower2048.alpha :=
  starkDiagonalGaloisHom_apply_alpha starkTower2048 p

theorem starkDiagonalRange_card_2048 :
    Nat.card (starkDiagonalRange starkTower2048) = 2 :=
  starkDiagonalRange_card (by decide) starkTower2048

#print axioms starkDiagonalGaloisHom_eq_comp
#print axioms starkDiagonal_factors_through_clinkToStarkMulEquiv
#print axioms starkDiagonalGaloisHom_injective
#print axioms starkDiagonalRange_card
#print axioms starkDiagonal_factors_2048
#print axioms starkDiagonal_2048_apply_alpha
#print axioms starkDiagonalRange_card_2048
'''

p = Path("Imscribing/AbsoluteShtukaTower.lean")
s = p.read_text(encoding="utf-8")

if "/-! ## 12. Diagonal Comparison" in s:
    pat = re.compile(
        r"^/-! ## 12\.[^\n]*\n.*?(?=^end\s+Imscribing\.Millennium\.AbsoluteShtukaTower)",
        flags=re.MULTILINE | re.DOTALL,
    )
    s = pat.sub(SECTION_12_CLEAN + "\n\n", s, count=1)
else:
    idx = s.rfind("end Imscribing.Millennium.AbsoluteShtukaTower")
    assert idx != -1, "end namespace line not found"
    s = s[:idx].rstrip("\n") + "\n\n" + SECTION_12_CLEAN + "\n\n" + s[idx:]

p.write_text(s, encoding="utf-8")
print("Section 12 updated successfully.")
