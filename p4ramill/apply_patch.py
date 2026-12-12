#!/usr/bin/env python3
from pathlib import Path

p = Path("Imscribing/AbsoluteShtukaSpecZ.lean")
src = p.read_text()

# --- Fix 1: replace twistedRankSheaf with a Pi of the AddCommGrp structure sheaf ---
old_sheaf = '''/-- Sheaf of sections for the rank-(n+2) twisted arithmetic bundle E^{(n+2)}_{tw} -/
noncomputable def twistedRankSheaf (cov : CoprimeOpenCover) (n : ℕ) :
    TopCat.Sheaf AddCommGrpCat (TopCat.of SpecZPoints) where
  val :=
    { obj := fun U => AddCommGrpCat.of (Fin (n + 2) → SpecZScheme.presheaf.obj U)
      map := fun {U V} i => AddCommGrpCat.ofHom
        { toFun := fun s k => SpecZScheme.presheaf.map i (s k)
          map_zero' := by ext k; exact map_zero _
          map_add' := fun s t => by ext k; exact map_add _ _ _ }
      map_id := fun U => by
        ext1
        apply AddMonoidHom.ext
        intro s
        funext k
        have h := congrArg
          (fun (g : SpecZScheme.presheaf.obj U ⟶ SpecZScheme.presheaf.obj U) =>
            g (s k))
          (SpecZScheme.presheaf.map_id U)
        simpa using h
      map_comp := fun {U V W} f g => by
        ext1
        apply AddMonoidHom.ext
        intro s
        funext k
        have h := congrArg
          (fun (g' : SpecZScheme.presheaf.obj U ⟶ SpecZScheme.presheaf.obj W) =>
            g' (s k))
          (SpecZScheme.presheaf.map_comp f g)
        simpa using h }
  cond := by
    change TopCat.Presheaf.IsSheaf (C := AddCommGrpCat)
      (X := TopCat.of SpecZPoints) _
    rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (X := TopCat.of SpecZPoints)
      (forget AddCommGrpCat)]
    exact TopCat.Presheaf.isSheaf_pi _ (fun _ =>
      (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (X := TopCat.of SpecZPoints)
        (forget CommRingCat)).mpr SpecZScheme.sheaf.cond)'''

new_sheaf = '''/-- The underlying AddCommGrpCat-valued structure sheaf of Spec(ℤ) -/
noncomputable def structureSheafAddGrp :
    TopCat.Sheaf AddCommGrpCat (TopCat.of SpecZPoints) where
  val :=
    { obj := fun U => AddCommGrpCat.of (SpecZScheme.presheaf.obj U)
      map := fun {U V} i => AddCommGrpCat.ofHom
        { toFun := fun s => SpecZScheme.presheaf.map i s
          map_zero' := map_zero _
          map_add' := fun s t => map_add _ _ _ }
      map_id := fun U => by
        ext1
        apply AddMonoidHom.ext
        intro s
        exact congrArg (fun g => g s) (SpecZScheme.presheaf.map_id U)
      map_comp := fun {U V W} f g => by
        ext1
        apply AddMonoidHom.ext
        intro s
        exact congrArg (fun g' => g' s) (SpecZScheme.presheaf.map_comp f g) }
  cond := by
    change TopCat.Presheaf.IsSheaf (C := AddCommGrpCat)
      (X := TopCat.of SpecZPoints) _
    rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (X := TopCat.of SpecZPoints)
      (forget AddCommGrpCat)]
    change TopCat.Presheaf.IsSheaf (X := TopCat.of SpecZPoints)
      (SpecZScheme.sheaf.val ⋙ forget CommRingCat)
    exact (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (X := TopCat.of SpecZPoints)
      (forget CommRingCat)).mp SpecZScheme.sheaf.cond

/-- Sheaf of sections for the rank-(n+2) twisted arithmetic bundle E^{(n+2)}_{tw} -/
noncomputable def twistedRankSheaf (cov : CoprimeOpenCover) (n : ℕ) :
    TopCat.Sheaf AddCommGrpCat (TopCat.of SpecZPoints) :=
  TopCat.Sheaf.pi (fun _ : Fin (n + 2) => structureSheafAddGrp)'''

assert src.count(old_sheaf) == 1, f"sheaf block: {src.count(old_sheaf)} matches"
src = src.replace(old_sheaf, new_sheaf)

# --- Fix 2: naturality — unfold the AddMonoidHom coercions via rfl equations ---
old_nat = '''    naturality := fun {U V} f => by
      ext1
      apply AddMonoidHom.ext
      intro s
      funext i
      let s' : Fin (n + 2) → SpecZScheme.presheaf.obj U := s
      change (Fin.snoc (fun k => SpecZScheme.presheaf.map f (s' k))
          (0 : SpecZScheme.presheaf.obj V) :
          Fin (n + 3) → SpecZScheme.presheaf.obj V) i =
        SpecZScheme.presheaf.map f (Fin.snoc s' (0 : SpecZScheme.presheaf.obj U) i)
      refine Fin.lastCases ?_ ?_ i
      · rw [Fin.snoc_last, Fin.snoc_last, map_zero]
      · intro j
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] }⟩'''

new_nat = '''    naturality := fun {U V} f => by
      ext1
      apply AddMonoidHom.ext
      intro s
      have unfold_n :
          (AddCommGrpCat.Hom.hom ((twistedSpecZBundle cov n).sheaf.val.map f)) =
          (fun s' : Fin (n + 2) → SpecZScheme.presheaf.obj U =>
            fun k => SpecZScheme.presheaf.map f (s' k)) := rfl
      have unfold_n1 :
          (AddCommGrpCat.Hom.hom ((twistedSpecZBundle cov (n + 1)).sheaf.val.map f)) =
          (fun s' : Fin (n + 3) → SpecZScheme.presheaf.obj U =>
            fun k => SpecZScheme.presheaf.map f (s' k)) := rfl
      rw [unfold_n, unfold_n1]
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [Fin.snoc_last, map_zero]
      · intro j
        simp [Fin.snoc_castSucc] }⟩'''

assert src.count(old_nat) == 1, f"naturality block: {src.count(old_nat)} matches"
src = src.replace(old_nat, new_nat)

p.write_text(src)
print("✓ Patch applied")