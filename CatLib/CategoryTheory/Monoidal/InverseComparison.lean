/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:23:55 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Cancelling a monoidal equivalence in a comparison -/

@[expose] public section
namespace CatLib
open CategoryTheory

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  {F : C ⥤ E} {G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal]
  (H : D ≌ E) [H.functor.Monoidal] [H.inverse.Monoidal] [H.IsMonoidal]

/-- Transporting a monoidal isomorphism across the inverse of an
equivalence preserves its unit and tensor compatibility. -/
theorem compInverseIso_monoidal (i : F ≅ G ⋙ H.functor) [i.hom.IsMonoidal] :
    (Iso.compInverseIso (H := H) i).hom.IsMonoidal := by
  have : H.unitIso.hom.IsMonoidal := inferInstanceAs H.unit.IsMonoidal
  simp only [Iso.compInverseIso, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom]
  infer_instance

end CatLib
