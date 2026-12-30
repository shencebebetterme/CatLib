/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 16:57:31 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Pasting two functor triangles

The component identities need only ordinary functors. Monoidal triangles
compose using the same associator and whiskering. This combines the
constructions for algebra maps and Ce Shen's transport of half-braidings.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorFunctor
open CategoryTheory

variable {C D B P : Type*} [Category* C] [Category* D] [Category* B] [Category* P]
    {F : C ⥤ D} {T : C ⥤ B} {Q : C ⥤ P} {U : D ⥤ B} {V : B ⥤ P}
    (i : F ⋙ U ≅ T) (j : T ⋙ V ≅ Q)

/-- Pasting two triangles, with the standard associator on functors. -/
def factorComposite : F ⋙ U ⋙ V ≅ Q :=
  (Functor.associator F U V).symm ≪≫ Functor.isoWhiskerRight i V ≪≫ j

@[simp] theorem factorComposite_hom_app (X : C) :
    (factorComposite i j).hom.app X = V.map (i.hom.app X) ≫ j.hom.app X := by
  simp [factorComposite]

@[simp] theorem factorComposite_inv_app (X : C) :
    (factorComposite i j).inv.app X = j.inv.app X ≫ V.map (i.inv.app X) := by
  simp [factorComposite]

variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory B] [MonoidalCategory P]
    [F.Monoidal] [T.Monoidal] [Q.Monoidal] [U.Monoidal] [V.Monoidal]
    [i.hom.IsMonoidal] [j.hom.IsMonoidal]

instance factorComposite_monoidal : (factorComposite i j).hom.IsMonoidal := by
  simp only [factorComposite,Iso.trans_hom,Iso.symm_hom,Functor.isoWhiskerRight_hom]
  infer_instance

end CatLib.TensorFunctor
