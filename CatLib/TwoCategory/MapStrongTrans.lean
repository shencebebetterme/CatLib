/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 13:05:24 +08:00
-/
module

public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-! # Postcomposition of strong transformations

The two compositors convert the source and target of the mapped naturality
square to the composites of the mapped 1-cells.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {B C D : Type*} [Bicategory B] [Bicategory C] [Bicategory D]
    {F H : B ⥤ᵖ C}

/-- Postcompose a strong transformation by a pseudofunctor. -/
def mapStrongTrans (T : C ⥤ᵖ D) (η : Pseudofunctor.StrongTrans F H) :
    Pseudofunctor.StrongTrans (F.comp T) (H.comp T) where
  app X := T.map (η.app X)
  naturality f :=
    (T.mapComp _ _).symm ≪≫ T.map₂Iso (η.naturality f) ≪≫ T.mapComp _ _
  naturality_naturality {a b f g} α := by
    have h := congrArg (fun z => (T.mapComp (F.map f) (η.app b)).inv ≫ T.map₂ z ≫
      (T.mapComp (η.app a) (H.map g)).hom) (η.naturality_naturality α)
    simpa [-Pseudofunctor.StrongTrans.naturality_naturality] using! h
  naturality_id a := by
    have h := congrArg (fun z => (T.mapComp (F.map (𝟙 a)) (η.app a)).inv ≫ T.map₂ z ≫
      (T.mapComp (η.app a) (𝟙 _)).hom ≫ T.map (η.app a) ◁ (T.mapId _).hom)
      (η.naturality_id a)
    simpa [-Pseudofunctor.StrongTrans.naturality_id, T.map₂_iso_inv] using! h
  naturality_comp {a b c} f g := by
    have h := congrArg (fun z => (T.mapComp (F.map (f ≫ g)) (η.app c)).inv ≫ T.map₂ z ≫
      (T.mapComp (η.app a) (H.map f ≫ H.map g)).hom ≫
      T.map (η.app a) ◁ (T.mapComp (H.map f) (H.map g)).hom) (η.naturality_comp f g)
    simpa [-Pseudofunctor.StrongTrans.naturality_comp, T.map₂_iso_inv] using! h

end CatLib.TwoCategory
