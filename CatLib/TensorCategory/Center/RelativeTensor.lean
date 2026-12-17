/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:57:43 +08:00
-/
module

public import CatLib.TensorCategory.Center.RelativePresentation

/-! # Moving a tensor factor through the relative end

On the right the adjunction shifts the test variable inside C. On the
left it moves a factor in D. This distinction is important when C is a
proper tensor subcategory.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeEnd

open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {D : Type*} [Category* D] [MonoidalCategory D] {P : ObjectProperty D} [P.IsMonoidal]

variable [RigidCategory D] {V : D} (p : Presentation P V)
local notation "C" => P.FullSubcategory


/-- The tensor shift by T on the full subcategory has the restricted
right adjoint. Use the ambient unit and counit to compute the mates. -/
def shiftAdjunction (T : P.FullSubcategory) (h : P (ᘁT.obj)) :
    tensorLeft T ⊣ tensorLeft (⟨ᘁT.obj, h⟩ : C) where
  unit := {
    app X := ObjectProperty.homMk ((tensorLeftAdjunction (ᘁT.obj) T.obj).unit.app X.obj)
    naturality _ _ f := ObjectProperty.hom_ext P
      ((tensorLeftAdjunction (ᘁT.obj) T.obj).unit.naturality f.hom) }
  counit := {
    app X := ObjectProperty.homMk ((tensorLeftAdjunction (ᘁT.obj) T.obj).counit.app X.obj)
    naturality _ _ f := ObjectProperty.hom_ext P
      ((tensorLeftAdjunction (ᘁT.obj) T.obj).counit.naturality f.hom) }
  left_triangle_components X := ObjectProperty.hom_ext P
    ((tensorLeftAdjunction (ᘁT.obj) T.obj).left_triangle_components X.obj)
  right_triangle_components X := ObjectProperty.hom_ext P
    ((tensorLeftAdjunction (ᘁT.obj) T.obj).right_triangle_components X.obj)

/-- Pull a factor on the left through the end. -/
def leftEquiv (A T : D) :
    (A ⟶ T ⊗ p.obj) ≃ (P.ι ⋙ tensorLeft A ⟶ P.ι ⋙ tensorRight V ⋙ tensorLeft T) :=
  (tensorLeftHomEquiv A T (Tᘁ) _).symm.trans <|
    (homEquiv p ((Tᘁ) ⊗ A)).trans <|
      (Iso.homCongr (Functor.isoWhiskerLeft P.ι (tensorLeftTensor (Tᘁ) A)) (Iso.refl _)).trans <|
        ((tensorLeftAdjunction T (Tᘁ)).whiskerRight C).homEquiv
          (P.ι ⋙ tensorLeft A) (P.ι ⋙ tensorRight V)

/-- Shift a factor from the right of the end into the test variable. -/
def rightEquiv (A : D) (T : P.FullSubcategory) (h : P (ᘁT.obj)) :
    (A ⟶ p.obj ⊗ T.obj) ≃ (P.ι ⋙ tensorLeft A ⟶ P.ι ⋙ tensorRight V ⋙ tensorLeft T.obj) :=
  (tensorRightHomEquiv A (ᘁT.obj) T.obj _).symm.trans <|
    (homEquiv p (A ⊗ ᘁT.obj)).trans <|
      (Iso.homCongr (Functor.isoWhiskerLeft P.ι (tensorLeftTensor A (ᘁT.obj))) (Iso.refl _)).trans <|
        (((shiftAdjunction T h).whiskerLeft D).homEquiv
          (P.ι ⋙ tensorLeft A) (P.ι ⋙ tensorRight V)).trans <|
          Iso.homCongr (Iso.refl _) (Functor.isoWhiskerLeft P.ι (FusionCenter.tensorLeftRightIso T.obj V))

end CatLib.RelativeEnd
