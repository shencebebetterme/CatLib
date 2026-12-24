/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.ColimitCreation

/-! # Computing colimits of central objects

Tensoring on either side preserves a colimit over a rigid base. The universal
isomorphism between the resulting colimits supplies the half-braiding, and the
original colimit injections and universal maps become central morphisms.
-/

@[expose] public section
noncomputable section
namespace CategoryTheory.Center

open MonoidalCategory Limits
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {J C : Type*} [Category* J] [Category* C] [MonoidalCategory C] [RigidCategory C]
    (D : J ⥤ Center C) (c : Cocone (D ⋙ forget C)) (h : IsColimit c)

local instance rigidLeft (U : C) : PreservesColimitsOfShape J (tensorLeft U) := by
  let := (tensorLeftAdjunction (ᘁU) U).isLeftAdjoint
  infer_instance

local instance rigidRight (U : C) : PreservesColimitsOfShape J (tensorRight U) := by
  let := (tensorRightAdjunction U (Uᘁ)).isLeftAdjoint
  infer_instance

/-- Left tensoring preserves the underlying colimit by its adjunction. -/
def leftColimit (U : C) : IsColimit ((tensorLeft U).mapCocone c) :=
  TensorColimits.leftColimit D c h U

/-- Right tensoring preserves the underlying colimit by its adjunction. -/
def rightColimit (U : C) : IsColimit ((tensorRight U).mapCocone c) :=
  TensorColimits.rightColimit D c h U

/-- The half-braiding isomorphism on the point of the colimiting cocone. -/
def colimitBraidingIso (U : C) : c.pt ⊗ U ≅ U ⊗ c.pt :=
  TensorColimits.colimitBraidingIso D c h U

@[reassoc] theorem ι_colimitBraidingIso (U : C) (j : J) :
    (c.ι.app j) ▷ U ≫ (colimitBraidingIso D c h U).hom =
        ((D.obj j).2.β U).hom ≫ U ◁ (c.ι.app j) :=
  TensorColimits.ι_colimitBraidingIso D c h U j

/-- The underlying colimit carries the half-braiding induced by its injections. -/
def colimitHalfBraiding : HalfBraiding c.pt :=
  TensorColimits.colimitHalfBraiding D c h

/-- Each injection lifts to a morphism in the center. -/
def centralColimitCocone : Cocone D :=
  TensorColimits.centralColimitCocone D c h

/-- The colimit of underlying objects has the universal property in the center. -/
def centralColimitCoconeIsColimit : IsColimit (centralColimitCocone D c h) :=
  TensorColimits.centralColimitCoconeIsColimit D c h

/-- The forgetful functor from the Drinfeld center creates colimits over a rigid base. -/
instance : CreatesColimit D (forget C) :=
  TensorColimits.creates D

instance [HasColimitsOfShape J C] : HasColimitsOfShape J (Center C) where
  has_colimit D := hasColimit_of_created D (forget C)

instance : CreatesColimitsOfShape J (forget C) where

instance [HasFiniteColimits C] : HasFiniteColimits (Center C) where
  out _ _ _ := inferInstance

instance [HasFiniteColimits C] : PreservesFiniteColimits (forget C) where
  preservesFiniteColimits _ _ _ := inferInstance

end CategoryTheory.Center
