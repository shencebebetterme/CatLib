/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.Limits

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

/-- Left tensoring preserves the underlying colimit by its adjunction. -/
def leftColimit (U : C) : IsColimit ((tensorLeft U).mapCocone c) := by
  let := (tensorLeftAdjunction (ᘁU) U).isLeftAdjoint
  exact isColimitOfPreserves (tensorLeft U) h

/-- Right tensoring preserves the underlying colimit by its adjunction. -/
def rightColimit (U : C) : IsColimit ((tensorRight U).mapCocone c) := by
  let := (tensorRightAdjunction U (Uᘁ)).isLeftAdjoint
  exact isColimitOfPreserves (tensorRight U) h

/-- The half-braiding isomorphism on the point of the colimiting cocone. -/
def colimitBraidingIso (U : C) : c.pt ⊗ U ≅ U ⊗ c.pt :=
  (rightColimit D c h U).coconePointsIsoOfNatIso (leftColimit D c h U) (diagramHalfBraiding D U)

@[reassoc] theorem ι_colimitBraidingIso (U : C) (j : J) :
    (c.ι.app j) ▷ U ≫ (colimitBraidingIso D c h U).hom =
        ((D.obj j).2.β U).hom ≫ U ◁ (c.ι.app j) :=
  IsColimit.comp_coconePointsIsoOfNatIso_hom (rightColimit D c h U) (leftColimit D c h U) (diagramHalfBraiding D U) j

/-- The underlying colimit carries the half-braiding induced by its injections. -/
def colimitHalfBraiding : HalfBraiding c.pt where
  β := colimitBraidingIso D c h
  naturality {U V} f := by
    apply (rightColimit D c h U).hom_ext
    intro j
    change (c.ι.app j) ▷ U ≫ _ = (c.ι.app j) ▷ U ≫ _
    erw [← whisker_exchange_assoc (c.ι.app j) f, ι_colimitBraidingIso, ι_colimitBraidingIso_assoc]
    erw [HalfBraiding.naturality_assoc, whisker_exchange]
    rfl
  monoidal U V := by
    apply (rightColimit D c h (U ⊗ V)).hom_ext
    intro j
    change (c.ι.app j) ▷ (U ⊗ V) ≫ _ = (c.ι.app j) ▷ (U ⊗ V) ≫ _
    erw [ι_colimitBraidingIso, HalfBraiding.monoidal, associator_inv_naturality_left_assoc]
    erw [← comp_whiskerRight_assoc, ι_colimitBraidingIso, comp_whiskerRight]
    simp only [Category.assoc]
    erw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, ι_colimitBraidingIso, whiskerLeft_comp]
    simp only [Category.assoc]
    erw [associator_inv_naturality_right]
    rfl

/-- Each injection lifts to a morphism in the center. -/
def centralColimitCocone : Cocone D where
  pt := ⟨c.pt, colimitHalfBraiding D c h⟩
  ι := {
    app := fun j => ⟨c.ι.app j, fun U => ι_colimitBraidingIso D c h U j⟩
    naturality := fun _ _ i => Center.ext _ _ (by simpa [Functor.const] using c.w i) }

/-- The colimit of underlying objects has the universal property in the center. -/
def centralColimitCoconeIsColimit : IsColimit (centralColimitCocone D c h) where
  desc s := ⟨h.desc ((forget C).mapCocone s), fun U => by
    apply (rightColimit D c h U).hom_ext
    intro j
    change (c.ι.app j) ▷ U ≫ _ = (c.ι.app j) ▷ U ≫ (colimitBraidingIso D c h U).hom ≫ _
    erw [← comp_whiskerRight_assoc, h.fac, ι_colimitBraidingIso_assoc, ← whiskerLeft_comp, h.fac]
    exact (s.ι.app j).comm U⟩
  fac s j := Center.ext _ _ (h.fac ((forget C).mapCocone s) j)
  uniq s m hm := Center.ext _ _ (h.uniq ((forget C).mapCocone s) m.f fun j =>
    congrArg Hom.f (hm j))

/-- The forgetful functor from the Drinfeld center creates colimits over a rigid base. -/
instance : CreatesColimit D (forget C) :=
  createsColimitOfReflectsIso fun c h => {
    liftedCocone := centralColimitCocone D c h
    validLift := Cocone.ext (Iso.refl _) (by intros; simp [centralColimitCocone])
    makesColimit := centralColimitCoconeIsColimit D c h }

instance [HasColimitsOfShape J C] : HasColimitsOfShape J (Center C) where
  has_colimit D := hasColimit_of_created D (forget C)

instance : CreatesColimitsOfShape J (forget C) where

instance [HasFiniteColimits C] : HasFiniteColimits (Center C) where
  out _ _ _ := inferInstance

instance [HasFiniteColimits C] : PreservesFiniteColimits (forget C) where
  preservesFiniteColimits _ _ _ := inferInstance

end CategoryTheory.Center
