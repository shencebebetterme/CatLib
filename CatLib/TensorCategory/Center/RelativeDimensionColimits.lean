/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:54:20 +08:00
-/
module

public import CatLib.TensorCategory.Center.RelativeDimensionLimits
public import CatLib.FusionCategory.Center.Colimits

/-!
# Colimits in the relative Drinfeld center

The same diagram crossings as for limits now induce a relative half-braiding
on each underlying colimit. The injections determine its hexagon.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeCenter

open CategoryTheory MonoidalCategory Limits RelativeHalfBraiding
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
    [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal]
    {J : Type*} [Category* J] (A : J ⥤ RelativeCenter F)
    (c : Cocone (A ⋙ forget F)) (h : IsColimit c)

/-- Left multiplication carries the underlying colimit to a colimit. -/
def leftColimit (U : D) [HasLeftDual U] : IsColimit ((tensorLeft U).mapCocone c) := by
  let := (tensorLeftAdjunction (ᘁU) U).isLeftAdjoint
  exact isColimitOfPreserves (tensorLeft U) h

/-- Right multiplication carries the underlying colimit to a colimit. -/
def rightColimit (U : D) [HasRightDual U] : IsColimit ((tensorRight U).mapCocone c) := by
  let := (tensorRightAdjunction U (Uᘁ)).isLeftAdjoint
  exact isColimitOfPreserves (tensorRight U) h

variable [∀ X : C, HasLeftDual (F.obj X)] [∀ X : C, HasRightDual (F.obj X)]

/-- The crossing on the colimit of the underlying diagram. -/
def colimitCrossing (U : C) : c.pt ⊗ F.obj U ≅ F.obj U ⊗ c.pt :=
  (rightColimit A c h (F.obj U)).coconePointsIsoOfNatIso
    (leftColimit A c h (F.obj U)) (diagramCrossing A U)

@[reassoc] theorem ι_colimitCrossing (U : C) (j : J) :
    c.ι.app j ▷ F.obj U ≫ (colimitCrossing A c h U).hom =
      ((A.obj j).2.β U).hom ≫ F.obj U ◁ c.ι.app j :=
  IsColimit.comp_coconePointsIsoOfNatIso_hom (rightColimit A c h (F.obj U))
    (leftColimit A c h (F.obj U)) (diagramCrossing A U) j

/-- Naturality and the relative hexagon follow after precomposing with every injection. -/
def colimitHalfBraiding : RelativeHalfBraiding F c.pt where
  β := colimitCrossing A c h
  naturality {U V} f := by
    apply (rightColimit A c h (F.obj U)).hom_ext
    intro j
    change c.ι.app j ▷ F.obj U ≫ _ = c.ι.app j ▷ F.obj U ≫ _
    erw [← whisker_exchange_assoc (c.ι.app j) (F.map f), ι_colimitCrossing, ι_colimitCrossing_assoc]
    erw [← Category.assoc, RelativeHalfBraiding.naturality, Category.assoc, whisker_exchange]
    rfl
  monoidal U V := by
    suffices eq : c.pt ◁ (Functor.Monoidal.μIso F U V).hom ≫ (colimitCrossing A c h (U ⊗ V)).hom =
        (crossTests (colimitCrossing A c h U) (colimitCrossing A c h V)).hom ≫
          (Functor.Monoidal.μIso F U V).hom ▷ c.pt by simpa [crossTests] using eq
    let := hasRightDualTensor (X := F.obj U) (Y := F.obj V)
    apply (rightColimit A c h (F.obj U ⊗ F.obj V)).hom_ext
    intro j
    change c.ι.app j ▷ (F.obj U ⊗ F.obj V) ≫ _ = c.ι.app j ▷ (F.obj U ⊗ F.obj V) ≫ _
    erw [← whisker_exchange_assoc (c.ι.app j) (Functor.Monoidal.μIso F U V).hom,
      ι_colimitCrossing, crossTests_tensorator_assoc,
      crossTests_comm_assoc (c.ι.app j) (ι_colimitCrossing A c h U j) (ι_colimitCrossing A c h V j),
      whisker_exchange]
    rfl

/-- The colimit injections are morphisms in the relative center. -/
def relativeColimitCocone : Cocone A where
  pt := ⟨c.pt, colimitHalfBraiding A c h⟩
  ι := {
    app := fun j => ⟨c.ι.app j, fun U => ι_colimitCrossing A c h U j⟩
    naturality := fun j _ i => Hom.ext ((c.w i).trans (Category.comp_id (c.ι.app j)).symm) }

/-- Descent along the underlying colimit already respects the crossings. -/
def relativeColimitCoconeIsColimit : IsColimit (relativeColimitCocone A c h) where
  desc s := ⟨h.desc ((forget F).mapCocone s), fun U => by
    apply (rightColimit A c h (F.obj U)).hom_ext
    intro j
    change c.ι.app j ▷ F.obj U ≫ _ = c.ι.app j ▷ F.obj U ≫ (colimitCrossing A c h U).hom ≫ _
    erw [← comp_whiskerRight_assoc, h.fac, ι_colimitCrossing_assoc, ← whiskerLeft_comp, h.fac]
    exact (s.ι.app j).comm U⟩
  fac s j := Hom.ext (h.fac ((forget F).mapCocone s) j)
  uniq s m hm := Hom.ext (h.uniq ((forget F).mapCocone s) m.f fun j => congrArg Hom.f (hm j))

instance : CreatesColimit A (forget F) :=
  createsColimitOfReflectsIso fun c h => {
    liftedCocone := relativeColimitCocone A c h
    validLift := Cocone.ext (Iso.refl _) (by intros; simp [relativeColimitCocone, forget])
    makesColimit := relativeColimitCoconeIsColimit A c h }

instance [HasColimitsOfShape J D] : HasColimitsOfShape J (RelativeCenter F) where
  has_colimit A := hasColimit_of_created A (forget F)

instance : CreatesColimitsOfShape J (forget F) where

instance [HasFiniteColimits D] : HasFiniteColimits (RelativeCenter F) where
  out _ _ _ := inferInstance

instance [HasFiniteColimits D] : PreservesFiniteColimits (forget F) where
  preservesFiniteColimits _ _ _ := inferInstance

end CatLib.RelativeCenter
