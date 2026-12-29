/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:09:23 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.PairRestrictions
public import CatLib.TensorCategory.Module.BimoduleCrossing

/-! # Bimodule actions from an action of a product

The two translations are the restrictions to the unit sections.
Moving the two sections past each other supplies their interchange.
Both hexagons follow from the relative half-braidings of the sections.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCategory.Sections
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open Functor.LaxLeftLinear Functor.LeftLinear PairInterchange
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] endofunctorMonoidalCategory monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option maxRecDepth 4200
variable {C D M : Type*} [Category* C] [Category* D] [Category* M]
    [MonoidalCategory C] [MonoidalCategory D]
    (F : C × Dᴹᵒᵖ ⥤ (M ⥤ M)ᴹᵒᵖ) [F.Monoidal]

local notation "L" => Prod.sectL C (𝟙_ Dᴹᵒᵖ) ⋙ F
local notation "R" => Prod.sectR (𝟙_ C) Dᴹᵒᵖ ⋙ F

@[instance_reducible] def left : MonoidalLeftAction C M :=
  actionOfMonoidalFunctorToEndofunctorMop (L)

@[instance_reducible] def right : MonoidalRightAction D M :=
  MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor (unreversedFunctor (R))

def leftCross (X : C) :
    letI := left F
    letI := right F
    RelativeHalfBraiding (curriedActionMop Dᴹᵒᵖ M) (mop (actionLeft M X)) :=
  (sectionLeft X).postcompose F

def rightCross (Y : D) :
    letI := left F
    letI := right F
    RelativeHalfBraiding (curriedActionMop C M) (mop (MonoidalRightAction.actionRight M Y)) :=
  (sectionRight (mop Y)).postcompose F

theorem interchange (X : C) (m : M) (Y : D) :
    letI := left F
    letI := right F
    ((rightCross F Y).actionIso X m).inv = ((leftCross F X).actionIso (mop Y) m).hom := by
  let := left F
  let := right F
  have h : (rightCross F Y).β X = ((leftCross F X).β (mop Y)).symm := by
    apply Iso.ext
    change (RelativeHalfBraiding.mapCrossing F (sectionSwap X (mop Y)).symm).hom =
      (RelativeHalfBraiding.mapCrossing F (sectionSwap X (mop Y))).inv
    simp [RelativeHalfBraiding.mapCrossing]
  exact congrArg (fun z => z.unmop.app m) (congrArg Iso.inv h)

@[instance_reducible] def bimodule :
    letI := left F
    letI := right F
    BimoduleCategory C D M := by
  letI := left F
  letI := right F
  exact {
    translation Y := (rightCross F Y).moduleFunctor.linear
    naturality {Y Z} f := by
      intro X m
      change ((rightCross F Y).actionIso X m).inv ≫ _ =
        _ ≫ ((rightCross F Z).actionIso X m).inv
      rw [interchange,interchange]
      exact ((leftCross F X).actionIso_naturality_left f.mop m).symm
    tensor X m Y Z := by
      have h := (leftCross F X).actionIso_assoc (mop Z) (mop Y) m
      change ((rightCross F Z).actionIso X (m ⊙ᵣ Y)).inv ≫
        ((rightCross F Y).actionIso X m).inv ⊵ᵣ Z ≫ _ =
          _ ≫ ((rightCross F (Y ⊗ Z)).actionIso X m).inv
      rw [interchange,interchange,interchange]
      apply (cancel_mono (αᵣ (X ⊙ₗ m) Y Z).hom).mp
      simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
      change _ = X ⊴ₗ (αᵣ m Y Z).inv ≫
        ((leftCross F X).actionIso (mop Z ⊗ mop Y) m).hom ≫
          (αₗ (mop Z) (mop Y) ((actionLeft M X).obj m)).hom
      rw [h]
      change _ = X ⊴ₗ (αᵣ m Y Z).inv ≫ X ⊴ₗ (αᵣ m Y Z).hom ≫ _
      rw [← actionHomRight_comp_assoc,Iso.inv_hom_id,actionHomRight_id,Category.id_comp]
      rfl
    unit X m := by
      change ((rightCross F (𝟙_ D)).actionIso X m).inv ≫ _ = _
      rw [interchange]
      exact (leftCross F X).actionIso_unit m }

def presentation :
    letI := left F
    letI := right F
    letI := bimodule F
    PairInterchange.Presentation (BimoduleCategory.pairInterchange C D M) F := by
  letI := left F
  letI := right F
  letI := bimodule F
  exact Presentation.ofRestrictions F (BimoduleCategory.pairInterchange C D M) (fun X Y => by
    apply Iso.ext
    apply Quiver.Hom.unmop_inj
    ext m
    exact interchange F X m Y.unmop)

end CatLib.BimoduleCategory.Sections
