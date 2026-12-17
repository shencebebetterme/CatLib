/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:55:31 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleRelativeTensor
public import CatLib.CategoryTheory.Monoidal.CenterOpposite

/-! # The center as endofunctors of the regular bimodule (EGNO 7.13.8–9)

The module equivalence given by evaluation at the unit identifies all left
module endofunctors with right translations. The additional right lineator
is a relative half-braiding with these translations. Since they exhaust
the module endofunctors, the relative half-braiding is an ordinary one.

EGNO uses the crossing `X ⊗ Z ≅ Z ⊗ X`, inverse to the one in Mathlib.
Functional composition and this choice of crossing are accounted for by
the tensor equivalence with the center of the reversed category.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleFunctor

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false

variable (C : Type*) [Category* C] [MonoidalCategory C]
local notation "B" => BimoduleFunctor C C C C
local notation "R" => reversedTranslations C C C

/-- Every left module endofunctor of the regular category is right
translation by its value at the unit. -/
instance regularTranslations_equivalence : (reversedTranslations C C C).IsEquivalence :=
  inferInstanceAs
    (reversedEquivalence (ModuleFunctor.regularEquivalence C C).symm).functor.IsEquivalence

/-- The central object `Z` acts by `X ↦ X ⊗ Z`, in functional composition order. -/
def regularCenter : Center C ⥤ Bᴹᵒᵖ :=
  CenterOpposite.functor C ⋙ RelativeCenter.push R ⋙ fromRelativeCenter C C C

instance regularCenter_monoidal : (regularCenter C).Monoidal := by
  unfold regularCenter
  infer_instance

instance regularCenter_isEquivalence : (regularCenter C).IsEquivalence := by
  unfold regularCenter
  infer_instance

/-- The canonical tensor equivalence of EGNO 7.13.8. -/
abbrev regularCenterEquivalence : Center C ≌ Bᴹᵒᵖ := (regularCenter C).asEquivalence

instance regularCenterEquivalence_monoidal : (regularCenterEquivalence C).functor.Monoidal :=
  regularCenter_monoidal C

instance regularCenterEquivalence_inverseMonoidal :
    (regularCenterEquivalence C).inverse.Monoidal :=
  (regularCenterEquivalence C).inverseMonoidal

@[simp] theorem regularCenter_obj (Z : Center C) :
    ((regularCenter C).obj Z).unmop.toFunctor = tensorRight Z.1 := rfl

@[simp] theorem regularCenter_map {Z W : Center C} (f : Z ⟶ W) (X : C) :
    ((regularCenter C).map f).unmop.hom.app X = X ◁ f.f := rfl

/-- The right colineator acts by the book's crossing, with the two reassociations. -/
theorem regularCenter_rightLineator (Z : Center C) (Y X : C) :
    δₗ ((regularCenter C).obj Z).unmop.toFunctor (mop Y) X =
      (α_ X Y Z.1).hom ≫ X ◁ (Z.2.β Y).inv ≫ (α_ X Z.1 Y).inv := rfl

/-- Formula (7.44). Restrict the right lineator to the tensor unit
and remove the unitors to recover the half-braiding. -/
theorem regularCenter_crossing (Z : Center C) (Y : C) :
    (λ_ (Y ⊗ Z.1)).inv ≫ (α_ (𝟙_ C) Y Z.1).inv ≫
      δₗ ((regularCenter C).obj Z).unmop.toFunctor (mop Y) (𝟙_ C) ≫
      (α_ (𝟙_ C) Z.1 Y).hom ≫ (λ_ (Z.1 ⊗ Y)).hom = (Z.2.β Y).inv := by
  rw [regularCenter_rightLineator]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, leftUnitor_naturality]

/-- The tensorator identifies `(X ⊗ W) ⊗ Z` with `X ⊗ (Z ⊗ W)` by
reassociating and applying the crossing of `Z` with `W`. -/
theorem regularCenter_tensorator (Z W : Center C) (X : C) :
    (μ (regularCenter C) Z W).unmop.hom.app X =
      (α_ X W.1 Z.1).hom ≫ X ◁ (Z.2.β W.1).inv := by
  change (𝟙 _ ≫ (α_ X W.1 Z.1).hom) ≫ X ◁ (β_ Z W).inv.f = _
  rw [Category.id_comp, show (β_ Z W).inv.f = (Z.2.β W.1).inv from IsIso.Iso.inv_hom _]

/-- Evaluation of a bimodule endofunctor at the tensor unit of the regular bimodule. -/
def evaluateUnit : Bᴹᵒᵖ ⥤ C :=
  (unmopEquiv B).functor ⋙ forget ⋙ (evaluation C C).obj (𝟙_ C)

/-- Evaluation at the unit recovers the forgetful functor, as used in EGNO 7.13.11. -/
def regularCenterForgetIso : regularCenter C ⋙ evaluateUnit C ≅ Center.forget C :=
  NatIso.ofComponents (fun Z => λ_ Z.1) fun f => leftUnitor_naturality f.f

end CatLib.BimoduleFunctor
