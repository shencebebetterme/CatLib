/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:54:14 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleRelativeCenter

/-! # Composition and the tensor product of relative central objects

In functional composition order the crossing of a product moves the inner
functor past the right translation first and then the outer functor.
This gives identity comparisons on the underlying endofunctors.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleFunctor
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  endofunctorMonoidalCategory

variable (C D M : Type*) [Category* C] [Category* D] [Category* M]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalLeftAction C M]
    [MonoidalRightAction D M] [BimoduleCategory C D M]
local notation "R" => reversedTranslations C D M
local notation "B" => BimoduleFunctor C D M M
local notation "K" => fromRelativeCenter C D M

/-- The unit's two lineators agree with those on the identity bimodule functor. -/
def fromRelativeCenterUnit : 𝟙_ Bᴹᵒᵖ ≅ (K).obj (𝟙_ (RelativeCenter R)) := by
  refine (isoMk (F := 𝟙_ B) (G := ofRelativeCenter C D M (𝟙_ (RelativeCenter R)))
    (Iso.refl _) ?_ ?_).mop
  · intro X m
    change 𝟙 _ ≫ 𝟙 _ = X ⊴ₗ 𝟙 _ ≫ 𝟙 _
    simp
  · intro X m
    change 𝟙 _ ≫ 𝟙 _ = X ⊴ₗ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp

/-- The inverse crossing of the product is the composite right lineator. -/
def fromRelativeCenterTensor (X Y : RelativeCenter R) :
    (K).obj X ⊗ (K).obj Y ≅ (K).obj (X ⊗ Y) := by
  let S := ofRelativeCenter C D M X
  let T := ofRelativeCenter C D M Y
  refine (isoMk (F := T.comp S) (G := ofRelativeCenter C D M (X ⊗ Y)) (Iso.refl _) ?_ ?_).mop
  · intro Z m
    change (_ ≫ _) ≫ 𝟙 _ = Z ⊴ₗ 𝟙 _ ≫ _
    rw [Category.comp_id, actionHomRight_id, Category.id_comp]
    rfl
  · intro Z m
    change (μₗ S.toFunctor Z (T.toFunctor.obj m) ≫ S.toFunctor.map (μₗ T.toFunctor Z m)) ≫ 𝟙 _ =
      Z ⊴ₗ 𝟙 _ ≫ ((((𝟙 _ ≫ μₗ S.toFunctor Z (T.toFunctor.obj m)) ≫ 𝟙 _) ≫
        S.toFunctor.map (μₗ T.toFunctor Z m)) ≫ 𝟙 _)
    simp

instance : (fromRelativeCenter C D M).Monoidal := by
  refine Functor.CoreMonoidal.toMonoidal {
    εIso := fromRelativeCenterUnit C D M
    μIso := fromRelativeCenterTensor C D M
    μIso_hom_natural_left := ?_
    μIso_hom_natural_right := ?_
    associativity := ?_
    left_unitality := ?_
    right_unitality := ?_ }
  all_goals
    intros
    apply Quiver.Hom.unmop_inj
    apply Hom.ext
    ext m
  · change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.id_comp, Category.comp_id]
    rfl
  · change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.id_comp, Category.comp_id]
    rfl
  · rename_i X Y Z
    change 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ X.1.unmop.toFunctor.map (𝟙 _) ≫ 𝟙 _
    simp
  · change 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _
    simp
  · rename_i X
    change 𝟙 _ = X.1.unmop.toFunctor.map (𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _
    simp

end CatLib.BimoduleFunctor
