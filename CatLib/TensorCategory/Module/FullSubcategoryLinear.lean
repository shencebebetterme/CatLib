/-
Copyright (c) 2026 shence.
Authors: shence
Generalized from CatLib.TensorCategory.Module.SerreSubcategory, copyright (c) 2026 Ce Shen.
Created: 2026-12-30 10:18:04 +08:00
-/
module

public import CatLib.TensorCategory.Module.FullSubcategoryAction
public import CatLib.CategoryTheory.Abelian.Compatible

/-! # Restricting a linear module category to a locally finite full subcategory

Full faithfulness is enough to reflect the limits and colimits used in
the exactness axiom. This also applies to a choice of preferred
representatives in every isomorphism class.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Abelian M]
    [MonoidalLeftAction C M] (S : ObjectProperty M)

/-- The action restricts to a full abelian subcategory with a compatible
linear inclusion. Closure under extensions is not needed. -/
theorem fullSubcategoryLinearModule (k : Type*) [Field k] [Abelian C] [Linear k C] [Linear k M]
    [LinearModuleCategory C M k] [AdmitsLocallyFinite k S.FullSubcategory]
    (closed : ∀ (X : C) (m : M), S m → S (X ⊙ₗ m)) :
    letI := fullSubcategoryAction S closed
    letI := AdmitsLocallyFinite.toAbelian k S.FullSubcategory
    LinearModuleCategory C S.FullSubcategory k := by
  let := fullSubcategoryAction S closed
  let := AdmitsLocallyFinite.toAbelian k S.FullSubcategory
  exact {
    toLocallyFinite := AdmitsLocallyFinite.laws
    additive_left := fun X => {
      map_add := fun {_ _ _ _} => S.hom_ext (actionLeft M X).map_add }
    linear_left := fun X => {
      map_smul := fun f r => S.hom_ext ((actionLeft M X).map_smul r f.hom) }
    linear_right := fun m => {
      map_smul := fun f r => S.hom_ext ((actionRight C m.obj).map_smul r f) }
    leftExact_right := fun m => by
      have : PreservesFiniteLimits (actionRight C m ⋙ S.ι) :=
        LinearModuleCategory.leftExact_right (k := k) m.obj
      exact preservesFiniteLimits_of_reflects_of_preserves _ S.ι
    rightExact_right := fun m => by
      have : PreservesFiniteColimits (actionRight C m ⋙ S.ι) :=
        LinearModuleCategory.rightExact_right (k := k) m.obj
      exact preservesFiniteColimits_of_reflects_of_preserves _ S.ι }

end CatLib
