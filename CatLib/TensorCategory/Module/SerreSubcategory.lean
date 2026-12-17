/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:25:43 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SerreSubcategory
public import CatLib.TensorCategory.Module.FullSubcategoryAction

/-! # Module structures on Serre subcategories (EGNO 7.6.7)

For a Serre class stable under the action, the restricted action has the same
linearity and exactness properties as the ambient one. The inclusion reflects
limits and colimits by full faithfulness and preserves epimorphisms by exactness.
-/

@[expose] public section
namespace CatLib.IsModuleSubcategory
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false

variable {C M : Type*} [Category* C] [MonoidalCategory C] [Category* M] [Abelian M]
    [MonoidalLeftAction C M] {S : ObjectProperty M} [S.IsSerreClass]

/-- Acting by a projective stays projective upon restriction to an action-stable
Serre subcategory. Neither finiteness nor linearity is required for this step. -/
theorem isExactModuleAction (closed : IsModuleSubcategory C S) (h : IsExactModuleAction C M) :
    letI := fullSubcategoryAction S closed
    IsExactModuleAction C S.FullSubcategory := by
  let := fullSubcategoryAction S closed
  intro P hp m
  exact SerreSubcategory.projective S _ (h P hp m.obj)

/-- The restricted action is linear, locally finite and exact in the acting variable. -/
theorem linearModuleCategory (k : Type*) [Field k] [Abelian C] [Linear k C] [Linear k M]
    [LinearModuleCategory C M k] (closed : IsModuleSubcategory C S) :
    letI := fullSubcategoryAction S closed
    LinearModuleCategory C S.FullSubcategory k := by
  let := fullSubcategoryAction S closed
  exact {
    toLocallyFinite := SerreSubcategory.locallyFinite S k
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

end CatLib.IsModuleSubcategory
