/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:25:43 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.SerreSubcategory
public import CatLib.TensorCategory.Module.FullSubcategoryLinear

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
  let := SerreSubcategory.locallyFinite S k
  let := AdmitsLocallyFinite.ofExisting (C := S.FullSubcategory) k
  exact fullSubcategoryLinearModule S k closed

end CatLib.IsModuleSubcategory
