/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:26:31 +08:00
-/
import CatLib.TensorCategory.Module.SerreSubcategory

/-! EGNO 7.6.7. The module and the acting category need not share a universe. -/

open CategoryTheory MonoidalCategory Limits CatLib
open scoped CatLib.SerreSubcategory

universe u v w u' v'
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {M : Type u'} [Category.{v'} M] [Abelian M] [MonoidalLeftAction C M]
    (S : ObjectProperty M) [S.IsSerreClass]

example : Abelian S.FullSubcategory := inferInstance
example : PreservesFiniteLimits S.ι := inferInstance
example : PreservesFiniteColimits S.ι := inferInstance

example (closed : IsModuleSubcategory C S) (h : IsExactModuleAction C M) :
    letI := fullSubcategoryAction S closed
    IsExactModuleAction C S.FullSubcategory :=
  closed.isExactModuleAction h

example (k : Type w) [Field k] [Abelian C] [Linear k C] [Linear k M]
    [LinearModuleCategory C M k] (closed : IsModuleSubcategory C S) :
    letI := fullSubcategoryAction S closed
    LinearModuleCategory C S.FullSubcategory k :=
  closed.linearModuleCategory k

#print axioms CatLib.SerreSubcategory.finiteProducts
#print axioms CatLib.SerreSubcategory.preservesFiniteLimits
#print axioms CatLib.SerreSubcategory.preservesFiniteColimits
#print axioms CatLib.SerreSubcategory.locallyFinite
#print axioms CatLib.SerreSubcategory.projective
#print axioms CatLib.IsModuleSubcategory.linearModuleCategory
#print axioms CatLib.IsModuleSubcategory.isExactModuleAction
