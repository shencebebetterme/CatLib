/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:30:04 +08:00
-/
import CatLib.TensorCategory.Module.OrbitSupport

/-! EGNO 7.6.7. The supported category works for an arbitrary union of orbits. -/

open CategoryTheory MonoidalCategory CatLib
open scoped CatLib.SerreSubcategory

universe u v w u' v'
variable {M : Type u'} [Category.{v'} M] [Abelian M] (S : Set (SimpleClass M))

example : (simpleSupportIn S).IsSerreClass := inferInstance
example : Abelian (simpleSupportIn S).FullSubcategory := inferInstance

example (i : SimpleClass M) : simpleSupportIn S i.rep ↔ i ∈ S := by simp

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [MonoidalLeftAction C M]
    [RigidCategory C] (k : Type w) [Field k] [Linear k M]

example [LocallyFinite k M] (hs : IsActionStableSet C S) :
    IsModuleSubcategory C (simpleSupportIn S) :=
  hs.isModuleSubcategory k

example [Abelian C] [Linear k C] [LinearModuleCategory C M k] (hs : IsActionStableSet C S) :
    letI := fullSubcategoryAction (simpleSupportIn S) (hs.isModuleSubcategory k)
    LinearModuleCategory C (simpleSupportIn S).FullSubcategory k :=
  hs.linearModuleCategory k

example [LocallyFinite k M] (i : SimpleClass M) (h : IsExactModuleAction C M) :
    letI := fullSubcategoryAction (simpleSupportIn {j | ActionReachable C i j})
      ((isActionStableSet_reachable C i).isModuleSubcategory k)
    IsExactModuleAction C (simpleSupportIn {j | ActionReachable C i j}).FullSubcategory :=
  (isActionStableSet_reachable C i).isExactModuleAction k h

#print axioms CatLib.IsSubquotientOf.simple_of_shortExact
#print axioms CatLib.simpleSupportIn_isSerreClass
#print axioms CatLib.simpleSupportIn_rep_iff
#print axioms CatLib.simpleSupportIn_iff_factors
#print axioms CatLib.isActionStableSet_reachable
#print axioms CatLib.IsActionStableSet.isModuleSubcategory
#print axioms CatLib.IsActionStableSet.linearModuleCategory
#print axioms CatLib.IsActionStableSet.isExactModuleAction
