/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:36:15 +08:00
-/
import CatLib.TensorCategory.Module.Irreducible

open CategoryTheory MonoidalCategory CatLib
open scoped CatLib.SerreSubcategory

variable (k : Type*) [Field k] {C M : Type*} [Category* C] [Category* M]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
    [Abelian M] [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    [EnoughProjectives C] (h : IsExactModuleAction C M)

example : IsInternalModuleDirectSum C (actionComponent k h) :=
  actionComponent.directSum k h

example (o : ActionOrbit k h) :
    letI := fullSubcategoryAction (actionComponent k h o) (actionComponent.stable k h o)
    LinearModuleCategory C (actionComponent k h o).FullSubcategory k ∧
      IsExactModuleAction C (actionComponent k h o).FullSubcategory ∧
      IsIndecomposableModuleCategory k C (actionComponent k h o).FullSubcategory :=
  ⟨actionComponent.linearModuleCategory k h o, actionComponent.exact k h o,
    actionComponent.indecomposable k h o⟩

include h in
example [MonoidalPreadditive C] [IsMultitensorCategory k C]
    (hi : IsIndecomposableModuleCategory k C M) :
    letI := LinearModuleCategory.grothendieckModule k C M
    (LinearModuleCategory.positiveModuleBasis k C M).IsIrreducible :=
  hi.irreducible k h

#print axioms CatLib.HasFiniteLength.separatedPresentation
#print axioms CatLib.HasSeparatedPresentation.split
#print axioms CatLib.IsActionStableSet.split
#print axioms CatLib.actionComponent.exact
#print axioms CatLib.actionComponent.directSum
#print axioms CatLib.actionComponent.indecomposable
#print axioms CatLib.IsIndecomposableModuleCategory.reachable
#print axioms CatLib.IsIndecomposableModuleCategory.irreducible
