/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:29:41 +08:00
-/
import CatLib.TensorCategory.Module.GrothendieckAction

open CatLib CategoryTheory MonoidalCategory MonoidalLeftAction

#check GrothendieckGroup.map_class
#check LinearModuleCategory.representation
#check LinearModuleCategory.representation_entry
#check LinearModuleCategory.grothendieckModule
#check LinearModuleCategory.positiveModuleBasis
#check LinearModuleCategory.positiveModuleBasis_entry_ne_zero_iff
#check LinearModuleCategory.reachable_iff_exists_simple
#check LinearModuleCategory.finite_reachable
#check LinearModuleCategory.irreducible_of_reachable
#check LinearModuleCategory.irreducible_iff_reachable

variable (k : Type*) [Field k] {C M : Type*} [Category* C] [Category* M]
    [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C]
    [IsMultitensorCategory k C] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k]

example (reach : ∀ i j : SimpleClass M, ActionReachable C i j) :
    letI := LinearModuleCategory.grothendieckModule k C M
    (LinearModuleCategory.positiveModuleBasis k C M).IsIrreducible :=
  LinearModuleCategory.irreducible_of_reachable k reach

#print axioms CatLib.GrothendieckGroup.map_class
#print axioms CatLib.LinearModuleCategory.representation
#print axioms CatLib.LinearModuleCategory.positiveModuleBasis
#print axioms CatLib.LinearModuleCategory.finite_reachable
#print axioms CatLib.LinearModuleCategory.irreducible_of_reachable
#print axioms CatLib.LinearModuleCategory.irreducible_iff_reachable
