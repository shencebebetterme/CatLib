/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:35:07 +08:00
-/
import CatLib.TensorCategory.Module.GrothendieckGenerator

open CatLib CategoryTheory MonoidalCategory MonoidalLeftAction
open CatLib.LinearModuleCategory CatLib.ModuleInternalHom

#check preservesFiniteColimits_of_projective
#check preservesFiniteColimits_of_exactAction
#check epi_eval_of_simple_factors
#check generator_iff_composition_factors
#check generator_of_reachable
#check PositiveModuleBasis.Generates
#check generates_iff_simple_factors
#check generator_iff_positive
#check exists_moduleEquivalence_of_finite
#check reconstructionOfSimpleFactors
#check exists_moduleEquivalence_of_positive_generator

universe u v w
variable (k : Type*) [Field k] {C : Type u} {M : Type w}
    [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalPreadditive C] [IsMultitensorCategory k C] [FiniteAbelianCategory k C]
    [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

include k in
example [FiniteAbelianCategory k M] :
    ∃ A : Mon C, Nonempty (ModuleEquivalence C M (RightModules A.X)) :=
  exists_moduleEquivalence_of_finite k

example (exactM : IsExactModuleAction C M) {m : M}
    (gen : letI := grothendieckModule k C M
           (positiveModuleBasis k C M).Generates (objectGrothendieckClass k m)) :
    ∃ (H : M → C) (h : ∀ n, ModuleInternalHom C m n (H n)),
      Nonempty (ModuleEquivalence C M (RightModules (endAlgebra (h m)).X)) :=
  exists_moduleEquivalence_of_positive_generator k exactM gen

#print axioms CatLib.ModuleInternalHom.preservesFiniteColimits_of_projective
#print axioms CatLib.ModuleInternalHom.preservesFiniteColimits_of_exactAction
#print axioms CatLib.ModuleInternalHom.generator_iff_composition_factors
#print axioms CatLib.ModuleInternalHom.generator_of_reachable
#print axioms CatLib.ModuleInternalHom.generator_iff_positive
#print axioms CatLib.ModuleInternalHom.exists_moduleEquivalence_of_finite
#print axioms CatLib.ModuleInternalHom.reconstructionOfSimpleFactors
#print axioms CatLib.ModuleInternalHom.exists_moduleEquivalence_of_positive_generator
