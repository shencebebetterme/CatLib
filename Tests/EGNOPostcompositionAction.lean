/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:52:01 +08:00
-/
import CatLib.TensorCategory.Module.PostcompositionExact

open CategoryTheory MonoidalCategory MonoidalLeftAction
open CatLib CatLib.DualModuleCategory
open scoped MonoidalLeftAction
universe u v w z

#check postToEnd
#check postcompositionAction
#check actionRight_postcomposition
#check actionLeft_postcomposition
#check postcompositionExact
#check postcompositionLinearModuleCategory

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {N : Type w} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]
    {M : Type z} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]

example (exactN : IsExactModuleAction C N) (exactM : IsExactModuleAction C M) :
    letI := finiteMultitensorOfExact k exactM
    letI := RightExactModuleFunctor.abelian k C N M
    LinearModuleCategory (DualModuleCategory C M k) (RightExactModuleFunctor C N M k) k ∧
      IsExactModuleAction (DualModuleCategory C M k) (RightExactModuleFunctor C N M k) :=
  ⟨postcompositionLinearModuleCategory k exactN exactM, postcompositionExact k exactN exactM⟩

#print axioms CatLib.DualModuleCategory.postcompositionAction
#print axioms CatLib.DualModuleCategory.postcompositionLinearModuleCategory
#print axioms CatLib.DualModuleCategory.postcompositionExact
