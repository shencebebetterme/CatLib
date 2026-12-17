/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:50:38 +08:00
-/
import CatLib.TensorCategory.Module.DualLinearAction

/-! EGNO 7.12.7. Test the dual action including its linear module axioms. -/

noncomputable section
open CatLib CategoryTheory MonoidalCategory MonoidalLeftAction Limits
universe u v w z

variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
  {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
  [MonoidalLeftAction C M] [LinearModuleCategory C M k] (exactM : IsExactModuleAction C M)
  {N : Type z} [Category* N] [Abelian N] [Linear k N]
  [MonoidalLeftAction C N] [LinearModuleCategory C N k]

include exactM

example (F : RightExactModuleFunctor C M N k) [h : Projective F] (m : M) :
    Projective (F.obj.toFunctor.obj m) :=
  RightExactModuleFunctor.projective_obj k exactM F h m

example : IsExactModuleAction (DualModuleCategory C M k) M :=
  DualModuleCategory.isExactModuleAction k exactM

example :
    letI := DualModuleCategory.finiteMultitensorOfExact k exactM
    LinearModuleCategory (DualModuleCategory C M k) M k :=
  DualModuleCategory.linearModuleCategory k exactM

example (m : M) :
    PreservesFiniteLimits (actionRight (DualModuleCategory C M k) m) ∧
      PreservesFiniteColimits (actionRight (DualModuleCategory C M k) m) :=
  DualModuleCategory.actionRight_exact k exactM m

#print axioms RightExactModuleFunctor.regularEquivalence
#print axioms RightExactModuleFunctor.precompose_projective
#print axioms RightExactModuleFunctor.projective_obj
#print axioms RightExactModuleFunctor.evaluation_exact
#print axioms DualModuleCategory.isExactModuleAction
#print axioms DualModuleCategory.actionRight_exact
#print axioms DualModuleCategory.linearModuleCategory
