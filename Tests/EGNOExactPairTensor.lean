/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:01:15 +08:00
-/
import CatLib.TensorCategory.Module.ExactPairTensor

open CatLib CategoryTheory MonoidalCategory

#check DualModuleCategory.faithful_eval_of_separator
#check DualModuleCategory.faithful_evaluation
#check dualTensorFunctor_exactPair
#check dualTensorFunctor_isTensorFunctor
#check IsSurjectivePair.dual
#check IsInjectivePair.dual

universe u v w z
variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
    [FiniteTensorCategory k C] [FiniteTensorCategory k D]
    (F : C ⥤ D) [F.Monoidal] [F.Additive] [IsTensorFunctor k F]
    (M : Type z) [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [MonoidalLeftAction D M] [LinearModuleCategory D M k]

example (e : IsExactModuleAction D M) (s : IsSurjectivePair F M) :
    letI := RestrictAction.action F M
    IsInjectivePair (dualTensorFunctor k F M) M := s.dual k e

example (e : IsExactModuleAction D M) (i : IsInjectivePair F M) :
    letI := RestrictAction.action F M
    IsSurjectivePair (dualTensorFunctor k F M) M := i.dual k e

#print axioms CatLib.DualModuleCategory.faithful_eval_of_separator
#print axioms CatLib.DualModuleCategory.faithful_evaluation
#print axioms CatLib.dualTensorFunctor_exactPair
#print axioms CatLib.dualTensorFunctor_isTensorFunctor
#print axioms CatLib.IsSurjectivePair.dual
#print axioms CatLib.IsInjectivePair.dual
