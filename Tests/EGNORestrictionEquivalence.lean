/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:15:49 +08:00
-/
import CatLib.TensorCategory.Module.MoritaRestriction

open CategoryTheory CatLib MonoidalCategory

variable {A B M N : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
    (e : A ⥤ B) [e.Monoidal] [e.IsEquivalence] (k : Type*) [Field k]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction B M]
    [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction B N]

noncomputable example :
    letI := RestrictAction.action e M
    letI := RestrictAction.action e N
    RightExactModuleFunctor B M N k ≌ RightExactModuleFunctor A M N k := by
  letI := RestrictAction.action e M
  letI := RestrictAction.action e N
  let := RestrictAction.restrictionExact_isEquivalence e M N k
  exact (RestrictAction.restrictionExact e M N k).asEquivalence

#print axioms RestrictAction.restrict
#print axioms RestrictAction.linear
#print axioms RestrictAction.exact
#print axioms RestrictAction.extendMap_assoc
#print axioms RestrictAction.extend
#print axioms RestrictAction.restrictionExact_isEquivalence
#print axioms RestrictAction.compIso
#print axioms RightExactModuleFunctor.precompose_isEquivalence
