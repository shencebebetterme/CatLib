/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 13:34:11 +08:00
-/
module

import CatLib.FusionCategory.Dualizable
import CatLib.TensorCategory.Module.SemisimpleCat.Equivalence

/-! # The two exactness conventions use the same bimodule action -/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalRightAction

variable (k : Type*) [Field k]

section LeftModules

variable (C D E M N : Type*) [Category* C] [Category* D]
  [Category* E] [Category* M] [Category* N] [MonoidalCategory C] [MonoidalCategory D]
  [MonoidalCategory E] [Preadditive M] [Linear k M] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [MonoidalRightAction D M] [MonoidalRightAction E N]
  [CatLib.BimoduleCategory C D M] [CatLib.BimoduleCategory C E N]
  [∀ d : D, (MonoidalRightAction.actionRight M d).Additive]
  [∀ d : D, (MonoidalRightAction.actionRight M d).Linear k]
  [∀ e : E, (MonoidalRightAction.actionRight N e).Additive]
  [∀ e : E, (MonoidalRightAction.actionRight N e).Linear k]

section LeftExact

variable [∀ d : D, PreservesFiniteLimits (MonoidalRightAction.actionRight M d)]
  [∀ e : E, PreservesFiniteLimits (MonoidalRightAction.actionRight N e)]

noncomputable example : CatLib.BimoduleCategory E D (LeftExactModuleFunctor k C N M) :=
  inferInstance

example (F : LeftExactModuleFunctor k C N M) (e : E) (d : D) (n : N) :
    ((e ⊙ₗ F) ⊙ᵣ d).obj.toFunctor.obj n = F.obj.toFunctor.obj (n ⊙ᵣ e) ⊙ᵣ d := rfl

end LeftExact

section RightExact

variable [∀ d : D, PreservesFiniteColimits (MonoidalRightAction.actionRight M d)]
  [∀ e : E, PreservesFiniteColimits (MonoidalRightAction.actionRight N e)]

noncomputable example : CatLib.BimoduleCategory E D (LeftModuleFunctor k C N M) :=
  inferInstance

example (F : LeftModuleFunctor k C N M) (e : E) (d : D) (n : N) :
    (e ⊙ₗ (F ⊙ᵣ d)).obj.toFunctor.obj n = F.obj.toFunctor.obj (n ⊙ᵣ e) ⊙ᵣ d := rfl

end RightExact

#print axioms CatLib.ModuleFunctor.prePostAction
#print axioms LeftModuleFunctor.objects_eq_rightExactModuleFunctor
#print axioms LeftModuleFunctor.bimoduleAction
#print axioms LeftExactModuleFunctor.bimoduleAction


end LeftModules

section RightModules

variable (C D E M N : Type*) [Category* C] [Category* D] [Category* E] [Category* M]
  [Category* N] [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
  [Preadditive M] [Linear k M] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C M] [MonoidalLeftAction E N]
  [MonoidalRightAction D M] [MonoidalRightAction D N]
  [CatLib.BimoduleCategory C D M] [CatLib.BimoduleCategory E D N]
  [∀ c : C, (MonoidalLeftAction.actionLeft M c).Additive]
  [∀ c : C, (MonoidalLeftAction.actionLeft M c).Linear k]
  [∀ c : C, PreservesFiniteColimits (MonoidalLeftAction.actionLeft M c)]
  [∀ e : E, (MonoidalLeftAction.actionLeft N e).Additive]
  [∀ e : E, (MonoidalLeftAction.actionLeft N e).Linear k]
  [∀ e : E, PreservesFiniteColimits (MonoidalLeftAction.actionLeft N e)]

noncomputable example : CatLib.BimoduleCategory E C (RightModuleFunctor k D M N) :=
  inferInstance

example (F : RightModuleFunctor k D M N) (e : E) (c : C) (m : M) :
    ((e ⊙ₗ F) ⊙ᵣ c).functor.obj m = e ⊙ₗ F.functor.obj (c ⊙ₗ m) := rfl

end RightModules

#print axioms CatLib.BimoduleCategory.unreverse_reverse
#print axioms CatLib.BimoduleCategory.reverse_unreverse
#print axioms CategoryTheory.SemisimpleModuleCat.ofEquivalence
#print axioms CategoryTheory.SemisimpleModuleCat.underlying_ofEquivalence
#print axioms CategoryTheory.RightModuleFunctor.bimoduleAction
