/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:08:08 +08:00
-/
import CatLib.TensorCategory.Module.MoritaSecondDual

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction CatLib
open CatLib.DualModuleCategory

#check moritaHomCompIso
#check moritaSecondDual
#check moritaSecondDual_δ_app
#check moritaSecondDual_η_app
#check moritaSecondDual_isEquivalence
#print axioms moritaHomCompIso
#print axioms moritaHom_monoidal
#print axioms regularExactModuleAction
#print axioms ModuleFunctor.regularExactAction_monoidal
#print axioms moritaSecondDual
#print axioms moritaSecondDual_monoidal
#print axioms moritaSecondDual_additive
#print axioms moritaSecondDual_linear
#print axioms moritaSecondDual_δ_app
#print axioms moritaSecondDual_η_app
#print axioms moritaSecondDual_isEquivalence_of_local
#print axioms moritaSecondDual_isEquivalence

universe u v w
variable (k : Type*) [Field k] (C : Type u) [Category.{v} C] [FiniteMultitensorCategory k C]
    (M : Type w) [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]

attribute [local instance] regularLinearModuleCategory RightExactModuleFunctor.abelian

example (h : IsExactModuleAction C M) (hf : IsFaithfulModuleCategory C M) :
    let A := moritaSecondDual k C M
    A.IsEquivalence ∧ A.Additive ∧ A.Linear k ∧ Nonempty A.Monoidal :=
  ⟨moritaSecondDual_isEquivalence k C M h hf, inferInstance, inferInstance, ⟨inferInstance⟩⟩
