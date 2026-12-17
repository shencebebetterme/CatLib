/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:19:47 +08:00
-/
import CatLib.TensorCategory.Module.BimoduleTensorSource

/-! Client check for changing both inputs of a balanced product. -/

noncomputable section
open CategoryTheory MonoidalCategory CatLib
universe v u
variable {C D E M N P M' N' : Type*}
    [Category* C] [Category* D] [Category* E] [Category* M] [Category* N]
    [Category* P] [Category* M'] [Category* N']
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [MonoidalLeftAction D N]
    [MonoidalRightAction E N] [MonoidalLeftAction C P] [MonoidalRightAction E P]
    [MonoidalLeftAction C M'] [MonoidalRightAction D M'] [MonoidalLeftAction D N']
    [MonoidalRightAction E N']
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P]
    [BimoduleCategory C D M'] [BimoduleCategory D E N']
    {k : Type*} [Field k] [Abelian M] [Abelian N] [Abelian P] [Abelian M'] [Abelian N']
    [Linear k M] [Linear k N] [Linear k P] [Linear k M'] [Linear k N']
    (T : BimoduleTensorProduct.{v,u} k C D E M N P)
    (F : BimoduleCategoryEquivalence C D M' M) (G : BimoduleCategoryEquivalence D E N' N)
    [F.functor.toFunctor.Linear k] [G.functor.toFunctor.Linear k]

include T F G in
example : BimoduleTensorProduct.{v,u} k C D E M' N' P := T.ofSourceEquivalence F G

example (m : M') (n : N') :
    (T.ofSourceEquivalence F G).tensor.obj.toFunctor.obj (m,n) =
      T.tensor.obj.toFunctor.obj (F.functor.toFunctor.obj m, G.functor.toFunctor.obj n) := rfl

#print axioms CatLib.BalancedBifunctor.precompose
#print axioms CatLib.BalancedBifunctor.inputEquivalence
#print axioms CatLib.RelativeDeligneTensorProduct.ofSourceEquivalence
#print axioms CatLib.BalancedBifunctor.OuterActions.precompose
#print axioms CatLib.BimoduleTensorProduct.ofSourceEquivalence
