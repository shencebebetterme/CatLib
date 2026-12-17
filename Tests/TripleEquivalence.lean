/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:55:20 +08:00
-/
import CatLib.TensorCategory.Module.TripleEquivalence

/-! # Factoring a triple product through the other bracketing -/

open CategoryTheory MonoidalCategory Limits CatLib
noncomputable section
universe u v

variable {k : Type*} [Field k] {C D E K M N P : Type*} {L R X : Type u}
    [Category* C] [Category* D] [Category* E] [Category* K]
    [Category* M] [Category* N] [Category* P] [Category.{v} L] [Category.{v} R] [Category.{v} X]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory K]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction E P] [MonoidalRightAction K P]
    [MonoidalLeftAction C L] [MonoidalRightAction E L]
    [MonoidalLeftAction D R] [MonoidalRightAction K R]
    [MonoidalLeftAction C X] [MonoidalRightAction K X]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory E K P]
    [BimoduleCategory C E L] [BimoduleCategory D K R] [BimoduleCategory C K X]
    [Abelian M] [Abelian N] [Abelian P] [Abelian L] [Abelian R] [Abelian X]
    [Linear k M] [Linear k N] [Linear k P] [Linear k L] [Linear k R] [Linear k X]
    (U : BimoduleTensorProduct.{v,u} k C D E M N L)
    (V : BimoduleTensorProduct.{v,u} k C E K L P X)
    (W : BimoduleTensorProduct.{v,u} k D E K N P R)
    (S : BimoduleTensorProduct.{v,u} k C D K M R X)
    [∀ p : P, Projective p] [FiniteAbelianCategory k X]
    [∀ e : E, PreservesFiniteColimits (MonoidalRightAction.actionRight L e)]
    [∀ e : E, (MonoidalRightAction.actionRight L e).Linear k]
    (left : ∀ d : D, rightExactLinear k R R (MonoidalLeftAction.actionLeft R d))
    (ss : ∀ x : X, IsFiniteSemisimple x) (split : IsSplit k X)

local notation "J" => U.tripleLift W.tensor W.outer S.tensor V.toRelativeDeligneTensorProduct

example : U.tensor.obj.tripleLeft V.tensor.obj ⋙ (J).obj ≅ W.tensor.obj.tripleRight S.tensor.obj :=
  U.tripleLiftIso W.tensor W.outer S.tensor V.toRelativeDeligneTensorProduct

example : (J).obj.IsEquivalence := U.tripleLift_isEquivalence V W S left ss split

#print axioms RelativeDeligneTensorProduct.familyBifunctor_exact
#print axioms RelativeDeligneTensorProduct.balancedOfPure
#print axioms BalancedBifunctor.OuterActions.shiftSlice
#print axioms BimoduleTensorProduct.tripleBalance_app
#print axioms BimoduleTensorProduct.triplePairing
#print axioms BimoduleTensorProduct.tripleLift
#print axioms BimoduleTensorProduct.tripleLiftIso
#print axioms BimoduleTensorProduct.tripleLiftIso_balance₁
#print axioms BimoduleTensorProduct.tripleLiftIso_balance₂
#print axioms isEquivalence_of_precomposition
#print axioms BimoduleTensorProduct.tripleLift_isEquivalence
