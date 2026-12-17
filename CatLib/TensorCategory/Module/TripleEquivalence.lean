/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:53:30 +08:00
-/
module

public import CatLib.TensorCategory.Module.TripleLift
public import CatLib.TensorCategory.Module.BalancedTripleDescent
public import CatLib.TensorCategory.Module.DetectEquivalence

/-! # The equivalence comparing two iterated tensor products

The factorization `J(V(U(m,n),p)) ≅ S(m,W(n,p))` respects both balances.
Consequently precomposition with `J` is fully faithful on linear right-exact
endofunctors, so `J` is an equivalence in a finite split semisimple target.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleTensorProduct
open CategoryTheory MonoidalCategory Limits
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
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

include left ss split in
/-- Universal pairings with split semisimple common target yield an equivalence
of the two bracketings, respecting both interior balancings. -/
theorem tripleLift_isEquivalence :
    (U.tripleLift W.tensor W.outer S.tensor V.toRelativeDeligneTensorProduct).obj.IsEquivalence := by
  let J := U.tripleLift W.tensor W.outer S.tensor V.toRelativeDeligneTensorProduct
  apply isEquivalence_of_precomposition ss split J.obj J.property
  exact fun hF hG a => U.existsUnique_of_triple V W S left J.obj J.property
    (U.tripleLiftIso W.tensor W.outer S.tensor V.toRelativeDeligneTensorProduct)
    (U.tripleLiftIso_balance₁ W.tensor W.outer S.tensor V.toRelativeDeligneTensorProduct)
    (U.tripleLiftIso_balance₂ W.tensor W.outer S.tensor V.toRelativeDeligneTensorProduct) hF hG a

end CatLib.BimoduleTensorProduct
