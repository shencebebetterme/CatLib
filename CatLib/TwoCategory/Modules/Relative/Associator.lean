/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:40:31 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Flip
public import CatLib.TensorCategory.Module.PrecompositionBoth
public import CatLib.TensorCategory.Module.TripleBimoduleEquivalence

/-! # The associator between distinct models of the two bracketings

The right bracketing factors through the left one. Exchanging the factors
of every relative product gives a factorization in the other direction.
Both have fully faithful restriction on linear right-exact functors by
two successive applications of universality. This proves that the first
factorization is an equivalence. Descent of the outer actions makes it a
bimodule equivalence with the specified comparison on pure triples.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleTensorProduct
open CategoryTheory MonoidalCategory Limits
open scoped MonoidalLeftAction MonoidalRightAction BimoduleFlip
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  MonoidalRightAction.monoidalOppositeRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
universe u v

section
variable {k : Type*} [Field k] {C D E K : Type*} {M N P L R X Y : Type u}
    [Category* C] [Category* D] [Category* E] [Category* K]
    [Category.{v} M] [Category.{v} N] [Category.{v} P] [Category.{v} L] [Category.{v} R] [Category.{v} X] [Category.{v} Y]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory K]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction E P] [MonoidalRightAction K P]
    [MonoidalLeftAction C L] [MonoidalRightAction E L]
    [MonoidalLeftAction D R] [MonoidalRightAction K R]
    [MonoidalLeftAction C X] [MonoidalRightAction K X]
    [MonoidalLeftAction C Y] [MonoidalRightAction K Y]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory E K P]
    [BimoduleCategory C E L] [BimoduleCategory D K R] [BimoduleCategory C K X] [BimoduleCategory C K Y]
    [Abelian M] [Abelian N] [Abelian P] [Abelian L] [Abelian R] [Abelian X] [Abelian Y]
    [Linear k M] [Linear k N] [Linear k P] [Linear k L] [Linear k R] [Linear k X] [Linear k Y]
    (U : BimoduleTensorProduct.{v,u} k C D E M N L)
    (V : BimoduleTensorProduct.{v,u} k C E K L P X)
    (W : BimoduleTensorProduct.{v,u} k D E K N P R)
    (S : BimoduleTensorProduct.{v,u} k C D K M R Y)
    [∀ p : P, Projective p]

/-- Restricting along the comparison of two universal bracketings is fully faithful. -/
theorem tripleLift_hasFullyFaithfulRestriction
    [∀ e : E, PreservesFiniteColimits (MonoidalRightAction.actionRight L e)]
    [∀ e : E, (MonoidalRightAction.actionRight L e).Linear k]
    (leftR : ∀ d : D, rightExactLinear k R R (MonoidalLeftAction.actionLeft R d)) :
    HasFullyFaithfulRestriction k
      (U.tripleLift W.tensor W.outer S.tensor V.toRelativeDeligneTensorProduct).obj := by
  let J := U.tripleLift W.tensor W.outer S.tensor V.toRelativeDeligneTensorProduct
  intro A _ _ _ F G hF hG a
  exact U.existsUnique_of_triple V W S leftR J.obj J.property
    (U.tripleLiftIso W.tensor W.outer S.tensor V.toRelativeDeligneTensorProduct)
    (U.tripleLiftIso_balance₁ W.tensor W.outer S.tensor V.toRelativeDeligneTensorProduct)
    (U.tripleLiftIso_balance₂ W.tensor W.outer S.tensor V.toRelativeDeligneTensorProduct) hF hG a

/-- Reassociate a triple of bimodule products, with distinct finite split
semisimple targets and right-exact linear translations. -/
theorem exists_associator_of_actions
    [∀ m : M, Projective m] [FiniteAbelianCategory k X] [FiniteAbelianCategory k Y]
    (rightM : ∀ d : D, rightExactLinear k M M (MonoidalRightAction.actionRight M d))
    (rightL : ∀ e : E, rightExactLinear k L L (MonoidalRightAction.actionRight L e))
    (leftR : ∀ d : D, rightExactLinear k R R (MonoidalLeftAction.actionLeft R d))
    (leftX : ∀ A : C, rightExactLinear k X X (MonoidalLeftAction.actionLeft X A))
    (rightX : ∀ B : K, rightExactLinear k X X (MonoidalRightAction.actionRight X B))
    (leftY : ∀ A : C, rightExactLinear k Y Y (MonoidalLeftAction.actionLeft Y A))
    (rightY : ∀ B : K, rightExactLinear k Y Y (MonoidalRightAction.actionRight Y B))
    (ssX : ∀ x : X, IsFiniteSemisimple x) (splitX : IsSplit k X)
    (ssY : ∀ y : Y, IsFiniteSemisimple y) (splitY : IsSplit k Y) :
    ∃ (T : BimoduleCategoryEquivalence C K X Y)
      (a : U.tensor.obj.tripleLeft V.tensor.obj ⋙ T.functor.toFunctor ≅
        W.tensor.obj.tripleRight S.tensor.obj),
      rightExactLinear k X Y T.functor.toFunctor ∧
      BalancedBifunctor.IsReassociation U.outer (V.outer.postcompose T.functor) W.outer S.outer a := by
  let (e : E) : PreservesFiniteColimits (MonoidalRightAction.actionRight L e) := (rightL e).1
  let (e : E) : (MonoidalRightAction.actionRight L e).Linear k := (rightL e).2
  let (d : Dᴹᵒᵖ) : PreservesFiniteColimits (MonoidalRightAction.actionRight R d) := (leftR d.unmop).1
  let (d : Dᴹᵒᵖ) : (MonoidalRightAction.actionRight R d).Linear k := (leftR d.unmop).2
  let J := U.tripleLift W.tensor W.outer S.tensor V.toRelativeDeligneTensorProduct
  let H := W.flip.tripleLift U.flip.tensor U.flip.outer V.flip.tensor S.flip.toRelativeDeligneTensorProduct
  have j : HasFullyFaithfulRestriction k J.obj := U.tripleLift_hasFullyFaithfulRestriction V W S leftR
  have h : HasFullyFaithfulRestriction k H.obj := W.flip.tripleLift_hasFullyFaithfulRestriction S.flip U.flip V.flip
    (fun e => rightL e.unmop)
  exact U.exists_triple_equivalence_of_isEquivalence V W S rightM rightL leftX rightX leftY rightY
    (isEquivalence_of_mutual_restriction ssX splitX ssY splitY J.obj H.obj J.property H.property j h)

end

variable {k : Type*} [Field k] [IsAlgClosed k] {C D E K : Type*}
    [Category* C] [Category* D] [Category* E] [Category* K]
    [FusionCategory k C] [FusionCategory k D] [FusionCategory k E] [FusionCategory k K]
    {M : FiniteSemisimpleBimoduleCategory.{u,v} k C D}
    {N : FiniteSemisimpleBimoduleCategory.{u,v} k D E}
    {P : FiniteSemisimpleBimoduleCategory.{u,v} k E K}
    {L : FiniteSemisimpleBimoduleCategory.{u,v} k C E}
    {R : FiniteSemisimpleBimoduleCategory.{u,v} k D K}
    {X Y : FiniteSemisimpleBimoduleCategory.{u,v} k C K}
    (U : BimoduleTensorProduct.{v,u} k C D E M.carrier N.carrier L.carrier)
    (V : BimoduleTensorProduct.{v,u} k C E K L.carrier P.carrier X.carrier)
    (W : BimoduleTensorProduct.{v,u} k D E K N.carrier P.carrier R.carrier)
    (S : BimoduleTensorProduct.{v,u} k C D K M.carrier R.carrier Y.carrier)

/-- The relative tensor product of finite semisimple bimodule categories
is associative up to a linear bimodule equivalence preserving the four
structural isomorphisms on pure triples. -/
theorem exists_associator :
    ∃ (T : BimoduleCategoryEquivalence C K X.carrier Y.carrier)
      (a : U.tensor.obj.tripleLeft V.tensor.obj ⋙ T.functor.toFunctor ≅
        W.tensor.obj.tripleRight S.tensor.obj),
      rightExactLinear k X.carrier Y.carrier T.functor.toFunctor ∧
      BalancedBifunctor.IsReassociation U.outer (V.outer.postcompose T.functor) W.outer S.outer a := by
  let (m : M.carrier) : Projective m := projective_of_semisimple M.semisimple m
  let (p : P.carrier) : Projective p := projective_of_semisimple P.semisimple p
  exact U.exists_associator_of_actions V W S M.rightBy L.rightBy R.leftBy
    X.leftBy X.rightBy Y.leftBy Y.rightBy X.semisimple (split_of_isAlgClosed X.carrier k)
    Y.semisimple (split_of_isAlgClosed Y.carrier k)

end CatLib.BimoduleTensorProduct
