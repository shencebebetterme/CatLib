/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:11:12 +08:00
-/
import CatLib.TensorCategory.Module.TripleRightDescent

/-! Right linearity on a balanced comparison of iterated products. -/
noncomputable section
namespace CatLib.BimoduleTensorProduct
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalRightAction Limits
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
open Functor.LaxLeftLinear BalancedBifunctor.TripleRight
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

universe u v
variable {k : Type*} [Field k] {C D E K N P : Type*} {M L R X : Type u}
    [Category* C] [Category* D] [Category* E] [Category* K]
    [Category.{v} M] [Category* N] [Category* P] [Category.{v} L] [Category.{v} R] [Category.{v} X]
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
    (rightM : ∀ d : D, rightExactLinear k M M (actionRight M d))
    (rightL : ∀ x : E, rightExactLinear k L L (actionRight L x))
    (rightX : ∀ A : K, rightExactLinear k X X (actionRight X A))
    (J : X ⥤ X) (hJ : rightExactLinear k X X J)
    (α : U.tensor.obj.tripleLeft V.tensor.obj ⋙ J ≅ W.tensor.obj.tripleRight S.tensor.obj)
local notation "mn" m:max n:max => U.tensor.obj.toFunctor.obj (m,n)
local notation "np" n:max p:max => W.tensor.obj.toFunctor.obj (n,p)
local notation "lhs" m:max n:max p:max => V.tensor.obj.toFunctor.obj (mn m n,p)
variable
    (bal₁ : ∀ d m n p,
      J.map ((V.tensor.obj.first p).map (U.tensor.obj.balance m d n).hom) ≫ α.hom.app (m,d ⊙ₗ n,p) =
        α.hom.app (m ⊙ᵣ d,n,p) ≫ (S.tensor.obj.balance m d (W.tensor.obj.toFunctor.obj (n,p))).hom ≫
          (S.tensor.obj.second m).map (W.outer.leftIso d n p).hom)
    (bal₂ : ∀ x m n p,
      J.map ((V.tensor.obj.first p).map (U.outer.rightIso m n x).inv ≫
        (V.tensor.obj.balance (U.tensor.obj.toFunctor.obj (m,n)) x p).hom) ≫ α.hom.app (m,n,x ⊙ₗ p) =
      α.hom.app (m,n ⊙ᵣ x,p) ≫ (S.tensor.obj.second m).map (W.tensor.obj.balance n x p).hom)


include rightM rightL rightX hJ bal₁ bal₂ in
example :
    ∃ l : J.LeftLinear Kᴹᵒᵖ, letI := l; ∀ A m n p, (μₗ J (mop A) (lhs m n p) ≫ J.map (V.outer.rightIso (mn m n) p A).hom) ≫
          α.hom.app (m,n,p ⊙ᵣ A) =
        α.hom.app (m,n,p) ⊵ᵣ A ≫ (S.outer.rightIso m (np n p) A).hom ≫
          (S.tensor.obj.second m).map (W.outer.rightIso n p A).hom :=
  U.exists_triple_right V W S rightM rightL rightX rightX J hJ α bal₁ bal₂

#print axioms CatLib.SliceLineator.associativity
#print axioms CatLib.BalancedBifunctor.TripleRight.naturality
#print axioms CatLib.BalancedBifunctor.TripleRight.first_balance
#print axioms CatLib.BalancedBifunctor.TripleRight.second_balance
#print axioms CatLib.BimoduleTensorProduct.exists_triple_right
end CatLib.BimoduleTensorProduct
