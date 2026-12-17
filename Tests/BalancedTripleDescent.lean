/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:44:25 +08:00
-/
import CatLib.TensorCategory.Module.BalancedTripleDescent

/-! # Balanced restriction on triple products -/

open CategoryTheory MonoidalCategory CatLib
open scoped MonoidalLeftAction MonoidalRightAction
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
    (left : ∀ d : D, rightExactLinear k R R (MonoidalLeftAction.actionLeft R d))


local notation "pairU" => U.tensor.obj
local notation "pairV" => V.tensor.obj
local notation "w" => W.tensor.obj
local notation "pairS" => S.tensor.obj

include left in
example (J : X ⥤ X) (hJ : rightExactLinear k X X J)
    (e : (pairU).tripleLeft (pairV) ⋙ J ≅ (w).tripleRight (pairS))
    (bal₁ : ∀ d m n p,
      J.map (((pairV).first p).map ((pairU).balance m d n).hom) ≫ e.hom.app (m,d ⊙ₗ n,p) =
        e.hom.app (m ⊙ᵣ d,n,p) ≫ ((pairS).balance m d ((w).toFunctor.obj (n,p))).hom ≫
          ((pairS).second m).map (W.outer.leftIso d n p).hom)
    (bal₂ : ∀ x m n p,
      J.map (((pairV).first p).map (U.outer.rightIso m n x).inv ≫
        ((pairV).balance ((pairU).toFunctor.obj (m,n)) x p).hom) ≫ e.hom.app (m,n,x ⊙ₗ p) =
      e.hom.app (m,n ⊙ᵣ x,p) ≫ ((pairS).second m).map ((w).balance n x p).hom)
    (a : J ⟶ J) : ∃! t : 𝟭 X ⟶ 𝟭 X, Functor.whiskerLeft J t = a := by
  have h : rightExactLinear k X X (𝟭 X) := ⟨inferInstanceAs (Limits.PreservesFiniteColimits (𝟭 X)),
    inferInstance⟩
  exact U.existsUnique_of_triple V W S left J hJ e bal₁ bal₂ h h a

#print axioms BimoduleTensorProduct.lift_tripleRight
#print axioms BimoduleTensorProduct.tripleLeft_ext
#print axioms BimoduleTensorProduct.existsUnique_of_triple
