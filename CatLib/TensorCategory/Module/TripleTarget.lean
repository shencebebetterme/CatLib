/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:46:29 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedTriple
public import CatLib.TensorCategory.Module.BimoduleTensorTarget

/-!
# Cancelling a change of target from a balanced reassociation

For an isomorphism of bimodule functors `i : id ≅ J`, precompose a
reassociation `J(V(U(m,n),p)) ≅ S(m,W(n,p))` with `i`. The resulting
comparison respects the original outer actions and both balancings.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C D E K M N P L R X : Type*} [Category* C] [Category* D] [Category* E] [Category* K]
    [Category* M] [Category* N] [Category* P] [Category* L] [Category* R] [Category* X]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory K]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction E P] [MonoidalRightAction K P]
    [MonoidalLeftAction C L] [MonoidalRightAction E L]
    [MonoidalLeftAction D R] [MonoidalRightAction K R]
    [MonoidalLeftAction C X] [MonoidalRightAction K X]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory E K P]
    [BimoduleCategory C E L] [BimoduleCategory D K R] [BimoduleCategory C K X]
    {U : BalancedBifunctor D M N L} {V : BalancedBifunctor E L P X}
    {W : BalancedBifunctor E N P R} {S : BalancedBifunctor D M R X}
open MonoidalOpposite Functor.LaxLeftLinear
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

local notation "mn" m:max n:max => U.toFunctor.obj (m,n)
local notation "np" n:max p:max => W.toFunctor.obj (n,p)
variable {u : U.OuterActions C E} {v : V.OuterActions C K}
    {w : W.OuterActions D K} {s : S.OuterActions C K}
local notation "I" => BimoduleFunctor.id C K X

/-- Postcomposing the left pairing by the identity bimodule functor
does not change compatibility. -/
theorem IsReassociation.postcompose_id {α : U.tripleLeft V ≅ W.tripleRight S}
    (r : IsReassociation u v w s α) :
    IsReassociation u (v.postcompose (I)) w s α where
  left A m n p := by
    change (𝟙 _ ≫ (v.leftIso A (mn m n) p).hom) ≫ _ ≫ _ = _
    rw [Category.id_comp]
    exact r.left A m n p
  right A m n p := by
    change (𝟙 _ ≫ (v.rightIso (mn m n) p A).hom) ≫ _ = _
    rw [Category.id_comp]
    exact r.right A m n p
  balance₁ := r.balance₁
  balance₂ := r.balance₂

variable {J : BimoduleFunctor C K X X}
    {α : U.tripleLeft V ⋙ J.toFunctor ≅ W.tripleRight S}
    (r : IsReassociation u (v.postcompose J) w s α)

local notation "z" m:max n:max p:max => V.toFunctor.obj (mn m n,p)

include r in
/-- Remove an equivariantly trivial postcomposition, retaining all four squares. -/
theorem IsReassociation.removeTarget (i : (I) ≅ J) :
    IsReassociation u v w s
      ((U.tripleLeft V).rightUnitor.symm ≪≫
        Functor.isoWhiskerLeft (U.tripleLeft V)
          ((BimoduleFunctor.forget (C := C) (D := K) (M := X) (N := X)).mapIso (X := I) (Y := J) i) ≪≫ α) := by
  have nat {x y z' : X} (f : x ⟶ y) (g : J.toFunctor.obj y ⟶ z') :
      f ≫ i.hom.hom.app y ≫ g = i.hom.hom.app x ≫ J.toFunctor.map f ≫ g :=
    i.hom.hom.naturality_assoc f g
  have l (A : C) (x : X) : i.hom.hom.app (A ⊙ₗ x) = A ⊴ₗ i.hom.hom.app x ≫ μₗ J.toFunctor A x :=
    (Category.id_comp _).symm.trans (i.hom.left A x)
  have t (A : K) (x : X) : i.hom.hom.app (x ⊙ᵣ A) = i.hom.hom.app x ⊵ᵣ A ≫ μₗ J.toFunctor (mop A) x :=
    (Category.id_comp _).symm.trans (i.hom.right (mop A) x)
  constructor <;> simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom,
    Functor.rightUnitor_inv_app, Category.id_comp]
  · intro A m n p
    change (v.leftIso A (mn m n) p).hom ≫ (V.first p).map (u.leftIso A m n).hom ≫
        i.hom.hom.app (z (A ⊙ₗ m) n p) ≫ α.hom.app (A ⊙ₗ m,n,p) =
      A ⊴ₗ (i.hom.hom.app (z m n p) ≫ α.hom.app (m,n,p)) ≫ _
    erw [nat, nat, l, Category.assoc, MonoidalLeftAction.actionHomRight_comp,
      Category.assoc]
    exact congrArg (A ⊴ₗ i.hom.hom.app (z m n p) ≫ ·)
      ((Category.assoc ..).symm.trans (r.left A m n p))
  · intro A m n p
    change (v.rightIso (mn m n) p A).hom ≫ i.hom.hom.app (z m n (p ⊙ᵣ A)) ≫
        α.hom.app (m,n,p ⊙ᵣ A) =
      (i.hom.hom.app (z m n p) ≫ α.hom.app (m,n,p)) ⊵ᵣ A ≫ _ ≫ _
    erw [nat, t, Category.assoc, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    exact congrArg (i.hom.hom.app (z m n p) ⊵ᵣ A ≫ ·)
      ((Category.assoc ..).symm.trans (r.right A m n p))
  · intro A m n p
    change (V.first p).map (U.balance m A n).hom ≫
        i.hom.hom.app (z m (A ⊙ₗ n) p) ≫ α.hom.app (m,A ⊙ₗ n,p) =
      (i.hom.hom.app (z (m ⊙ᵣ A) n p) ≫ α.hom.app (m ⊙ᵣ A,n,p)) ≫ _ ≫ _
    erw [nat, Category.assoc]
    exact congrArg (i.hom.hom.app (z (m ⊙ᵣ A) n p) ≫ ·) (r.balance₁ A m n p)
  · intro A m n p
    change (V.first p).map (u.rightIso m n A).inv ≫ (V.balance (mn m n) A p).hom ≫
        i.hom.hom.app (z m n (A ⊙ₗ p)) ≫ α.hom.app (m,n,A ⊙ₗ p) =
      (i.hom.hom.app (z m (n ⊙ᵣ A) p) ≫ α.hom.app (m,n ⊙ᵣ A,p)) ≫ _
    erw [nat, nat, Category.assoc]
    exact congrArg (i.hom.hom.app (z m (n ⊙ᵣ A) p) ≫ ·) (r.balance₂ A m n p)

end CatLib.BalancedBifunctor
