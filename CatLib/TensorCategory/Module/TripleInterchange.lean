/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:09:24 +08:00
-/
module

public import CatLib.TensorCategory.Module.InterchangeDescent
public import CatLib.TensorCategory.Module.BalancedTriple

/-! # Interchange of the two descended outer actions

The comparison `J(V(U(m,n),p)) ≅ S(m,W(n,p))` identifies the squares
for the outer actions of `A` and `B` on a pure tensor. This supplies the
pointwise interchange needed for descent to all objects of the product.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor
open CategoryTheory MonoidalCategory MonoidalOpposite Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

variable {C D E K M N P L R X Y : Type*} [Category* C] [Category* D] [Category* E] [Category* K]
    [Category* M] [Category* N] [Category* P] [Category* L] [Category* R] [Category* X] [Category* Y]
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
    {U : BalancedBifunctor D M N L} {V : BalancedBifunctor E L P X}
    {W : BalancedBifunctor E N P R} {S : BalancedBifunctor D M R Y}
    (u : U.OuterActions C E) (v : V.OuterActions C K) (w : W.OuterActions D K)
    (s : S.OuterActions C K) (J : X ⥤ Y) [J.LeftLinear C] [J.LeftLinear Kᴹᵒᵖ]
    (i : U.tripleLeft V ⋙ J ≅ W.tripleRight S)
local notation "mn" m:max n:max => U.toFunctor.obj (m,n)
local notation "np" n:max p:max => W.toFunctor.obj (n,p)
local notation "lhs" m:max n:max p:max => V.toFunctor.obj (mn m n,p)

/-- The two outer compatibility squares of a triple comparison imply
that its comparison functor satisfies interchange on pure tensors. -/
theorem interchange_triple_pure
    (hl : ∀ (A : C) m n p, (μₗ J A (lhs m n p) ≫ J.map (v.leftIso A (mn m n) p).hom) ≫
        J.map ((V.first p).map (u.leftIso A m n).hom) ≫ i.hom.app (A ⊙ₗ m,n,p) =
          A ⊴ₗ i.hom.app (m,n,p) ≫ (s.leftIso A m (np n p)).hom)
    (hr : ∀ (B : K) m n p, (μₗ J (mop B) (lhs m n p) ≫ J.map (v.rightIso (mn m n) p B).hom) ≫
        i.hom.app (m,n,p ⊙ᵣ B) = i.hom.app (m,n,p) ⊵ᵣ B ≫
          (s.rightIso m (np n p) B).hom ≫ (S.second m).map (w.rightIso n p B).hom)
    (A : C) (B : K) (m : M) (n : N) (p : P) : InterchangeAt J A (lhs m n p) B := by
  let l (q : P) := v.leftIso A (mn m n) q ≪≫ (V.first q).mapIso (u.leftIso A m n)
  let r (z : M) := v.rightIso (mn z n) p B
  let a (q : P) := s.leftIso A m (np n q)
  let b (z : M) := s.rightIso z (np n p) B ≪≫ (S.second z).mapIso (w.rightIso n p B)
  refine interchangeAt_of_square J A B (l p) (r m) (l (p ⊙ᵣ B)) (r (A ⊙ₗ m))
    (a p) (b m) (a (p ⊙ᵣ B)) (b (A ⊙ₗ m)) (i.app (m,n,p)) (i.app (A ⊙ₗ m,n,p))
    (i.app (m,n,p ⊙ᵣ B)) (i.app (A ⊙ₗ m,n,p ⊙ᵣ B)) ?_ ?_ ?_ ?_ ?_ ?_
  · dsimp only [l, r, Iso.trans_hom, Functor.mapIso_hom]
    erw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, v.right_naturality,
      reassoc_of% v.interchange]
    rfl
  · dsimp only [a, b, Iso.trans_hom, Functor.mapIso_hom]
    erw [MonoidalLeftAction.actionHomRight_comp, Category.assoc, s.left_naturality,
      ← reassoc_of% s.interchange]
    rfl
  · dsimp only [l, Iso.trans_hom, Functor.mapIso_hom]
    rw [J.map_comp, Category.assoc, ← Category.assoc (μₗ J A _)]
    exact hl A m n p
  · rw [← Category.assoc]
    exact hr B m n p
  · dsimp only [l, Iso.trans_hom, Functor.mapIso_hom]
    rw [J.map_comp, Category.assoc, ← Category.assoc (μₗ J A _)]
    exact hl A m n (p ⊙ᵣ B)
  · rw [← Category.assoc]
    exact hr B (A ⊙ₗ m) n p

end CatLib.BalancedBifunctor
