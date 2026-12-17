/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:33:51 +08:00
-/
module

public import CatLib.TensorCategory.Module.IteratedPairChange

/-! # Outer actions on the changed triple product

Both iterated comparison maps commute with the actions on the left
and right. The lineators on the input functors are kept explicit.
-/

@[expose] public section
noncomputable section
namespace CatLib.BalancedBifunctor.PairChange
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
open scoped MonoidalLeftAction MonoidalRightAction CategoryTheory.Prod
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
attribute [local instance] ModuleFunctor.toRightLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
variable {C D E K M N P L R X M' N' P' L' R' X' : Type*}
    [Category* C] [Category* D] [Category* E] [Category* K]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory K]
    [Category* M] [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory C D M]
    [Category* N] [MonoidalLeftAction D N] [MonoidalRightAction E N] [BimoduleCategory D E N]
    [Category* P] [MonoidalLeftAction E P] [MonoidalRightAction K P] [BimoduleCategory E K P]
    [Category* L] [MonoidalLeftAction C L] [MonoidalRightAction E L] [BimoduleCategory C E L]
    [Category* R] [MonoidalLeftAction D R] [MonoidalRightAction K R] [BimoduleCategory D K R]
    [Category* X] [MonoidalLeftAction C X] [MonoidalRightAction K X] [BimoduleCategory C K X]
    [Category* M'] [MonoidalLeftAction C M'] [MonoidalRightAction D M'] [BimoduleCategory C D M']
    [Category* N'] [MonoidalLeftAction D N'] [MonoidalRightAction E N'] [BimoduleCategory D E N']
    [Category* P'] [MonoidalLeftAction E P'] [MonoidalRightAction K P'] [BimoduleCategory E K P']
    [Category* L'] [MonoidalLeftAction C L'] [MonoidalRightAction E L'] [BimoduleCategory C E L']
    [Category* R'] [MonoidalLeftAction D R'] [MonoidalRightAction K R'] [BimoduleCategory D K R']
    [Category* X'] [MonoidalLeftAction C X'] [MonoidalRightAction K X'] [BimoduleCategory C K X']
    {U : BalancedBifunctor D M N L} {u : U.OuterActions C E}
    {V : BalancedBifunctor E L P X} {v : V.OuterActions C K}
    {W : BalancedBifunctor E N P R} {w : W.OuterActions D K}
    {S : BalancedBifunctor D M R X} {s : S.OuterActions C K}
    {U' : BalancedBifunctor D M' N' L'} {u' : U'.OuterActions C E}
    {V' : BalancedBifunctor E L' P' X'} {v' : V'.OuterActions C K}
    {W' : BalancedBifunctor E N' P' R'} {w' : W'.OuterActions D K}
    {S' : BalancedBifunctor D M' R' X'} {s' : S'.OuterActions C K}
    {JM : BimoduleFunctor C D M M'}
    {JN : BimoduleFunctor D E N N'}
    {JP : BimoduleFunctor E K P P'}
    {JL : BimoduleFunctor C E L L'}
    {JR : BimoduleFunctor D K R R'}
    {JX : BimoduleFunctor C K X X'}
    (a : PairChange u u' JM JN JL) (b : PairChange v v' JL JP JX)
    (c : PairChange w w' JN JP JR) (d : PairChange s s' JM JR JX)

local notation "m₁" y:max => JM.toFunctor.obj y
local notation "n₁" y:max => JN.toFunctor.obj y
local notation "p₁" y:max => JP.toFunctor.obj y
local notation "F" => JX.toFunctor
local notation "mn" m:max n:max => U.toFunctor.obj (m,n)
local notation "np" n:max p:max => W.toFunctor.obj (n,p)
local notation "mn'" m:max n:max => U'.toFunctor.obj (m₁ m,n₁ n)
local notation "np'" n:max p:max => W'.toFunctor.obj (n₁ n,p₁ p)
local notation "lhs" m:max n:max p:max => V.toFunctor.obj (mn m n,p)
local notation "rhs" m:max n:max p:max => S.toFunctor.obj (m,np n p)

local notation "l" m:max n:max p:max => a.lhsIso b m n p
local notation "r" m:max n:max p:max => c.rhsIso d m n p

@[reassoc] theorem lhs_left (A : C) (m : M) (n : N) (p : P) :
    μₗ F A (lhs m n p) ≫ (F).map (v.leftIso A (mn m n) p).hom ≫
      (F).map ((V.first p).map (u.leftIso A m n).hom) ≫ (l (A ⊙ₗ m) n p).hom =
    A ⊴ₗ (l m n p).hom ≫ (v'.leftIso A (mn' m n) (p₁ p)).hom ≫
      (V'.first (p₁ p)).map (u'.leftIso A (m₁ m) (n₁ n)).hom ≫
      (V'.first (p₁ p)).map ((U'.first (n₁ n)).map (μₗ JM.toFunctor A m)) := by
  let := v'.leftLinear (p₁ p)
  dsimp only [lhsIso, Iso.trans_hom, Functor.mapIso_hom]
  erw [b.first_assoc, b.left_assoc, ← (V'.first (p₁ p)).map_comp,
    ← (V'.first (p₁ p)).map_comp, a.left, MonoidalLeftAction.actionHomRight_comp,
    Category.assoc, μₗ_naturality_right_assoc (V'.first (p₁ p)), Functor.map_comp, Functor.map_comp]
  rfl

@[reassoc] theorem rhs_left (A : C) (m : M) (n : N) (p : P) :
    μₗ F A (rhs m n p) ≫ (F).map (s.leftIso A m (np n p)).hom ≫ (r (A ⊙ₗ m) n p).hom =
    A ⊴ₗ (r m n p).hom ≫ (s'.leftIso A (m₁ m) (np' n p)).hom ≫
      (S'.first (np' n p)).map (μₗ JM.toFunctor A m) := by
  dsimp only [rhsIso, Iso.trans_hom, Functor.mapIso_hom]
  erw [d.left_assoc, MonoidalLeftAction.actionHomRight_comp, Category.assoc,
    reassoc_of% s'.left_naturality, S'.map_exchange]
  rfl

@[reassoc] theorem lhs_right (A : K) (m : M) (n : N) (p : P) :
    μₗ F (mop A) (lhs m n p) ≫ (F).map (v.rightIso (mn m n) p A).hom ≫ (l m n (p ⊙ᵣ A)).hom =
    (l m n p).hom ⊵ᵣ A ≫ (v'.rightIso (mn' m n) (p₁ p) A).hom ≫
      (V'.second (mn' m n)).map (μₗ JP.toFunctor (mop A) p) := by
  dsimp only [lhsIso, Iso.trans_hom, Functor.mapIso_hom]
  erw [b.right_assoc, MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    reassoc_of% v'.right_naturality, V'.map_exchange]
  rfl

@[reassoc] theorem rhs_right (A : K) (m : M) (n : N) (p : P) :
    μₗ F (mop A) (rhs m n p) ≫ (F).map (s.rightIso m (np n p) A).hom ≫
      (F).map ((S.second m).map (w.rightIso n p A).hom) ≫ (r m n (p ⊙ᵣ A)).hom =
    (r m n p).hom ⊵ᵣ A ≫ (s'.rightIso (m₁ m) (np' n p) A).hom ≫
      (S'.second (m₁ m)).map (w'.rightIso (n₁ n) (p₁ p) A).hom ≫
      (S'.second (m₁ m)).map ((W'.second (n₁ n)).map (μₗ JP.toFunctor (mop A) p)) := by
  let := s'.rightLinear (m₁ m)
  dsimp only [rhsIso, Iso.trans_hom, Functor.mapIso_hom]
  erw [d.second_assoc, d.right_assoc, ← (S'.second (m₁ m)).map_comp,
    ← (S'.second (m₁ m)).map_comp, c.right, MonoidalRightAction.comp_actionHomLeft,
    Category.assoc, Functor.LaxRightLinear.μᵣ_naturality_left_assoc (S'.second (m₁ m)),
    Functor.map_comp, Functor.map_comp]
  rfl

end CatLib.BalancedBifunctor.PairChange
