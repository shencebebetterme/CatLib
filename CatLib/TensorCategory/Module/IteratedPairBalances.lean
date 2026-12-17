/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:34:36 +08:00
-/
module

public import CatLib.TensorCategory.Module.IteratedPairChange

/-! # Inner balancings on the changed triple product

Moving a middle action through a change of pairings produces the
contraction with the inverse and forward lineators on the two inputs.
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

@[reassoc] theorem lhs_balance₁ (A : D) (m : M) (n : N) (p : P) :
    (F).map ((V.first p).map (U.balance m A n).hom) ≫ (l m (A ⊙ₗ n) p).hom =
      (l (m ⊙ᵣ A) n p).hom ≫ (V'.first (p₁ p)).map
        (U'.contract A (δₗ JM.toFunctor (mop A) m) (μₗ JN.toFunctor A n)) := by
  dsimp only [lhsIso, Iso.trans_hom, Functor.mapIso_hom]
  erw [b.first_assoc, ← (V'.first (p₁ p)).map_comp, a.balance,
    (V'.first (p₁ p)).map_comp, Category.assoc]

@[reassoc] theorem rhs_balance₁ (A : D) (m : M) (n : N) (p : P) :
    (F).map (S.balance m A (np n p)).hom ≫
      (F).map ((S.second m).map (w.leftIso A n p).hom) ≫ (r m (A ⊙ₗ n) p).hom =
    (r (m ⊙ᵣ A) n p).hom ≫ S'.contract A (δₗ JM.toFunctor (mop A) m)
      ((w'.leftIso A (n₁ n) (p₁ p)).hom ≫ (W'.first (p₁ p)).map (μₗ JN.toFunctor A n)) := by
  dsimp only [rhsIso, Iso.trans_hom, Functor.mapIso_hom]
  erw [d.second_assoc, d.balance_assoc, ← (S'.second (m₁ m)).map_comp, S'.contract_second,
    c.left, Category.assoc, S'.second_contract]

@[reassoc] theorem rhs_balance₂ (A : E) (m : M) (n : N) (p : P) :
    (F).map ((S.second m).map (W.balance n A p).hom) ≫ (r m n (A ⊙ₗ p)).hom =
      (r m (n ⊙ᵣ A) p).hom ≫ (S'.second (m₁ m)).map
        (W'.contract A (δₗ JN.toFunctor (mop A) n) (μₗ JP.toFunctor A p)) := by
  dsimp only [rhsIso, Iso.trans_hom, Functor.mapIso_hom]
  erw [d.second_assoc, ← (S'.second (m₁ m)).map_comp, c.balance,
    (S'.second (m₁ m)).map_comp, Category.assoc]

/-- Inverting the two right lineators in the comparison square. -/
theorem right_inv (A : E) (m : M) (n : N) :
    JL.toFunctor.map (u.rightIso m n A).inv ≫ δₗ JL.toFunctor (mop A) (mn m n) ≫
      (a.app m n).hom ⊵ᵣ A =
    (a.app m (n ⊙ᵣ A)).hom ≫ (U'.second (m₁ m)).map (δₗ JN.toFunctor (mop A) n) ≫
      (u'.rightIso (m₁ m) (n₁ n) A).inv := by
  apply (cancel_epi (μₗ JL.toFunctor (mop A) (mn m n) ≫ JL.toFunctor.map (u.rightIso m n A).hom)).mp
  simp only [Category.assoc]
  erw [← JL.toFunctor.map_comp_assoc, Iso.hom_inv_id, JL.toFunctor.map_id, Category.id_comp,
    μₗ_comp_δₗ_assoc, a.right_assoc, ← (U'.second (m₁ m)).map_comp_assoc, μₗ_comp_δₗ,
    (U'.second (m₁ m)).map_id, Category.id_comp, Iso.hom_inv_id, Category.comp_id]

@[reassoc] theorem lhs_balance₂ (A : E) (m : M) (n : N) (p : P) :
    (F).map ((V.first p).map (u.rightIso m n A).inv) ≫
      (F).map (V.balance (mn m n) A p).hom ≫ (l m n (A ⊙ₗ p)).hom =
    (l m (n ⊙ᵣ A) p).hom ≫ V'.contract A
      ((U'.second (m₁ m)).map (δₗ JN.toFunctor (mop A) n) ≫ (u'.rightIso (m₁ m) (n₁ n) A).inv)
      (μₗ JP.toFunctor A p) := by
  dsimp only [lhsIso, Iso.trans_hom, Functor.mapIso_hom]
  erw [b.balance_assoc, b.first_assoc, V'.contract_first, V'.first_contract,
    a.right_inv, Category.assoc, V'.first_contract]

end CatLib.BalancedBifunctor.PairChange
