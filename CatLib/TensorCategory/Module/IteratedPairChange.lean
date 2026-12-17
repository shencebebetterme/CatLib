/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:33:09 +08:00
-/
module

public import CatLib.TensorCategory.Module.PairChange
public import CatLib.TensorCategory.Module.BalancedTriple

/-! # Changes of pairings on triple products

The two bracketings induce comparisons on triples. In each, first move
the outer product and then the inner one, applying the appropriate functor.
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

/-- Move the left-associated product through two comparison maps. -/
def lhsIso (m : M) (n : N) (p : P) :
    (F).obj (lhs m n p) ≅ V'.toFunctor.obj (mn' m n,p₁ p) :=
  b.app (mn m n) p ≪≫ (V'.first (p₁ p)).mapIso (a.app m n)

/-- Move the right-associated product through two comparison maps. -/
def rhsIso (m : M) (n : N) (p : P) :
    (F).obj (rhs m n p) ≅ S'.toFunctor.obj (m₁ m,np' n p) :=
  d.app m (np n p) ≪≫ (S'.second (m₁ m)).mapIso (c.app n p)

local notation "l" m:max n:max p:max => a.lhsIso b m n p
local notation "r" m:max n:max p:max => c.rhsIso d m n p

@[reassoc] theorem lhs_naturality {m x : M} {n y : N} {p z : P} (f : m ⟶ x) (g : n ⟶ y) (h : p ⟶ z) :
    (F).map (V.toFunctor.map (U.toFunctor.map (f ×ₘ g) ×ₘ h)) ≫ (l x y z).hom =
      (l m n p).hom ≫ V'.toFunctor.map
        (U'.toFunctor.map (JM.toFunctor.map f ×ₘ JN.toFunctor.map g) ×ₘ JP.toFunctor.map h) := by
  dsimp only [lhsIso, Iso.trans_hom, Functor.mapIso_hom]
  erw [b.naturality_assoc, Category.assoc]
  apply congrArg ((b.app _ _).hom ≫ ·)
  change _ ≫ V'.toFunctor.map ((a.app x y).hom ×ₘ 𝟙 _) =
    V'.toFunctor.map ((a.app m n).hom ×ₘ 𝟙 _) ≫ _
  rw [← V'.toFunctor.map_comp, ← V'.toFunctor.map_comp]
  exact congrArg V'.toFunctor.map (CategoryTheory.Prod.hom_ext (a.naturality f g) (by simp))

@[reassoc] theorem rhs_naturality {m x : M} {n y : N} {p z : P} (f : m ⟶ x) (g : n ⟶ y) (h : p ⟶ z) :
    (F).map (S.toFunctor.map (f ×ₘ W.toFunctor.map (g ×ₘ h))) ≫ (r x y z).hom =
      (r m n p).hom ≫ S'.toFunctor.map
        (JM.toFunctor.map f ×ₘ W'.toFunctor.map (JN.toFunctor.map g ×ₘ JP.toFunctor.map h)) := by
  dsimp only [rhsIso, Iso.trans_hom, Functor.mapIso_hom]
  erw [d.naturality_assoc, Category.assoc]
  apply congrArg ((d.app _ _).hom ≫ ·)
  change _ ≫ S'.toFunctor.map (𝟙 _ ×ₘ (c.app y z).hom) =
    S'.toFunctor.map (𝟙 _ ×ₘ (c.app n p).hom) ≫ _
  rw [← S'.toFunctor.map_comp, ← S'.toFunctor.map_comp]
  exact congrArg S'.toFunctor.map (CategoryTheory.Prod.hom_ext (by simp) (c.naturality g h))

end CatLib.BalancedBifunctor.PairChange
