/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:35:29 +08:00
-/
module

public import CatLib.TensorCategory.Module.IteratedPairChange

/-! # Pulling back a trilinear comparison

A fully faithful functor on the output lets us pull an isomorphism
of the two triple products back through a family of comparison maps.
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

variable (ff : JX.toFunctor.FullyFaithful) (α : U'.tripleLeft V' ≅ W'.tripleRight S')

/-- Pull the specified reassociation back at one triple of inputs. -/
def pullApp (m : M) (n : N) (p : P) : lhs m n p ≅ rhs m n p :=
  ff.preimageIso ((l m n p) ≪≫ α.app (m₁ m,n₁ n,p₁ p) ≪≫ (r m n p).symm)

local notation "z" m:max n:max p:max => a.pullApp b c d ff α m n p

@[reassoc] theorem pullApp_comm (m : M) (n : N) (p : P) :
    (F).map (z m n p).hom ≫ (r m n p).hom =
      (l m n p).hom ≫ α.hom.app (m₁ m,n₁ n,p₁ p) := by
  simp only [pullApp, Functor.FullyFaithful.preimageIso_hom, ff.map_preimage, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.app_hom]

/-- The pullback is natural simultaneously in all three inputs. -/
def pull : U.tripleLeft V ≅ W.tripleRight S :=
  NatIso.ofComponents (fun i => z i.1 i.2.1 i.2.2) (by
    rintro ⟨m,n,p⟩ ⟨x,y,o⟩ f
    have e := α.hom.naturality
      (JM.toFunctor.map f.1 ×ₘ JN.toFunctor.map f.2.1 ×ₘ JP.toFunctor.map f.2.2)
    apply ff.map_injective
    apply (cancel_mono (r x y o).hom).mp
    change (F).map (V.toFunctor.map (U.toFunctor.map (f.1 ×ₘ f.2.1) ×ₘ f.2.2) ≫ (z x y o).hom) ≫ _ =
      (F).map ((z m n p).hom ≫ S.toFunctor.map (f.1 ×ₘ W.toFunctor.map (f.2.1 ×ₘ f.2.2))) ≫ _
    erw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, pullApp_comm,
      lhs_naturality_assoc, rhs_naturality, pullApp_comm_assoc, e]
    rfl)

@[reassoc] theorem pull_comm (m : M) (n : N) (p : P) :
    (F).map ((a.pull b c d ff α).hom.app (m,n,p)) ≫ (r m n p).hom =
      (l m n p).hom ≫ α.hom.app (m₁ m,n₁ n,p₁ p) :=
  a.pullApp_comm b c d ff α m n p

end CatLib.BalancedBifunctor.PairChange
