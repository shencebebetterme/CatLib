/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:36:01 +08:00
-/
module

public import CatLib.TensorCategory.Module.TriplePull
public import CatLib.TensorCategory.Module.IteratedPairActions
public import CatLib.TensorCategory.Module.IteratedPairBalances
public import CatLib.TensorCategory.Module.ReassociationContractions

/-! # Coherence of the pulled triple comparison

To check each square it suffices to apply the faithful output functor.
The two outer squares then use the lineators of the input functors.
The two interior squares use contractions against their inverse and
forward lineators.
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

local notation "β" => a.pull b c d ff α
local notation "β₀" m:max n:max p:max => NatTrans.app (Iso.hom (a.pull b c d ff α)) (m,n,p)

/-- A compatible reassociation pulls back through fully faithful changes
of the output and arbitrary bimodule changes of the inputs. -/
theorem pull_compatible (h : IsReassociation u' v' w' s' α) :
    IsReassociation u v w s (β) := by
  constructor
  · intro A m n p
    apply ff.map_injective
    apply (cancel_mono (r (A ⊙ₗ m) n p).hom).mp
    apply (cancel_epi (μₗ F A (lhs m n p))).mp
    simp only [JX.toFunctor.map_comp, Category.assoc]
    erw [a.pull_comm, a.lhs_left_assoc, h.left_map, ← μₗ_naturality_right_assoc JX.toFunctor A
      (β₀ m n p), c.rhs_left, ← MonoidalLeftAction.actionHomRight_comp_assoc,
      ← MonoidalLeftAction.actionHomRight_comp_assoc, a.pull_comm]
    rfl
  · intro A m n p
    apply ff.map_injective
    apply (cancel_mono (r m n (p ⊙ᵣ A)).hom).mp
    apply (cancel_epi (μₗ F (mop A) (lhs m n p))).mp
    simp only [JX.toFunctor.map_comp, Category.assoc]
    erw [a.pull_comm, a.lhs_right_assoc, h.right_map, ← μₗ_naturality_right_assoc JX.toFunctor
      (mop A) (β₀ m n p), c.rhs_right, ← MonoidalRightAction.comp_actionHomLeft_assoc,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, a.pull_comm]
    rfl
  · intro A m n p
    apply ff.map_injective
    apply (cancel_mono (r m (A ⊙ₗ n) p).hom).mp
    simp only [JX.toFunctor.map_comp, Category.assoc]
    erw [a.pull_comm, a.lhs_balance₁_assoc, h.contract₁, c.rhs_balance₁, a.pull_comm_assoc]
  · intro A m n p
    apply ff.map_injective
    apply (cancel_mono (r m n (A ⊙ₗ p)).hom).mp
    simp only [JX.toFunctor.map_comp, Category.assoc]
    erw [a.pull_comm, a.lhs_balance₂_assoc, h.contract₂, c.rhs_balance₂, a.pull_comm_assoc]

end CatLib.BalancedBifunctor.PairChange
