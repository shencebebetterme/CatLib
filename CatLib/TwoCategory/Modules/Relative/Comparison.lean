/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:42:29 +08:00
-/
module

public import CatLib.TwoCategory.Modules.Relative.Basic
public import CatLib.TensorCategory.Module.BimoduleProductComparison
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-! # Comparing two bimodule product realizations

The linear equivalence between arbitrary models of the same relative
Deligne product preserves both outer actions. On bundled finite semisimple
bimodules this gives an equivalence in the bicategory.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
universe u v

namespace BimoduleTensorProduct
variable {k : Type*} [Field k] {C D E M N : Type*} {X Y : Type u}
    [Category* C] [Category* D] [Category* E]
    [Category* M] [Category* N] [Category.{v} X] [Category.{v} Y]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    [MonoidalLeftAction C M] [MonoidalRightAction D M]
    [MonoidalLeftAction D N] [MonoidalRightAction E N]
    [MonoidalLeftAction C X] [MonoidalRightAction E X]
    [MonoidalLeftAction C Y] [MonoidalRightAction E Y]
    [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E X] [BimoduleCategory C E Y]
    [Abelian M] [Abelian N] [Abelian X] [Abelian Y]
    [Linear k M] [Linear k N] [Linear k X] [Linear k Y]
    (T : BimoduleTensorProduct.{v,u} k C D E M N X)
    (U : BimoduleTensorProduct.{v,u} k C D E M N Y)
    (leftX : ∀ A : C, rightExactLinear k X X (MonoidalLeftAction.actionLeft X A))
    (rightX : ∀ B : E, rightExactLinear k X X (MonoidalRightAction.actionRight X B))
    (leftY : ∀ A : C, rightExactLinear k Y Y (MonoidalLeftAction.actionLeft Y A))
    (rightY : ∀ B : E, rightExactLinear k Y Y (MonoidalRightAction.actionRight Y B))

local notation "A₀" => T.toRelativeDeligneTensorProduct
local notation "A₁" => U.toRelativeDeligneTensorProduct

/-- Upgrade the universal comparison of the underlying categories to a
bimodule equivalence without changing the comparison functor. -/
def comparisonEquivalence : BimoduleCategoryEquivalence C E X Y := by
  let a := T.liftLineators U.outer ((A₀).comparison (A₁)).functor
    ((A₀).comparisonTensorIso (A₁)) ((A₀).lift U.tensor).property leftX rightX leftY rightY
  let : a.functor.toFunctor.IsEquivalence := ((A₀).comparison (A₁)).isEquivalence_functor
  exact a.functor.asEquivalence

/-- The canonical comparison on the pure pairs intertwines both outer lineators. -/
theorem comparisonEquivalence_linear :
    BalancedBifunctor.IsLinearIso
      (T.outer.postcompose (T.comparisonEquivalence U leftX rightX leftY rightY).functor)
      U.outer ((A₀).comparisonTensorIso (A₁)) := by
  let a := T.liftLineators U.outer ((A₀).comparison (A₁)).functor
    ((A₀).comparisonTensorIso (A₁)) ((A₀).lift U.tensor).property leftX rightX leftY rightY
  exact ⟨fun A m n => (Category.assoc _ _ _).trans (a.left A m n),
    fun B m n => (Category.assoc _ _ _).trans (a.right B m n)⟩

end BimoduleTensorProduct

namespace FiniteSemisimpleBimoduleCategory
variable {k : Type*} [Field k] {C D : Type*} [Category.{v} C] [Category.{v} D]
    [FusionCategory k C] [FusionCategory k D] {M N : FiniteSemisimpleBimoduleCategory.{u,v} k C D}

/-- A bimodule equivalence of finite semisimple categories is an equivalence
in their bicategory, with the same two functors. -/
def ofBimoduleEquivalence (e : BimoduleCategoryEquivalence C D M.carrier N.carrier) :
    Bicategory.Equivalence M N := by
  let : e.functor.toFunctor.IsEquivalence := e.toEquivalence.isEquivalence_functor
  let : e.inverse.toFunctor.IsEquivalence := e.toEquivalence.isEquivalence_inverse
  let F : M ⟶ N := ⟨e.functor, inferInstanceAs (PreservesFiniteColimits e.functor.toFunctor),
    M.functor_linear N e.functor⟩
  let G : N ⟶ M := ⟨e.inverse, inferInstanceAs (PreservesFiniteColimits e.inverse.toFunctor),
    N.functor_linear M e.inverse⟩
  exact Bicategory.Equivalence.mkOfAdjointifyCounit (f := F) (g := G)
    (ObjectProperty.isoMk _ e.unitIso) (ObjectProperty.isoMk _ e.counitIso)

end FiniteSemisimpleBimoduleCategory
end CatLib
