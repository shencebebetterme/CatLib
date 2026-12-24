/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:10:46 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.ExtUnits
public import CatLib.TensorCategory.Exterior.Finite
public import CatLib.TensorCategory.Module.FusionInternalHom
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Splitting off the second factor in the relative Ext formula

When the internal Hom is a finite sum of units, the comparison
with ordinary Ext tensors it with the space of module morphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open BraidedCategory MonObj
namespace LeftActionModules.Braided
variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  {A B : C} [MonObj A] [MonObj B] {M N : LeftActionModules C B} {X Y Z : C}
variable [Abelian C] [MonoidalPreadditive C] [RigidCategory C]
variable (A B)
attribute [local instance] rightAction
universe w
variable (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]
  [HasExt.{w} (LeftActionModules C A)]
  (L K : LeftActionModules C A) (i : ℕ)
open Abelian
open scoped TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts

variable {W W' : LeftActionModules C B} {H : C}
open Bar

/-- The tensor product form of FGS Proposition 3.10. -/
def tensorFormula (h : ModuleInternalHom C W W' H)
    (ss : ∀ V : C, IsFiniteSemisimple V)
    (s : Function.Surjective (algebraMap k (End (𝟙_ C)))) (t : IsSumOfTensorUnits H) :
    relativeExt (adjunction A B) ((product A B).obj (L,W)) k ((product A B).obj (K,W')) i ≃ₗ[k]
      Ext.{w} L K i ⊗[k] (W ⟶ W') :=
  ((productOrdinary A B k h L K i ss).trans (extUnits A k L K i s t)).trans
    (TensorProduct.congr (LinearEquiv.refl _ _)
      ((h.actingHomLinearEquiv k (𝟙_ C)).trans (Linear.homCongr k (λₗ[C] W) (Iso.refl W'))))

end LeftActionModules.Braided

end CatLib
