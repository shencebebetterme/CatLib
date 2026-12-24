/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:54:26 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.RelativeExt
public import CatLib.CategoryTheory.Homological.Relative.SemisimpleTarget
public import CatLib.CategoryTheory.Homological.Relative.TensorResolution
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Reduction to ordinary Ext and to a unit internal Hom
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction MonoidalRightAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C N : Type*} [Category* C] [Category* N] [MonoidalCategory C]
  [MonoidalLeftAction C N]
namespace LeftActionModules
attribute [local instance] rightAction
variable {A : C} [MonObj A] {m n : N} {H : C}
  {L L' K K' : LeftActionModules C A}
variable (k : Type*) [Field k] [Abelian C] [Abelian N] [Linear k C] [Linear k N]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [(actionLeft N A).Additive] [(actionLeft N A).Linear k] [PreservesFiniteColimits (actionLeft N A)]
  [(actionRight C m).Linear k] [PreservesFiniteLimits (actionRight C m)]
  [PreservesFiniteColimits (actionRight C m)]
attribute [local instance] exterior_preservesLimits exterior_preservesColimits
variable (h : ModuleInternalHom C m n H) (L K : LeftActionModules C A) (i : ℕ)
open Bar

universe w

/-- FGS Corollary 3.12(1). -/
def exteriorOrdinary [HasExt.{w} (LeftActionModules C A)]
    (ss : ∀ V : C, IsFiniteSemisimple V) :
    relativeExt (leftActionMonad N A).adj ((exteriorAt A m).obj L) k ((exteriorAt A n).obj K) i ≃ₗ[k]
      Abelian.Ext.{w} L (K ⊙ᵣ H) i :=
  (exteriorExtEquiv k h L K i).trans
    (ordinaryExtEquiv (leftActionMonad C A).adj k L (K ⊙ᵣ H) i ss)

/-- The unit internal Hom case of FGS Corollary 3.12(2). -/
def exteriorUnit (u : ModuleInternalHom C m m (𝟙_ C)) :
    relativeExt (leftActionMonad N A).adj ((exteriorAt A m).obj L) k ((exteriorAt A m).obj K) i ≃ₗ[k]
      relativeExt (leftActionMonad C A).adj L k K i :=
  (exteriorExtEquiv k u L K i).trans
    ((augmented (leftActionMonad C A).adj.counit L).targetTransfer k (K ⊙ᵣ 𝟙_ C) i (ρᵣ[C] K))

end LeftActionModules

end CatLib
