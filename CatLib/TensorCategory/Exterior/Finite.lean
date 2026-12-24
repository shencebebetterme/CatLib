/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:07:00 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.BraidedExt
public import CatLib.CategoryTheory.Abelian.FiniteRightAdjoint
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Internal Homs in the finite case of the braided Ext formula

The functor acting on a fixed left module preserves finite colimits.
A finite abelian source and local finiteness of the target therefore
supply the internal Hom in Proposition 3.10.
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
variable (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]
  {W W' : LeftActionModules C B} {H : C} (h : ModuleInternalHom C W W' H)
  (L K : LeftActionModules C A) (i : ℕ)
open Bar

variable [FiniteAbelianCategory k C]

include k in
theorem internalHom_exists (W W' : LeftActionModules C B) :
    ∃ T : C, Nonempty (ModuleInternalHom C W W' T) := by
  let : LocallyFinite k (LeftActionModules C B) :=
    MonadAlgebras.locallyFinite k (leftActionMonad C B)
  exact FiniteRightAdjoint.representable k (actionRight C W) W'

/-- The finite form of Proposition 3.10 requires no representability input. -/
def productExtFinite :
    relativeExt (adjunction A B) ((product A B).obj (L,W)) k ((product A B).obj (K,W')) i ≃ₗ[k]
      relativeExt (leftActionMonad C A).adj L k
        (K ⊙ᵣ (internalHom_exists B k W W').choose) i :=
  productExt A B k (internalHom_exists B k W W').choose_spec.some L K i

end LeftActionModules.Braided

end CatLib
