/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:06:26 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.Equivalence
public import CatLib.TensorCategory.Module.RelativeDeligneTarget
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The relative Deligne product of two left module categories

FGS Remark 3.7. Transport the representing property for iterated
modules along the comparison with the braided tensor product algebra.
The exterior functor remains the one of equation (28).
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
local notation "T" => leftActionMonad C (A ⊗ B)
local notation "S" => leftActionMonad C B
local notation "R" => leftActionMonad (LeftActionModules C B) A
local notation "j" => Adjunction.comp (Monad.adj S) (Monad.adj R)
attribute [local instance] rightAction

variable (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]

/-- Universality for balanced right exact bilinear functors and transformations. -/
def balanced : RelativeDeligneTensorProduct (C := C) (M := LeftActionModules C A)
    (N := LeftActionModules C B) (P := LeftActionModules C (A ⊗ B)) k :=
  (relativeDeligne k).ofTargetEquivalence (pair A B)

universe v u

theorem balanced_product : (balanced.{_,_,_,v,u} A B k).tensor.obj.toFunctor = product A B := rfl

end LeftActionModules.Braided

end CatLib
