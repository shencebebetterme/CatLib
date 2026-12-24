/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 04:01:14 +08:00
-/
module

public import CatLib.TensorCategory.Exterior.ActionExact
public import CatLib.TensorCategory.ExactSequence.Monadicity
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Combining two compatible actions is an equivalence

For the composite forgetful functor, exactness and faithfulness
supply Beck monadicity. The comparison then lands in ordinary modules
for the braided tensor product using the explicit monad isomorphism.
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

instance pair_equivalence : (pair A B).IsEquivalence := by
  let := TensorFunctor.monadic (j)
  unfold pair
  infer_instance

/-- FGS Remark 3.7, the realization of iterated modules by braided
tensor product modules. -/
def equivalence : LeftActionModules (LeftActionModules C B) A ≌ LeftActionModules C (A ⊗ B) :=
  (pair A B).asEquivalence

instance pair_additive : (pair A B).Additive where
  map_add := Monad.Algebra.Hom.ext rfl

instance forget_additive : (forget A B).Additive where
  map_add := Monad.Algebra.Hom.ext rfl

instance forget_faithful : (forget A B).Faithful where
  map_injective h := by
    have e := congrArg Monad.Algebra.Hom.f h
    exact Monad.Algebra.Hom.ext e

instance forget_preservesLimits : PreservesFiniteLimits (forget A B) := by
  let U := (S).forget
  have : PreservesFiniteLimits (forget A B ⋙ U) :=
    inferInstanceAs (PreservesFiniteLimits (T).forget)
  exact preservesFiniteLimits_of_reflects_of_preserves _ U

instance forget_preservesColimits : PreservesFiniteColimits (forget A B) := by
  let U := (S).forget
  have : PreservesFiniteColimits (forget A B ⋙ U) :=
    inferInstanceAs (PreservesFiniteColimits (T).forget)
  exact preservesFiniteColimits_of_reflects_of_preserves _ U

variable (k : Type*) [Field k] [Linear k C] [MonoidalLinear k C]

instance pair_linear : (pair A B).Linear k where
  map_smul _ _ := Monad.Algebra.Hom.ext rfl

instance forget_linear : (forget A B).Linear k where
  map_smul _ _ := Monad.Algebra.Hom.ext rfl

end LeftActionModules.Braided

end CatLib
