/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 11:33:10 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FinitePi
public import CatLib.TensorCategory.Module.Pi

/-! # Finite products of linear module categories

The exactness of the action in the acting variable follows from the
joint limit and colimit criteria for the coordinate projections.
-/

@[expose] public section
namespace CategoryTheory.PiAbelian
open CatLib MonoidalCategory MonoidalLeftAction Limits

variable {C I : Type*} [Category* C] [MonoidalCategory C] [Abelian C]
    {M : I → Type*} [∀ i, Category (M i)] [∀ i, Abelian (M i)]
    [∀ i, MonoidalLeftAction C (M i)]
    (k : Type*) [Field k] [Linear k C] [∀ i, Linear k (M i)]
    [∀ i, LinearModuleCategory C (M i) k] [Finite I]

scoped instance linearModuleCategory : LinearModuleCategory C (∀ i, M i) k where
  additive_left X := inferInstanceAs (Functor.pi fun i => actionLeft (M i) X).Additive
  linear_left X := inferInstanceAs ((Functor.pi fun i => actionLeft (M i) X).Linear k)
  linear_right m := {
    map_smul := fun f r => funext fun i => (actionRight C (m i)).map_smul r f }
  leftExact_right m := inferInstanceAs
    (PreservesFiniteLimits (Functor.pi' fun i => actionRight C (m i)))
  rightExact_right m := inferInstanceAs
    (PreservesFiniteColimits (Functor.pi' fun i => actionRight C (m i)))

end CategoryTheory.PiAbelian
