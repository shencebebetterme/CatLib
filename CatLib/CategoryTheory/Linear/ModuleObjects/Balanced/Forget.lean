/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:07:13 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Linear
public import Mathlib.CategoryTheory.Monoidal.Functor


/-! # The forgetful functor is lax monoidal
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Balanced
open CategoryTheory Category Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

open CategoryTheory.Functor.LaxMonoidal

scoped instance forgetLax : (forget k K C).LaxMonoidal where
  ε := gen k K (𝟙_ C)
  μ := q
  μ_natural_left := fun f X => (q_whiskerRight X f).symm
  μ_natural_right := fun X f => (q_whiskerLeft X f).symm
  associativity := fun X Y Z => q_associator X Y Z
  left_unitality X := (q_leftUnitor X).symm
  right_unitality X := (q_rightUnitor X).symm

theorem forget_μ (X Y : ModuleObjects k K C) : μ (forget k K C) X Y = q X Y := rfl

theorem forget_ε : ε (forget k K C) = gen k K (𝟙_ C) := rfl

end CatLib.ModuleObjects.Balanced
