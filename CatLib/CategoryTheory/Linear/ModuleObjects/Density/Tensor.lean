/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:20:04 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Density.Naturality
public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Monoidal


/-! # Scalars move across every balanced product
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Density
open CategoryTheory Category Limits MonoidalCategory CatLib.ModuleObjects.Balanced
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {k K : Type*} [CommRing k] [CommRing K] [Algebra k K]
  {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [HasFiniteBiproducts C] [HasCokernels C]
  [Module.Finite k K] [Module.Projective k K]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

variable (X Y : ModuleObjects k K C) (a : K)

theorem whiskerLeft_mul : X ◁ mul Y a = mul (X ⊗ Y) a := by
  apply Balanced.hom_ext
  rw [q_whiskerLeft, hom_mul, hom_mul, q_smul']

theorem mul_whiskerRight : mul X a ▷ Y = mul (X ⊗ Y) a := by
  apply Balanced.hom_ext
  rw [q_whiskerRight, hom_mul, hom_mul, q_smul]

scoped instance tensorLeftScalars : PreservesScalars (tensorLeft X) where
  map_mul M b := whiskerLeft_mul X M b

scoped instance tensorRightScalars : PreservesScalars (tensorRight X) where
  map_mul M b := mul_whiskerRight M X b

end CatLib.ModuleObjects.Density
