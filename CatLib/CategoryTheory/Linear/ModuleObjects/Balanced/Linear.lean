/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:07:04 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Monoidal


/-! # Linearity of the balanced tensor product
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

scoped instance preadditive : MonoidalPreadditive (ModuleObjects k K C) where
  whiskerLeft_zero := by
    intro X Y Z
    apply hom_ext
    rw [q_whiskerLeft, hom_zero, hom_zero, MonoidalPreadditive.whiskerLeft_zero,
      zero_comp, comp_zero]
  zero_whiskerRight := by
    intro X Y Z
    apply hom_ext
    rw [q_whiskerRight, hom_zero, hom_zero, MonoidalPreadditive.zero_whiskerRight,
      zero_comp, comp_zero]
  whiskerLeft_add := by
    intro X Y Z f g
    apply hom_ext
    rw [q_whiskerLeft, hom_add, hom_add, Preadditive.comp_add,
      MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, q_whiskerLeft, q_whiskerLeft]
  add_whiskerRight := by
    intro X Y Z f g
    apply hom_ext
    rw [q_whiskerRight, hom_add, hom_add, Preadditive.comp_add,
      MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, q_whiskerRight, q_whiskerRight]

scoped instance linear : MonoidalLinear k (ModuleObjects k K C) where
  whiskerLeft_smul := by
    intro X Y Z a f
    apply hom_ext
    rw [q_whiskerLeft, hom_smul, hom_smul, Linear.comp_smul, MonoidalLinear.whiskerLeft_smul,
      Linear.smul_comp, q_whiskerLeft]
  smul_whiskerRight := by
    intro a Y Z f X
    apply hom_ext
    rw [q_whiskerRight, hom_smul, hom_smul, Linear.comp_smul, MonoidalLinear.smul_whiskerRight,
      Linear.smul_comp, q_whiskerRight]

end CatLib.ModuleObjects.Balanced
