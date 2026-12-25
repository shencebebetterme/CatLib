/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:11:57 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.LiftIso


/-! # Compatibility of the induced tensorator with both unit constraints
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleObjects.Balanced
open CategoryTheory Category Limits MonoidalCategory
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
  {D : Type*} [Category* D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [HasFiniteBiproducts D] [HasCokernels D]
  [∀ X : D, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : D, PreservesFiniteColimits (tensorRight X)]

open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open CategoryTheory.Functor.Monoidal
variable (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal]
local notation "G" => lift k K F
local notation "L" => CategoryTheory.Functor.obj (lift k K F)
variable [PreservesFiniteColimits F]
variable (X : ModuleObjects k K C)

theorem lift_left :
    (λ_ (L X)).hom = (liftUnit k K F).hom ▷ L X ≫
      (liftTensor F (𝟙_ _) X).hom ≫ (G).map (λ_ X).hom := by
  apply ext
  apply (cancel_epi (leftGen (𝟙_ D) (L X))).mp
  rw [hom_comp, hom_comp, lift_map]
  change _ ≫ hom (leftUnit (L X)).hom = _
  rw [leftGen_unit, leftGen, assoc]
  erw [q_whiskerRight_assoc, q_liftTensor_assoc, ← comp_whiskerRight_assoc,
    gen_liftUnit, comp_whiskerRight_assoc, μ_natural_left_assoc,
    ← F.map_comp, ← F.map_comp, q_leftUnitor, ← CategoryTheory.Functor.LaxMonoidal.left_unitality]
  rfl

theorem lift_right :
    (ρ_ (L X)).hom = L X ◁ (liftUnit k K F).hom ≫
      (liftTensor F X (𝟙_ _)).hom ≫ (G).map (ρ_ X).hom := by
  apply ext
  apply (cancel_epi (rightGen (L X) (𝟙_ D))).mp
  rw [hom_comp, hom_comp, lift_map]
  change _ ≫ hom (rightUnit (L X)).hom = _
  rw [rightGen_unit, rightGen, assoc]
  erw [q_whiskerLeft_assoc, q_liftTensor_assoc, ← whiskerLeft_comp_assoc,
    gen_liftUnit, whiskerLeft_comp_assoc, μ_natural_right_assoc,
    ← F.map_comp, ← F.map_comp, q_rightUnitor, ← CategoryTheory.Functor.LaxMonoidal.right_unitality]
  rfl

end CatLib.ModuleObjects.Balanced
