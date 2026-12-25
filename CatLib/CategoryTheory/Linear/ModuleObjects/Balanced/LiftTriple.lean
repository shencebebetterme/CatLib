/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:11:37 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.LiftIso


/-! # Compatibility of the induced tensorator with reassociation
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
variable (X Y Z : ModuleObjects k K C)

@[reassoc] theorem lift_leftTriple :
    l (L X) (L Y) (L Z) ≫ hom ((liftTensor F X Y).hom ▷ L Z) ≫
      hom (liftTensor F (X ⊗ Y) Z).hom =
    μ F X.obj Y.obj ▷ F.obj Z.obj ≫ μ F (X.obj ⊗ Y.obj) Z.obj ≫ F.map (l X Y Z) := by
  rw [l, assoc, q_whiskerRight_assoc, ← comp_whiskerRight_assoc, q_liftTensor,
    comp_whiskerRight_assoc, q_liftTensor]
  erw [μ_natural_left_assoc, ← F.map_comp, l]
  rfl

@[reassoc] theorem lift_rightTriple :
    r (L X) (L Y) (L Z) ≫ hom (L X ◁ (liftTensor F Y Z).hom) ≫
      hom (liftTensor F X (Y ⊗ Z)).hom =
    F.obj X.obj ◁ μ F Y.obj Z.obj ≫ μ F X.obj (Y.obj ⊗ Z.obj) ≫ F.map (r X Y Z) := by
  rw [r, assoc, q_whiskerLeft_assoc, ← whiskerLeft_comp_assoc, q_liftTensor,
    whiskerLeft_comp_assoc, q_liftTensor]
  erw [μ_natural_right_assoc, ← F.map_comp, r]
  rfl

theorem lift_assoc :
    (liftTensor F X Y).hom ▷ L Z ≫ (liftTensor F (X ⊗ Y) Z).hom ≫ (G).map (α_ X Y Z).hom =
    (α_ (L X) (L Y) (L Z)).hom ≫ L X ◁ (liftTensor F Y Z).hom ≫
      (liftTensor F X (Y ⊗ Z)).hom := by
  apply ext
  apply (cancel_epi (l (L X) (L Y) (L Z))).mp
  simp only [hom_comp, lift_map]
  change _ = _ ≫ hom (associativity (L X) (L Y) (L Z)).hom ≫ _ ≫ _
  rw [lift_leftTriple_assoc, l_assoc_assoc, lift_rightTriple]
  erw [← F.map_comp, l_assoc, F.map_comp, CategoryTheory.Functor.LaxMonoidal.associativity_assoc]
  rfl

end CatLib.ModuleObjects.Balanced
