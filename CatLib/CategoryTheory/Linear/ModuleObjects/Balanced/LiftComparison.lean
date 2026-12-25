/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:10:31 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.ExtensionLift
public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Exact
public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.Action
public import Mathlib.CategoryTheory.Monoidal.Functor


/-! # Comparison of a balanced product with its image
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

  {D : Type*} [Category* D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [HasFiniteBiproducts D] [HasCokernels D]

open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open CategoryTheory.Functor.Monoidal
variable (F : C ⥤ D) [F.Additive] [F.Linear k] [F.Monoidal]
local notation "L" => CategoryTheory.Functor.obj (lift k K F)
variable (X Y : ModuleObjects k K C)

def compare : (tensor (L X) (L Y)).obj ⟶ F.obj (product X Y) :=
  desc (M := L X) (N := L Y) (μ F X.obj Y.obj ≫ F.map (q X Y)) (by
    intro a
    change F.map (X.ρ a).asHom ▷ F.obj Y.obj ≫ _ =
      F.obj X.obj ◁ F.map (Y.ρ a).asHom ≫ _
    rw [μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp, ← F.map_comp, balance])

@[reassoc] theorem q_compare :
    q (L X) (L Y) ≫ compare F X Y = μ F X.obj Y.obj ≫ F.map (q X Y) := by
  rw [compare, q_desc]

@[reassoc] theorem compare_comm (a : K) :
    ((tensor (L X) (L Y)).ρ a).asHom ≫ compare F X Y =
    compare F X Y ≫ ((L (tensor X Y)).ρ a).asHom := by
  apply (cancel_epi (q (L X) (L Y))).mp
  rw [q_action_assoc, q_compare, q_compare_assoc, lift_ρ, lift_ρ]
  erw [μ_natural_left_assoc, ← F.map_comp, ← F.map_comp, q_action]

variable [PreservesFiniteColimits F]

def compareInv : F.obj (product X Y) ⟶ (tensor (L X) (L Y)).obj :=
  descMap F (M := X) (N := Y) (δ F X.obj Y.obj ≫ q (L X) (L Y)) (by
    intro a
    rw [← δ_natural_left_assoc, ← δ_natural_right_assoc]
    exact congrArg (δ F X.obj Y.obj ≫ ·) (balance (L X) (L Y) a))

@[reassoc] theorem q_compareInv :
    F.map (q X Y) ≫ compareInv F X Y = δ F X.obj Y.obj ≫ q (L X) (L Y) := by
  rw [compareInv, q_descMap]

def comparison : (tensor (L X) (L Y)).obj ≅ F.obj (product X Y) where
  hom := compare F X Y
  inv := compareInv F X Y
  hom_inv_id := by
    apply (cancel_epi (q (L X) (L Y))).mp
    rw [q_compare_assoc, q_compareInv, μ_δ_assoc, comp_id]
  inv_hom_id := by
    apply (cancel_epi (F.map (q X Y))).mp
    rw [q_compareInv_assoc, q_compare, δ_μ_assoc, comp_id]

end CatLib.ModuleObjects.Balanced
