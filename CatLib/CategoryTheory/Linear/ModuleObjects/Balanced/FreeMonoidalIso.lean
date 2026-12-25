/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 12:12:32 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.ModuleObjects.Balanced.LiftMonoidal
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation


/-! # The comparison on free objects is a monoidal natural isomorphism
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
variable [PreservesFiniteColimits F]
variable (k K)

theorem freeIso_tensor (X Y : C) :
    ((freeIso k K F X).hom ⊗ₘ (freeIso k K F Y).hom) ≫
      μ (lift k K F) (free X) (free Y) ≫ (lift k K F).map (μ (extension k K C) X Y) =
    μ (extension k K D) (F.obj X) (F.obj Y) ≫ (extension k K D).map (μ F X Y) ≫
      (freeIso k K F (X ⊗ Y)).hom := by
  apply (cancel_epi (δ (extension k K D) (F.obj X) (F.obj Y))).mp
  rw [δ_μ_assoc]
  apply free_ext
  simp only [hom_comp, lift_map, extension_δ_assoc, gen_map_assoc, gen_freeIso]
  erw [q_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, gen_freeIso, gen_freeIso,
    lift_μ_assoc, μ_natural_assoc, ← F.map_comp, ← F.map_comp, extension_μ]

scoped instance comparisonMonoidal : (freeComparison k K F).hom.IsMonoidal where
  unit := by
    rw [comp_ε, comp_ε, extension_ε, extension_ε, CategoryTheory.Functor.map_id, comp_id,
      id_comp]
    rfl
  tensor X Y := by
    rw [comp_μ, comp_μ, assoc]
    exact (freeIso_tensor k K F X Y).symm

end CatLib.ModuleObjects.Balanced
