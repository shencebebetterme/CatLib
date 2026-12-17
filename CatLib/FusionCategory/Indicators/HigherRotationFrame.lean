/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.HigherIndicatorUnitFamily
public import Mathlib.LinearAlgebra.Trace

/-! # Computing a rotation trace from a resolution of the unit summands -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory CategoryTheory.MonoidalCategory CatLib

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]

/-- Closing any endomorphism of the unit-to-object space against a finite
resolution computes its ordinary linear trace as an endomorphism of the unit. -/
theorem rotationTrace_frame {J : Type*} [Fintype J] {S : C}
    (a : J → (𝟙_ C ⟶ S)) (b : J → (S ⟶ 𝟙_ C))
    (frame : ∀ f : 𝟙_ C ⟶ S, ∑ j, (f ≫ b j) ≫ a j = f)
    (R : (𝟙_ C ⟶ S) →ₗ[ℂ] (𝟙_ C ⟶ S)) :
    ∑ j, R (a j) ≫ b j = LinearMap.trace ℂ _ R • 𝟙 (𝟙_ C) := by
  let U := 𝟙_ C
  let K := TensorCategory.unitEndEquiv (C := C) (k := ℂ)
  let coord (j : J) : (U ⟶ S) →ₗ[ℂ] ℂ :=
    K.symm.toLinearEquiv.toLinearMap.comp
      ((End.linearEquiv (X := U) (R := ℂ)).symm.toLinearMap.comp (Linear.rightComp ℂ U (b j)))
  have value (j : J) (v : U ⟶ S) : coord j v • 𝟙 U = v ≫ b j := by
    have eq := K.apply_symm_apply (End.of (v ≫ b j))
    change algebraMap ℂ (End U) (coord j v) = _ at eq
    simpa only [Algebra.algebraMap_eq_smul_one, End.smul_asHom, End.one_asHom] using congrArg End.asHom eq
  have resolution : R = ∑ j, (coord j).smulRight (R (a j)) := by
    ext f
    rw [← frame f, map_sum]
    change (∑ j, R ((f ≫ b j) ≫ a j)) = _
    conv_rhs => rw [frame f]
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [← value j f, Linear.smul_comp, Category.id_comp, map_smul]
  have scalar : LinearMap.trace ℂ _ R = ∑ j, coord j (R (a j)) := by
    conv_lhs => rw [resolution, map_sum]
    simp only [LinearMap.trace_smulRight]
  rw [scalar, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => (value j (R (a j))).symm

end CatLib
