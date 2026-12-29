/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:54:04 +08:00
-/
import CatLib.Classification.RankFive.QuarticFourier

/-! # Quartic conjugates of formal codegrees -/

open CatLib CategoryTheory CatLib.IntrinsicSphericalization
open CatLib.CharacterProjector CatLib.Frobenius.Tower.OrbitDegree

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

example (τ : ℂ ≃+* ℂ) :
    dualCodegree (τ.toRingHom.comp (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))) =
    τ (fusionGlobalFPDim (C := C) ℂ : ℂ) := by
  rw [dualCodegree_comp,fp_codegree]
  rfl

local notation "D" => (fusionGlobalFPDim (C := C) ℂ : ℂ)

/-- A single sufficiently separated pair already rules out a four-cycle. -/
example (σ : ℂ ≃ₐ[ℚ] ℂ) (deg : Module.finrank ℚ (dimensionField C) = 4)
    (gap : (2:ℝ)/15 < ((D⁻¹).re - (σ (σ D⁻¹)).re)^2) : False := by
  have moved : σ (σ D⁻¹) ≠ D⁻¹ := by
    intro h
    rw [h] at gap
    norm_num at gap
  have bound := RankFive.quartic_fourier_bound σ deg moved
  have h := le_trans (le_add_of_nonneg_right (sq_nonneg _)) bound
  simpa [pow_two,AlgEquiv.mul_apply] using (not_lt_of_ge h) gap

#print axioms CatLib.IntrinsicSphericalization.ordinary_quartic_conductor_bound
#print axioms CatLib.IntrinsicSphericalization.quartic_codegree_fourier_bound
#print axioms CatLib.RankFive.quartic_fourier_bound
