/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:24:25 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.PerronWeight
public import CatLib.FusionCategory.Sphericalization.DimensionFieldLift
public import CatLib.FusionCategory.Frobenius.FPCodegree
public import CatLib.FusionCategory.Center.CharacterConstituents

/-! # Conjugates of the reciprocal Perron dimension -/

@[expose] public section
noncomputable section
namespace CatLib.IntrinsicSphericalization
open CategoryTheory CharacterProjector InducedUnit Frobenius.Tower.OrbitDegree Finset
open scoped Classical ComplexConjugate
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "G" => (dimensionField C ≃ₐ[ℚ] dimensionField C)
local notation "D" => (fusionGlobalFPDim (C := C) ℂ : ℂ)
local notation "d" => (Complex.ofRealHom.comp (fusionFPCharacter (C := C) ℂ))
local notation "σ" => dimensionFieldLift C
local notation "x" => perronReciprocal C

theorem perronReciprocal_orbit (g : G) : (g x : ℂ) = (σ g D)⁻¹ := by
  rw [← dimensionFieldLift_apply, perronReciprocal_val, map_inv₀]

theorem perronReciprocal_real (g : G) : (((g x : ℂ).re : ℝ) : ℂ) = (g x : ℂ) :=
  Complex.conj_eq_iff_re.mp (dimensionField_conjugates_real C (g x) 1)

theorem perronReciprocal_orbit_pos (g : G) : 0 < (g x : ℂ).re := by
  have t := dualCodegree_positive ((σ g).toRingHom.comp d)
  rw [dualCodegree_comp, fp_codegree] at t
  change 0 < (σ g D).re at t
  have real : (((σ g D).re : ℝ) : ℂ) = σ g D :=
    Complex.conj_eq_iff_re.mp
      (dimensionField_conjugates_real C ⟨_, globalFPDim_mem_dimensionField⟩ (σ g))
  rw [perronReciprocal_orbit, ← real, ← Complex.ofReal_inv, Complex.ofReal_re]
  exact inv_pos.mpr t

end CatLib.IntrinsicSphericalization
