/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:51:36 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.QuarticFourier

/-! # The four-cycle bound for the reciprocal global FP dimension

This is the ordinary-character estimate needed for a quartic orbit at rank
five. The proof works in any rank, without a braiding or a pivotal structure.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory IntrinsicSphericalization Frobenius.Tower.OrbitDegree

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "D" => (fusionGlobalFPDim (C := C) ℂ : ℂ)

/-- The squared length of the two differences of opposite reciprocal
conjugates of the global FP dimension is at most `2/15`. -/
theorem quartic_fourier_bound (σ : ℂ ≃ₐ[ℚ] ℂ)
    (deg : Module.finrank ℚ (dimensionField C) = 4) (move : σ (σ D⁻¹) ≠ D⁻¹) :
    let x (n : ℕ) := (σ ^ n) D⁻¹
    ((x 0).re - (x 2).re)^2 + ((x 1).re - (x 3).re)^2 ≤ (2:ℝ)/15 := by
  rw [← fp_codegree] at move ⊢
  exact quartic_codegree_fourier_bound _ σ deg move

end CatLib.RankFive
