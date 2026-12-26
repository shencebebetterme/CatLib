/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:00:53 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.TotalPositivity

/-! # Total positivity for rectangular multiplicity matrices -/

@[expose] public section
namespace CatLib.FusionCenter
open Matrix

/-- If `M` is a rectangular integral matrix, a nonzero eigenvalue of
`M * Mᵀ` is a totally positive algebraic integer. -/
theorem rectangularGram_totallyPositive (k : Type*) [Field k] [CharZero k]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℤ)
    (v : ι → k) (hv : v ≠ 0) (x : k) (hx : x ≠ 0)
    (he : M.map (Int.castRingHom k) *ᵥ ((M.map (Int.castRingHom k))ᵀ *ᵥ v) = x • v) :
    IsTotallyPositiveAlgebraic x ∧ IsIntegral ℤ x := by
  apply integralGram_totallyPositive Mᵀ hv hx
  rw [transpose_transpose, Matrix.map_mul, ← mulVec_mulVec]
  exact he

end CatLib.FusionCenter
