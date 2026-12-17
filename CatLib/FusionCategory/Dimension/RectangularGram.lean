/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:00:53 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.TotalPositivity
import Mathlib.Data.Matrix.Block

/-! # Total positivity for rectangular multiplicity matrices -/

@[expose] public section
namespace CatLib.FusionCenter
open Matrix

/-- If `M` is a rectangular integral matrix, a nonzero eigenvalue of
`M * Mᵀ` is a totally positive algebraic integer. Padding with zero rows
and columns lets us apply the square matrix criterion. -/
theorem rectangularGram_totallyPositive (k : Type*) [Field k] [CharZero k]
    {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℤ)
    (v : ι → k) (hv : v ≠ 0) (x : k) (hx : x ≠ 0)
    (he : M.map (Int.castRingHom k) *ᵥ ((M.map (Int.castRingHom k))ᵀ *ᵥ v) = x • v) :
    IsTotallyPositiveAlgebraic x ∧ IsIntegral ℤ x := by
  let A : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ := fromBlocks 0 M 0 0
  refine gramEigenvalue_totallyPositive k A (Sum.elim v 0) ?_ x hx ?_
  · exact fun h => hv (funext fun i => congrFun h (.inl i))
  change (A * Aᵀ).map (Int.castRingHom k) *ᵥ Sum.elim v 0 = _
  rw [show A = fromBlocks 0 M 0 0 from rfl,
    fromBlocks_transpose, fromBlocks_multiply]
  simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero,
    fromBlocks_map, Matrix.map_zero _ (map_zero _), fromBlocks_mulVec, zero_mulVec]
  change Sum.elim (((M * Mᵀ).map (Int.castRingHom k)) *ᵥ v) 0 = _
  rw [Matrix.map_mul, ← mulVec_mulVec]
  change Sum.elim (M.map (Int.castRingHom k) *ᵥ ((M.map (Int.castRingHom k))ᵀ *ᵥ v)) 0 = _
  rw [he]
  funext i
  cases i <;> simp

end CatLib.FusionCenter
