/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:45:42 +08:00
-/
module

public import CatLib.NumberTheory.PowerBounded

/-! # Testing algebraic integrality using absolute values on ℂ

The algebraic number `x` belongs to the number field `ℚ⟮x⟯`. A choice of
absolute value on ℂ for each finite place of that field is sufficient,
even if only the implication between the two closed unit balls is known.
-/

public section
namespace CatLib.Frobenius

open IntermediateField NumberField
open scoped NNReal

/-- It suffices that each finite place have a test on ℂ whose unit ball
contains `x` and contracts into the unit ball of that place. -/
theorem isIntegral_of_local_tests {x : ℂ} (hx : IsAlgebraic ℚ x)
    (h : ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (v : FinitePlace K),
      ∃ w : AbsoluteValue ℂ ℝ≥0, (∀ a : K, w (a : ℂ) ≤ 1 → v a ≤ 1) ∧ w x ≤ 1) :
    IsIntegral ℤ x := by
  let := adjoin.finiteDimensional hx.isIntegral
  let : NumberField ℚ⟮x⟯ := {}
  suffices IsIntegral ℤ (AdjoinSimple.gen ℚ x) from
    (isIntegral_algebraMap_iff (B := ℂ)).mpr this
  apply (isIntegral_iff_finitePlace_le_one _).mpr
  intro v
  obtain ⟨w, restrict, bound⟩ := h ℚ⟮x⟯ v
  exact restrict _ bound

end CatLib.Frobenius
