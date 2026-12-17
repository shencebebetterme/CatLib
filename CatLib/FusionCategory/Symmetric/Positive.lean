/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:39:39 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.Integrality
public import CatLib.FusionCategory.Dimension.ModuleCategory

/-! # Positivity in a symmetric fusion category

A complex symmetric fusion category is positive if the canonical symmetric
dimension of each simple is its Frobenius–Perron dimension. Additivity then
gives `dim(X) = FPdim(X)` on every object. See Deligne, *Catégories tensorielles*.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits FusionCenter

/-- Positivity of the symmetric dimensions, tested on simple representatives. -/
def IsPositiveSymmetric (C : Type*) [Category* C] [FusionCategory ℂ C] [SymmetricCategory C] :
    Prop := ∀ i : SimpleClass C, symmetricDimension ℂ i.rep = (fusionFPDim ℂ i.rep : ℂ)

namespace IsPositiveSymmetric
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]
    (h : IsPositiveSymmetric C)

include h

/-- In a positive category the canonical trace of `𝟙 X` is `FPdim(X)`. -/
theorem dim_eq (X : C) : symmetricDimension ℂ X = (fusionFPDim ℂ X : ℂ) := by
  let := FiniteAbelianCategory.finite_simples (k := ℂ) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  unfold IsPositiveSymmetric symmetricDimension at h
  rw [symmetricDimension, pivotalDimension_sum_simples, fusionFPDim_sum_simples,
    Complex.ofReal_sum]
  simp only [h, Complex.ofReal_mul, Complex.ofReal_natCast]

/-- A nonzero object has nonzero symmetric trace `tr(𝟙 X) ≠ 0`. -/
theorem dim_ne_zero (X : C) (hx : ¬ IsZero X) : symmetricDimension ℂ X ≠ 0 := by
  rw [h.dim_eq, Complex.ofReal_ne_zero]
  exact (fusionFPDim_pos_of_nonzero ℂ X hx).ne'

end IsPositiveSymmetric
end CatLib
