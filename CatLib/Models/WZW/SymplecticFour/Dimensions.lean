/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:27:39 +08:00
-/
module

public import CatLib.Models.WZW.SymplecticFour.Fusion

/-! # Exact quantum dimensions of the thirty-five simples of `W(sp₆,4)` -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.SymplecticFour

/-- Normalizing the vacuum to one fixes every entry of a positive
eigenvector on the vector graph. -/
theorem dim_unique (f : Label → ℝ) (r : ℝ) (pf : ∀ i, 0 < f i)
    (ef : ∀ i, ∑ j ∈ neighbors i, f j = r * f i)
    (unit : f empty = 1) (a : Label) : dim a = f a := by
  rw [eigenvector_proportional dim_pos dim_vector f r pf ef unit a, dim_empty, one_mul]

/-- Exact dimensions on all Dynkin labels. -/
theorem dim_eq (i : Label) :
    dim i = (coeff i).1 + (coeff i).2.1 * x + (coeff i).2.2.1 * y + (coeff i).2.2.2 * z := by
  rw [eigenvector_coeff dim_pos dim_vector i, dim_empty, one_mul]

end CatLib.WZW.SymplecticFour
