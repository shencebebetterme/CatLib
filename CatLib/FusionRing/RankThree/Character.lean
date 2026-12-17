/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionRing.RankThree.Arithmetic
public import CatLib.FusionRing.RankThree.NormalForms
public import CatLib.FusionRing.Table.PositiveCharacter

/-! # The positive rank-three dimension character

The parameter equation `k^2 + l^2 = k*n + l*m + 1` gives the fusion table
laws. The general character theorem therefore applies without choosing a
root of a presentation-dependent polynomial.
-/

@[expose] public section

namespace CatLib.RankThree.Parameters

/-- The spectral dimensions of `selfDualTable p.k p.l p.m p.n`. -/
noncomputable def dimension (p : Parameters) : Fin 3 → ℝ :=
  (selfDualTable p.k p.l p.m p.n).fpDim

/-- The spectral row is positive and multiplicative for every parameter tuple
satisfying the associativity equation `p.assoc`. -/
theorem dimension_character (p : Parameters) :
    (selfDualTable p.k p.l p.m p.n).DimensionCharacter p.dimension :=
  ((selfDualTable_laws _ _ _ _).mpr p.assoc).fpDim_dimensionCharacter

/-- Every self-dual rank-three presentation admits a positive row `d`,
independently of whether it admits a fusion categorification. -/
theorem exists_dimensionCharacter (p : Parameters) :
    ∃ d, (selfDualTable p.k p.l p.m p.n).DimensionCharacter d :=
  ⟨p.dimension, p.dimension_character⟩

end CatLib.RankThree.Parameters
