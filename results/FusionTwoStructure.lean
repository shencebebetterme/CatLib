/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 20:01:19 +08:00
-/
module

public import CatLib.TwoCategory.Structural

/-! # Components, dimensions and rigidity of fusion 2-categories -/

open CategoryTheory CatLib CatLib.TwoCategory

/-! ## Connectedness and Morita equivalence -/

-- Comparison at the unit recovers the unit component and detects connectedness.
#check Gray.IsFusion.componentReconstruction
#check Gray.IsFusion.reconstruction_iff

-- Morita equivalence of separable loop algebras detects equivalence of condensates.
#check Condensation.equivalent_iff_morita

/-! ## Dimension -/

-- Dimension decomposes over components and is invariant under biequivalence.
#check TwoCategory.dimension
#check TwoCategory.dimension_eq_sum_components
#check TwoCategory.dimension_eq_zero_iff
#check Biequivalence.dimension_eq

-- Compute dimensions for fusion, module and graded models.
#check Gray.IsFusion.dimension_ne_zero
#check Gray.IsFusion.dimension_eq_one_iff_stronglyFusion
#check ModCat.dimension_eq
#check GradedTwoVect.dimension_eq

/-! ## Scalar pointed models -/

-- The finite-rank count and the power-series rigidity theorem concern scalar pointed models.
#check Structural.Rigidity.finite_bounded_rank
#check Structural.Rigidity.formal_rigidity
#check Structural.Rigidity.formal_map_rigidity
