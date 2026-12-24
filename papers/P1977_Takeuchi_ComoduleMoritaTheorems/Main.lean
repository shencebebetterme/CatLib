/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.HopfAlgebra.PointedUniqueness
public import CatLib.HopfAlgebra.Takeuchi

/-! # Morita theorems for categories of comodules

Mitsuhiro Takeuchi (1977). [Source](https://zbmath.org/0385.18007)

Present locally finite abelian categories by finite comodules over any field and prove uniqueness for the prescribed simple dimensions.

[Paper 71 · scope and proofs](../../docs/papers/Reconstruction.md#p71)
-/

open CategoryTheory CatLib

-- With arbitrary division algebras on simples, use their full dimensions.
#check exists_coalgebraPresentation_with_dimensions
#check MatrixCoefficient.simpleEnd_unique
#check coalgebra_unique_of_end_dimensions

-- The pointed form of the result in the split case.
#check exists_pointedCoalgebra_of_split
#check exists_pointedCoalgebra
#check pointedCoalgebra_unique_of_presentations
