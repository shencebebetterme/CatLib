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

Present a split locally finite abelian category by finite comodules over a pointed coalgebra, unique up to isomorphism.

[Paper 71 · scope and proofs](../../docs/papers/Reconstruction.md#p71)
-/

open CategoryTheory CatLib

#check exists_pointedCoalgebra_of_split
#check exists_pointedCoalgebra
#check pointedCoalgebra_unique_of_presentations
