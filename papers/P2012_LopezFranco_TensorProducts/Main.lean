/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.Deligne
public import CatLib.TensorCategory.Center.FiniteProducts

/-! # Tensor products of finitely cocomplete and abelian categories

Ignacio López Franco (2012). [Source](https://arxiv.org/abs/1212.1545)

Construct the Deligne product of locally finite abelian categories over any field, including nonsplit categories.

[Paper 72 · scope and proofs](../../docs/papers/Reconstruction.md#p72)
-/

open CategoryTheory CatLib

-- Proposition 21. The coalgebras in the general construction need not be pointed.
#check exists_endSpace_functor
#check exists_coalgebraPresentation
#check FiniteRightComodule.deligne
#check exists_deligneTensorProduct_of_locallyFinite
#check exists_deligneTensorProduct_of_split
#check exists_deligneTensorProduct
#check exists_finiteAbelianDeligne
