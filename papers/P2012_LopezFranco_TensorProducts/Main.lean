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

Construct Deligne products of split locally finite categories and of finite abelian categories over any field.

[Paper 72 · scope and proofs](../../docs/papers/Reconstruction.md#p72)
-/

open CategoryTheory CatLib

#check FiniteRightComodule.deligne
#check exists_deligneTensorProduct_of_split
#check exists_deligneTensorProduct
#check exists_finiteAbelianDeligne
