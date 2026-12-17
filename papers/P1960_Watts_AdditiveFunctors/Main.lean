/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.FiniteWattsMonoidal
public import CatLib.CategoryTheory.Abelian.ModuleEilenbergWatts
public import CatLib.CategoryTheory.Abelian.TensorPresentation

/-! # Intrinsic characterizations of some additive functors

Charles E. Watts (1960). [Source](https://doi.org/10.1090/S0002-9939-1960-0118757-0)

Represent right-exact additive functors out of modules preserving direct sums by balanced tensor products.

[Paper 43 · scope and proofs](../../docs/papers/Foundations.md#p43)
-/

open CategoryTheory CatLib

-- A balanced map out of F(R) extends uniquely to F(X).
#check TensorPresentation.universal
#check ModuleEilenbergWatts.existsUnique_desc
#check ModuleEilenbergWatts.ofRightExact
#check FiniteEilenbergWatts.finite_eilenbergWatts
