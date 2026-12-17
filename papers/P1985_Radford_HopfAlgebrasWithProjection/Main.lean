/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.HopfAlgebra.Radford.Bosonization
public import CatLib.HopfAlgebra.Radford.BraidedHopf
public import CatLib.HopfAlgebra.Radford.Multiplication
public import CatLib.HopfAlgebra.Radford.SmashCoproduct

/-! # The structure of Hopf algebras with a projection

David E. Radford (1985). [Source](https://doi.org/10.1016/0021-8693(85)90124-3)

Recover a split Hopf projection from its braided coinvariants by bosonization.

[Paper 47 · scope and proofs](../../docs/papers/Foundations.md#p47)
-/

open CategoryTheory CatLib

#check RadfordBiproduct.braidedHopfAlgebra
#check RadfordBiproduct.normalForm_mul
#check RadfordBiproduct.normalForm_comul
#check RadfordBiproduct.bosonizationEquiv
#check RadfordBiproduct.bosonizationEquiv_pure
#check RadfordBiproduct.bosonization_antipode
