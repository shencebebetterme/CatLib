/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiRep.Freeness
public import CatLib.HopfAlgebra.QuasiRep.NicholsZoeller
public import CatLib.HopfAlgebra.QuasiRep.NicholsZoellerField

/-! # A Hopf algebra freeness theorem

W. D. Nichols and M. B. Zoeller (1989). [Source](https://doi.org/10.2307/2374514)

Prove freeness over a Hopf subalgebra over algebraically closed fields and dimension divisibility over any field.

[Paper 79 · scope and proofs](../../docs/papers/Reconstruction.md#p79)
-/

open CategoryTheory CatLib

#check QuasiBialgebra.Embedding.exists_free_basis
#check free_of_injective_bialgHom
#check finrank_dvd_of_injective_bialgHom_of_field
