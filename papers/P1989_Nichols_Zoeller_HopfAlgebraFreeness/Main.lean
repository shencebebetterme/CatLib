/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.HopfAlgebra.NicholsZoellerRelative
public import CatLib.HopfAlgebra.QuasiRep.Freeness
public import CatLib.HopfAlgebra.QuasiRep.NicholsZoeller
public import CatLib.HopfAlgebra.QuasiRep.NicholsZoellerField
public import CatLib.HopfAlgebra.QuasiRep.NicholsZoellerRight

/-! # A Hopf algebra freeness theorem

W. D. Nichols and M. B. Zoeller (1989). [Source](https://doi.org/10.2307/2374514)

Prove freeness for arbitrary relative left Hopf modules and construct left and right bases of the ambient Hopf algebra over any field.

[Paper 79 · scope and proofs](../../docs/papers/Reconstruction.md#p79)
-/

open CategoryTheory CatLib

#check QuasiBialgebra.Embedding.exists_free_basis
#check free_of_injective_bialgHom
#check finrank_dvd_of_injective_bialgHom_of_field

-- Nichols–Zoeller freeness over arbitrary fields.
#check HasFiniteLength.cancel_copies
#check FiniteModuleRep.cancel_copies
#check FiniteScalarDescent.copies
#check FiniteModuleRep.noether_deuring
#check FiniteModuleRep.descend_basis
#check exists_basis_of_injective_bialgHom
#check free_of_injective_bialgHom_of_field
#check exists_right_basis_of_injective_bialgHom
#check free_right_of_injective_bialgHom

-- Relative Hopf modules of arbitrary dimension.
#check RightCoaction.shear
#check RelativeHopfModule.Compatible
#check FiniteModuleRep.free_of_copies
#check RelativeHopfModule.power_equiv
#check RelativeHopfModule.free_finite
#check LeftCoaction.restrict
#check LeftCoaction.descend
#check free_of_stable_quotients
#check RelativeHopfModule.exists_finite_stable
#check RelativeHopfModule.free
