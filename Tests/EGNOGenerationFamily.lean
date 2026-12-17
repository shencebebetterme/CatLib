/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:20:22 +08:00
-/
import CatLib.HopfAlgebra.Generation.Family

/-! The family may be infinite, empty, or indexed in a larger universe. -/

open CategoryTheory Limits CatLib
attribute [local instance] Abelian.hasFiniteBiproducts

variable {k H ι : Type*} [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H]

example (Y : ι → FiniteRightComodule k H) :
    (∀ X : FiniteRightComodule k H,
      ∃ (n : ℕ) (w : Fin n → ι), IsSubquotientOf X (⨁ fun i => Y (w i))) ↔
    (⨆ i, finiteRational.coefficientSpace (WithConv.linearEquiv k (H →ₗ[k] k)) (Y i)) = ⊤ :=
  FiniteRightComodule.subquotients_biproduct_iff_coefficients Y

#check finiteRational.coefficientSpace_fg
#check finiteRational.coefficientSpace_epi
#check finiteRational.coefficientSpace_subquotient
#check finiteRational.coefficientSpace_biproduct
#check finiteRational.subquotient_biproduct_iff
#check FiniteRightComodule.iSup_coefficientSpace_eq_top
#check FiniteRightComodule.subquotients_biproduct_iff_coefficients

#print axioms finiteRational.coefficientSpace_fg
#print axioms finiteRational.coefficientSpace_biproduct
#print axioms finiteRational.subquotient_biproduct_iff
#print axioms FiniteRightComodule.iSup_coefficientSpace_eq_top
#print axioms FiniteRightComodule.subquotients_biproduct_iff_coefficients
