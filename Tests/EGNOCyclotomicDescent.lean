import CatLib.FusionCategory.Sphericalization.CyclotomicDescent

open CatLib CategoryTheory
open scoped Classical

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
  (C : Type*) [Category.{0} C] [FusionCategory k C]

-- Use EGNO's own coefficient field for both the category and the matrices.
example {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : GrothendieckRing C →+* Module.End k V) :
    ∃ n : ℕ, ∃ ζ : k, 0 < n ∧ IsPrimitiveRoot ζ n ∧
      ∀ x, LinearMap.trace k V (ρ x) ∈ Algebra.adjoin ℤ ({ζ} : Set k) :=
  FusionCategory.representation_traces_cyclotomic k ρ

example : ∃ n : ℕ, ∃ ζ : ℂ, 0 < n ∧ IsPrimitiveRoot ζ n ∧
    ∀ X : C, (fusionFPDim k X : ℂ) ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ) :=
  FusionCategory.fusionFPDim_cyclotomic k C

#print axioms integral_trace_of_integral_endomorphism
#print axioms exists_matrix_coefficients
#print axioms exists_matrix_specialization
#print axioms exists_algebraic_trace_model
#print axioms cyclotomic_traces_of_complex
#print axioms FusionCategory.exists_complex_grothendieck
#print axioms FusionCategory.representation_traces_cyclotomic
#print axioms FusionCategory.character_defined_over_cyclotomic
#print axioms FusionCategory.fusionFPDim_cyclotomic
#print axioms exists_basis_of_matrix_coefficient
#print axioms matrix_coefficient_mem_of_rank_one
#print axioms FusionCategory.cyclotomic_basis_of_rank_one