/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 13:37:52 +08:00
-/
import CatLib.FusionCategory.Symmetric.Integrality

/-! # Symmetric and exterior powers and signed integrality -/

open CategoryTheory MonoidalCategory CatLib CatLib.FusionCenter

section Linear
variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] [MonoidalPreadditive C] (k : Type*) [Field k] [Linear k C]
  (X : C) (n : ℕ)

example : symmetrizer k X n ≫ symmetrizer k X n = symmetrizer k X n :=
  (tensorCrossing X).projector_idempotent _ _ _

example : antisymmetrizer k X n ≫ antisymmetrizer k X n = antisymmetrizer k X n :=
  (tensorCrossing X).neg.projector_idempotent _ _ _

end Linear

section Symmetric
variable {C : Type*} [Category* C] (k : Type*) [Field k] [CharZero k]
  [FusionCategory k C] [SymmetricCategory C] (X : C)

example (n : ℕ) : ∃ Y : C, symmetricDimension k Y = Ring.choose (symmetricDimension k X) n :=
  exists_exterior_dimension k X n

example [IsAlgClosed k] : ∃ z : ℤ, symmetricDimension k X = z := symmetricDimension_int k X

end Symmetric

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]

example : IsIntegralFusion (C := C) ℂ := integral_of_symmetric

example (i : SimpleClass C) : ‖symmetricDimension ℂ i.rep‖ = fusionFPDim ℂ i.rep :=
  norm_symmetricDimension_rep i

#print axioms InvolutiveCrossing.sum_sq
#print axioms InvolutiveCrossing.projector_idempotent
#print axioms InvolutiveCrossing.comp_projector
#print axioms InvolutiveCrossing.TraceRules.projector_succ
#print axioms tensorCrossing
#print axioms pivotalPartialRight_symmetry
#print axioms symmetry_traceRules
#print axioms trace_antisymmetrizer
#print axioms trace_symmetrizer
#print axioms exists_exterior_dimension
#print axioms intCast_of_integral_choose
#print axioms symmetricDimension_int
#print axioms weaklyIntegral_of_rational_spherical
#print axioms integral_of_integer_spherical
#print axioms integral_of_symmetric
#print axioms norm_symmetricDimension_rep
