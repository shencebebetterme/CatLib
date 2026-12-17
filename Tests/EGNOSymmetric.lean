/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:54:22 +08:00
-/
import CatLib.FusionCategory.Symmetric.IntegerSpherical
import CatLib.FusionCategory.Symmetric.ExteriorPower
import CatLib.FusionCategory.Symmetric.ParityGrading

/-! EGNO 9.9.11, 9.9.13 and 9.9.14 with the hypotheses of the printed statements. -/

open CatLib CatLib.FusionCenter CategoryTheory Limits
open scoped Classical

section

variable (k : Type*) [Field k] [CharZero k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [SymmetricCategory C]

example : IsIntegralFusion (C := C) k ∧ IsWeaklyIntegralFusion (C := C) k :=
  ⟨integral_of_symmetric_over k, (integral_of_symmetric_over k).isWeaklyIntegral k⟩

example (positive : ∀ Y : C, ∃ d : ℕ, symmetricDimension k Y = d)
    (X : C) (d : ℕ) (h : symmetricDimension k X = d) :
    IsZero (exteriorPower k X (d + 1)) :=
  isZero_exteriorPower_of_lt k (fun i => positive i.rep) X h (Nat.lt_succ_self _)

end

example (C : Type*) [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]
    [Fintype (SimpleClass C)] :
    ∃! γ : FusionGrading ℂ C ℤˣ,
      (∀ X : C, γ.component ℂ C 1 X → ∃ n : ℕ, symmetricDimension ℂ X = n) ∧
      (∀ X : C, γ.component ℂ C (-1) X → ¬ IsZero X →
        ∃ n : ℕ, 0 < n ∧ symmetricDimension ℂ X = -(n : ℂ)) :=
  existsUnique_signGrading C

#print axioms CharacterProjector.quotient_is_dimension
#print axioms CharacterProjector.dual_quotient_is_dimension
#print axioms fpDim_eq_abs_of_integer_spherical
#print axioms integral_of_symmetric_over
#print axioms isZero_exteriorPower_of_lt
#print axioms Parity.grading
#print axioms existsUnique_signGrading
