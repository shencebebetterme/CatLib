/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:31:46 +08:00
-/
module

import CatLib.TemperleyLieb.TiltingMonoidal

/-! # Loop signs for the principal parameter and its negative -/

noncomputable section
open CatLib CategoryTheory MonoidalCategory
open CatLib.QuantumSL2 CatLib.SlTwo CatLib.TemperleyLieb

variable {ℓ : ℕ} (pos : 0 < ℓ) (s : ℂˣ)
    (hs : (s : ℂ)^2 = Complex.exp (Real.pi * Complex.I / ((ℓ : ℂ) + 2)))
include pos

-- There is a natural binary product comparison, even though no choice
-- of unit and product comparisons gives a strong monoidal structure.
example :
    let h := primitive_of_square s hs
    letI := Weyl.tensorStable h
    let F := tiltingFunctor h
    Nonempty (curriedTensorPre F ≅ curriedTensorPost F) ∧ ¬ Nonempty F.Monoidal := by
  let := Weyl.tensorStable (primitive_of_square s hs)
  exact ⟨⟨tiltingTensorIso _ pos⟩,
    tiltingFunctor_not_monoidal _ pos ((Units.val_pow_eq_pow_val s 2).trans hs)⟩

example :
    let h := primitive_of_square s hs
    letI := Weyl.tensorStable h
    ¬ Nonempty (tiltingEquivalence h).functor.Monoidal := by
  let := Weyl.tensorStable (primitive_of_square s hs)
  exact tiltingEquivalence_not_monoidal _ pos ((Units.val_pow_eq_pow_val s 2).trans hs)

#print axioms Weyl.standardPairing_loop
#print axioms quantum_loop_constraint
#print axioms not_monoidal_of_strand
#print axioms tiltingEquivalence_not_monoidal

#print axioms CatLib.TemperleyLieb.toSU2_not_monoidal
#print axioms CatLib.TemperleyLieb.su2Equivalence_not_monoidal

-- Restriction to the original quotient detects existence on the completion.
example {q : ℂˣ} (h : IsPrimitiveRoot ((q : ℂ)^2) (ℓ+2)) :
    letI := Weyl.tensorStable h
    Nonempty (tiltingEquivalence h).functor.Monoidal ↔ Nonempty (tiltingFunctor h).Monoidal := by
  let := Weyl.tensorStable h
  exact (tiltingEquivalence_monoidal_iff h pos).trans (tiltingFunctor_monoidal_iff h pos).symm

-- The negative parameter gives a monoidal restriction isomorphism.
example :
    let h := neg_principal_primitive ℓ
    letI := Weyl.tensorStable h
    ∃ (_ : (tiltingEquivalence h).functor.Monoidal) (_ : (tiltingFunctor h).Monoidal),
      (tiltingRestriction h).hom.IsMonoidal :=
  tilting_neg_principal pos

#print axioms completion_monoidal_iff
#print axioms tiltingEquivalence_monoidal_iff
#print axioms tiltingFunctor_monoidal_iff
#print axioms tilting_neg_principal

-- Check the criterion in q itself, including the second choice of root.
example {q : ℂˣ} (h : IsPrimitiveRoot ((q : ℂ)^2) (ℓ+2)) :
    letI := Weyl.tensorStable h
    (Nonempty (tiltingEquivalence h).functor.Monoidal ↔
      q = -Weyl.principal ℓ ∨ q = (-Weyl.principal ℓ)⁻¹) ∧
    (Nonempty (Weyl.su2 h).functor.Monoidal ↔
      q = Weyl.principal ℓ ∨ q = (Weyl.principal ℓ)⁻¹) := by
  let := Weyl.tensorStable h
  exact ⟨tiltingEquivalence_monoidal_iff_parameter h pos, Weyl.su2_monoidal_iff_parameter h pos⟩

#print axioms tiltingFunctor_monoidal_iff_parameter
