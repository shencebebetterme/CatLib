/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:07:39 +08:00
-/
import CatLib.FusionCategory.Finiteness.NumberFieldForm

open CatLib CategoryTheory FusionMultiplicity
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category.{0} C] [FusionCategory k C]

example : ∃ K : IntermediateField ℚ k, NumberField K ∧
    ∃ (n m : ℕ) (N : Rules (Fin n) (Fin m)) (D : N.RigidForm K)
      (E : (D.map (algebraMap K k)).Space ≌ C),
      Nonempty (FusionCategory K D.Space) ∧ E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  obtain ⟨K,nf,n,m,N,D,E,lin,mon⟩ := FusionCategory.exists_numberField_form k C
  exact ⟨K,nf,n,m,N,D,E,⟨D.fusion⟩,lin,mon⟩

example {n : ℕ} (e : Fin n ≃ SimpleClass C) :
    ∃ (D : Type 1) (_ : Category.{0} D) (_ : FusionCategory ℂ D)
      (f : Fin n ≃ SimpleClass D), categoryTable k e = categoryTable ℂ f :=
  FusionCategory.exists_complex_categoryTable k e

#print axioms Affine.exists_independent_expansion
#print axioms Affine.exists_rational_point
#print axioms Affine.exists_numberField_point
#print axioms Affine.exists_principal_neighborhood
#print axioms Affine.exists_numberField_coordinates
#print axioms Rules.Recoupling.exists_numberField_gauge
#print axioms Categorification.exists_numberField_recoupling
#print axioms FusionCategory.exists_numberField_recoupling
#print axioms Rules.Recoupling.rigidFormOfExtension
#print axioms Categorification.exists_numberField_form
#print axioms FusionCategory.exists_numberField_form
#print axioms FusionCategory.exists_field_categoryTable
#print axioms FusionCategory.exists_complex_categoryTable
