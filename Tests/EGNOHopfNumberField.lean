/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:29:50 +08:00
-/
import CatLib.FusionCategory.Finiteness.HopfNumberField

/-! # EGNO 9.1.8 — number-field forms, including compatibility with the antipode -/

noncomputable section
open CatLib CatLib.ScalarDescent Module
open scoped TensorProduct

example (k H : Type*) [Field k] [IsAlgClosed k] [CharZero k] [Ring H] [HopfAlgebra k H]
    [FiniteDimensional k H] [IsSemisimpleRing H] :
    ∃ E : IntermediateField ℚ k, NumberField E ∧
      ∃ (b : Basis (Fin (finrank k H)) k H) (d : DefinedOver E b),
        letI := d.hopf
        IsSemisimpleRing d.algebra ∧
          ∃ e : (k ⊗[E] d.algebra) ≃ₐc[k] H,
            ∀ x, HopfAlgebra.antipode k (e x) = e (HopfAlgebra.antipode k x) := by
  obtain ⟨E, nf, b, d, _, ss, ⟨e⟩⟩ := exists_numberField_form k H
  let := d.hopf
  exact ⟨E, nf, b, d, ss, e, antipode_bialgEquiv e⟩

#print axioms CatLib.Affine.exists_point_ne_zero
#print axioms CatLib.Affine.exists_dense_family
#print axioms CatLib.Affine.exists_generic_point
#print axioms BialgebraTable.equivalent_of_dense
#print axioms BialgebraTable.equivalent_iff
#print axioms BialgebraTable.ofBasis_baseChange
#print axioms BialgebraTable.baseChange_antipode
#print axioms BasisModel.table_eq
#print axioms DefinedOver.table_eq
#print axioms DefinedOver.baseChange_equiv
#print axioms table_map_equiv
#print axioms antipode_map_equiv
#print axioms definedOver_of_constants
#print axioms exists_coefficient_ring
#print axioms exists_numberField_of_constants
#print axioms exists_numberField_of_specialization
#print axioms semisimple_specialization
#print axioms DefinedOver.lift_integral
#print axioms exists_semisimple_model
#print axioms small_table
#print axioms specialization_table
#print axioms finite_specializations
#print axioms dense_specialization
#print axioms generic_equivalent_specialization
#print axioms exists_numberField_basis
#print axioms semisimple_of_baseChange
#print axioms exists_numberField_form
#print axioms CatLib.antipode_bialgEquiv
