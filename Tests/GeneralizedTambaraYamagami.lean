/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:26:49 +08:00
-/
import CatLib.FusionCategory.Grading.TambaraYamagamiClassification

/-! # Generalized Tambara–Yamagami categories as a client -/

open CategoryTheory CategoryTheory.MonoidalCategory CatLib HasGeneralizedTambaraYamagamiRules
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

-- All noninvertible simples are fixed by the same fermion.
example {C : Type*} [Category* C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
    (h : HasGeneralizedTambaraYamagamiRules C) (nd : IsMugerNondegenerate C) :
    ∃ g : SimpleClass C, IsFermion g.rep ∧ ∀ i : SimpleClass C,
      ¬ IsTensorInvertible i.rep → Nonempty (g.rep ⊗ i.rep ≅ i.rep) := by
  obtain ⟨g, hg, pair⟩ := h.exists_neutral_fermion nd
  exact ⟨g, hg, fun i hi =>
    ((h.degree_one_iff_stabilizer ℂ hi g).mp ((pair g).mpr (Or.inr rfl))).2⟩

#print axioms upperCentral_two
#print axioms transitive_left
#print axioms transitive_right
#print axioms fpDim_eq
#print axioms fpDim_sq_eq_stabilizer_card
#print axioms adjoint_eq_stabilizer
#print axioms universalCard_mul_stabilizer_card
#print axioms eq_of_degree_eq
#print axioms neutral_pair
#print axioms fpDim_sq_two
#print axioms exists_neutral_fermion

-- Theorem 5.5. Pointed and Ising factors.
#print axioms IsFermion.exists_pointed_complement
#print axioms ClosedSimpleClasses.pointed_iff_le_invertibles
#print axioms exists_pointed_factor
#print axioms ribbon_splitting
#print axioms FusionGrading.isingEquivalence_of_four_nonpointed
#print axioms generalizedTambaraYamagami_of_fpDim_sq_two
#print axioms of_product
#print axioms iff_pointed_ising
