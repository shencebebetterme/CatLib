/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:26:49 +08:00
-/
import CatLib.FusionCategory.Grading.TambaraYamagamiClassification
import CatLib.FusionCategory.Grading.TambaraYamagamiModularization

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

-- Theorem 6.5. Dominant braided images in a nondegenerate target.
#print axioms TensorConstituents.surjective_of_dominant
#print axioms of_dominant
#print axioms invertible_iff_of_occurs
#print axioms integral_iff_of_dominant
#print axioms integral_iff_pointed
#print axioms HasTambaraYamagamiRules.adjoint_eq_pointed
#print axioms HasTambaraYamagamiRules.pointed_image_symmetric
#print axioms HasTambaraYamagamiRules.ising_of_not_integral
#print axioms FusionGrading.braidedIsing_of_four_nonpointed

-- Compose the intrinsic result with a braided presentation on the Ising model.
universe v
open CatLib.TambaraYamagami in
example {C D : Type*} [CategoryTheory.Category.{v} C] [CategoryTheory.Category.{0} D]
    [BraidedFusionCategory ℂ C] [BraidedFusionCategory ℂ D]
    (F : C ⥤ D) [F.Additive] [F.Braided] [F.Faithful]
    (h : HasTambaraYamagamiRules C) (dom : IsDominant F) (nd : IsMugerNondegenerate D)
    (ni : ¬ IsIntegralFusion (C := C) ℂ) :
    ∃ (ε : ℤˣ) (_b : BraidedCategory (TambaraYamagami.Category (cyclicBicharacter 2) (cyclicTau 2 ε))),
      Nonempty (LinearBraidedEquivalence ℂ
        (TambaraYamagami.Category (cyclicBicharacter 2) (cyclicTau 2 ε)) D) := by
  obtain ⟨dim, np⟩ := h.ising_of_not_integral ℂ F dom nd ni
  exact FusionGrading.braidedIsing_of_four_nonpointed dim np
