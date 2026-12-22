/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:26:49 +08:00
-/
import CatLib.FusionCategory.Grading.TambaraYamagamiClassification
import CatLib.FusionCategory.Grading.TambaraYamagamiModularization
import CatLib.FusionCategory.Grading.TambaraYamagamiOrder
import CatLib.FusionCategory.Grading.TambaraYamagamiQuotient
import CatLib.FusionCategory.Grading.TambaraYamagamiParity
import CatLib.FusionCategory.Dimension.IntegralSimpleRibbon

/-! # Generalized Tambara–Yamagami categories as a client -/

open CategoryTheory CategoryTheory.MonoidalCategory CatLib HasGeneralizedTambaraYamagamiRules
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

-- All noninvertible simples are fixed by the same fermion.
example {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type 1} [Category.{0} C] [BraidedFusionCategory k C] [Fintype (SimpleClass C)]
    (h : HasGeneralizedTambaraYamagamiRules C) (nd : IsMugerNondegenerate C) :
    ∃ g : SimpleClass C, IsFermion g.rep ∧ ∀ i : SimpleClass C,
      ¬ IsTensorInvertible i.rep → Nonempty (g.rep ⊗ i.rep ≅ i.rep) := by
  obtain ⟨g, hg, pair⟩ := h.exists_neutral_fermion_over k nd
  exact ⟨g, hg, fun i hi =>
    ((h.degree_one_iff_stabilizer k hi g).mp ((pair g).mpr (Or.inr rfl))).2⟩

#print axioms HasGeneralizedTambaraYamagamiRules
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

-- Lemma 5.4(ii). The spin object has tensor order two.
#print axioms simpleTensorOrder_two_of_square
#print axioms FusionGrading.unit_in_square_of_four_nonpointed
#print axioms HasGeneralizedTambaraYamagamiRules.exists_order_two

-- Lemmas 6.1 and 6.4, Proposition 6.3 and Theorem 6.5 with existence.
#print axioms RightModules.free_centralizes_iff
#print axioms Deequivariantization.kernel_iff_transparent
#print axioms Deequivariantization.dominant_free
#print axioms Deequivariantization.nondegenerate_modules
#print axioms Deequivariantization.quotientBraided
#print axioms GaloisAlgebra.braided_twists
#print axioms GaloisAlgebra.comparisonBraided
#print axioms Deequivariantization.Recovered
#print axioms Deequivariantization.recovered
#print axioms Deequivariantization.full_representation
#print axioms Deequivariantization.modularize
#print axioms FusionImage.reflect_simple
#print axioms FiniteGroupRepresentations.line_dimension
#print axioms FiniteGroupRepresentations.lineCharacter
#print axioms FiniteGroupRepresentations.line_injective
#print axioms FiniteGroupRepresentations.pointed_dual
#print axioms HasTambaraYamagamiRules.near_integral
#print axioms HasTambaraYamagamiRules.tannakian_center
#print axioms HasTambaraYamagamiRules.transparent_iff_self_braiding
#print axioms HasTambaraYamagamiRules.pointed_dimension
#print axioms HasTambaraYamagamiRules.unit_kernel
#print axioms HasTambaraYamagamiRules.unit_surjective
#print axioms HasTambaraYamagamiRules.card_target_units
#print axioms HasTambaraYamagamiRules.quotient_units
#print axioms HasTambaraYamagamiRules.target_units
#print axioms HasTambaraYamagamiRules.acting_group
#print axioms HasTambaraYamagamiRules.kernel_labels
#print axioms HasTambaraYamagamiRules.center_dimension_of_alternating
#print axioms HasTambaraYamagamiRules.exists_modularization

-- Remark 6.2 and the parity criterion following Theorem 6.5.
#print axioms HasTambaraYamagamiRules.nontrivial_self_braiding
#print axioms HasTambaraYamagamiRules.exceptional_sq
#print axioms HasTambaraYamagamiRules.integral_iff_square
#print axioms HasTambaraYamagamiRules.integral_iff_even_rank

-- Natale 5.4–5.5 and 6.1–6.5 over an algebraically closed field of characteristic zero.
#print axioms CatLib.IsWeaklyIntegralFusion.ribbon_integral_simples
#print axioms CatLib.RibbonStructure.self_braiding_of_dimension_one
#print axioms CatLib.centralizes_of_twist_one_of_fixes_over
#print axioms CatLib.HasGeneralizedTambaraYamagamiRules.neutral_fermion_of_ribbon
#print axioms CatLib.HasGeneralizedTambaraYamagamiRules.exists_neutral_fermion_over
#print axioms CatLib.HasGeneralizedTambaraYamagamiRules.complement_of_neutral_fermion
#print axioms CatLib.HasGeneralizedTambaraYamagamiRules.exists_fermion_complement_over
#print axioms CatLib.HasGeneralizedTambaraYamagamiRules.exists_pointed_factor_over
#print axioms CatLib.HasGeneralizedTambaraYamagamiRules.ribbon_splitting_over
#print axioms CatLib.HasGeneralizedTambaraYamagamiRules.of_product_over
#print axioms CatLib.HasGeneralizedTambaraYamagamiRules.iff_pointed_ising_over
#print axioms CatLib.HasGeneralizedTambaraYamagamiRules.exists_order_two_over
#print axioms CatLib.FusionGrading.braidedIsing_of_four_nonpointed_over
#print axioms CatLib.FusionGrading.unit_in_square_of_four_nonpointed_over
#print axioms CatLib.FiniteGroupRepresentations.pointed_dual_over
#print axioms CatLib.HasTambaraYamagamiRules.near_integral_over
#print axioms CatLib.HasTambaraYamagamiRules.tannakian_center_over
#print axioms CatLib.HasTambaraYamagamiRules.transparent_of_ribbon
#print axioms CatLib.HasTambaraYamagamiRules.transparent_iff_self_braiding_over
#print axioms CatLib.HasTambaraYamagamiRules.center_dimension_of_transparency
#print axioms CatLib.HasTambaraYamagamiRules.modularization_of_transparency
#print axioms CatLib.HasTambaraYamagamiRules.nontrivial_self_braiding_over
#print axioms CatLib.HasTambaraYamagamiRules.exists_modularization_over
