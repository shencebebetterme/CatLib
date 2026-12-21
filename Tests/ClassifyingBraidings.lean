/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:49:11 +08:00
-/
import CatLib.FusionCategory.Center.ClassifyingBraidings
import CatLib.FusionCategory.Deligne.Goursat
import CatLib.FusionCategory.Pointed.ModuleBraidings

/-! # Classifying braidings on fusion categories

Dmitri Nikshych, [arXiv:1801.06125v2](https://arxiv.org/abs/1801.06125v2).
-/

open CatLib CatLib.FusionCenter

-- Definition 2.1 and Theorem 2.2.
#print axioms Subgrading
#print axioms Subgrading.SameData
#print axioms PairSupport.rectangle
#print axioms PairSupport.degree_mul
#print axioms PairSupport.degree'_mul
#print axioms PairSupport.matched
#print axioms PairSupport.fiberProduct_eq
#print axioms Subgrading.fiberProduct_eq_iff
#print axioms PairLabels.supportEquiv
#print axioms PairLabels.goursat
#print axioms PairLabels.goursat_unique
#print axioms DeligneTensorProduct.pairFusion
#print axioms DeligneTensorProduct.goursat

-- Definition 3.1 and Theorem 3.2.
#print axioms Transversal
#print axioms transversal_iff_simple
#print axioms fullOn_iff
#print axioms fullOn_iff_finrank
#print axioms transversal_iff_fullOn
#print axioms braidingImage_iff
#print axioms braidingImage_injective
#print axioms IsBraidingSection.unique
#print axioms IsBraidingSection.braiding
#print axioms IsBraidingSection.image_eq
#print axioms forget_equivalence
#print axioms braidingSection
#print axioms imageSubcategory_property
#print axioms braidingEquiv

-- Theorem 4.1 and the crossing on a matched pair (Remark 4.2).
#print axioms Subgrading.combined_mul
#print axioms Subgrading.injective_iff
#print axioms Subgrading.pointed_intersection
#print axioms Subgrading.matched_iff
#print axioms transverse_dimension_iff
#print axioms centerPairs
#print axioms transversal_pairs
#print axioms dimension_pairs
#print axioms spans_iff_join
#print axioms common_pointed
#print axioms braidingData_iff
#print axioms braidingData_congr
#print axioms support_valid
#print axioms nondegenerateBraidingEquiv
#print axioms matched_braiding

-- Section 5. Equation (19), Lemma 5.1, Theorem 5.2 and Example 5.3.
#print axioms BraidingTransport.along
#print axioms BraidingTransport.reverse
#print axioms DoubleTriple.subcategory_fpDim
#print axioms ClosedSimpleClasses.fpDim_comapEquivalence
#print axioms transversal_comap_iff
#print axioms FinitePairing.order
#print axioms FinitePairing.cover
#print axioms GroupIndicator.SubgroupMaps.regular_scalar
#print axioms GroupIndicator.SubgroupMaps.unit_range
#print axioms GroupIndicator.SubgroupMaps.transverse_of_separates
#print axioms GroupIndicator.SubgroupMaps.orbitSum_ne
#print axioms GroupIndicator.SubgroupMaps.transverse_iff
#print axioms GroupIndicator.SubgroupMaps.pairing_row
#print axioms GroupIndicator.SubgroupMaps.pairing_col
#print axioms GroupIndicator.SubgroupMaps.admissible_iff
#print axioms GroupIndicator.SubgroupMaps.morita_unit_iff
#print axioms GroupTheoreticalCategory.centerTriples
#print axioms GroupTheoreticalCategory.triple_transversal
#print axioms GroupTheoreticalCategory.triple_dimension
#print axioms GroupTheoreticalCategory.braidings
#print axioms GroupTheoreticalCategory.no_braiding
#print axioms GroupTheoreticalCategory.no_braiding_simple
#print axioms GroupTheoreticalCategory.moduleBraidings
#print axioms GroupTheoreticalCategory.leftTriples
#print axioms GroupTheoreticalCategory.IsParameter
#print axioms GroupTheoreticalCategory.parameter_iff
#print axioms GroupTheoreticalCategory.full_subgroup_transversal
#print axioms GroupTheoreticalCategory.nikshych
