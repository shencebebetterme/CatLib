/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:49:09 +08:00
-/
module

public import CatLib.FusionCategory.Center.ClassifyingBraidings
public import CatLib.FusionCategory.Deligne.Goursat
public import CatLib.FusionCategory.Pointed.ModuleBraidings

/-! # Classifying braidings on fusion categories

Dmitri Nikshych, [arXiv:1801.06125v2](https://arxiv.org/abs/1801.06125v2).
-/

open CatLib CatLib.FusionCenter

-- Definition 2.1 and Theorem 2.2.
#check Subgrading
#check Subgrading.SameData
#check PairSupport.rectangle
#check PairSupport.degree_mul
#check PairSupport.degree'_mul
#check PairSupport.matched
#check PairSupport.fiberProduct_eq
#check Subgrading.fiberProduct_eq_iff
#check PairLabels.supportEquiv
#check PairLabels.goursat
#check PairLabels.goursat_unique
#check DeligneTensorProduct.pairFusion
#check DeligneTensorProduct.goursat

-- Definition 3.1 and Theorem 3.2.
#check Transversal
#check transversal_iff_simple
#check fullOn_iff
#check fullOn_iff_finrank
#check transversal_iff_fullOn
#check braidingImage_iff
#check braidingImage_injective
#check IsBraidingSection.unique
#check IsBraidingSection.braiding
#check IsBraidingSection.image_eq
#check forget_equivalence
#check braidingSection
#check imageSubcategory_property
#check braidingEquiv

-- Theorem 4.1 and the crossing on a matched pair (Remark 4.2).
#check Subgrading.combined_mul
#check Subgrading.injective_iff
#check Subgrading.pointed_intersection
#check Subgrading.matched_iff
#check transverse_dimension_iff
#check centerPairs
#check transversal_pairs
#check dimension_pairs
#check spans_iff_join
#check common_pointed
#check braidingData_iff
#check braidingData_congr
#check support_valid
#check nondegenerateBraidingEquiv
#check matched_braiding

-- Section 5. Equation (19), Lemma 5.1, Theorem 5.2 and Example 5.3.
#check BraidingTransport.along
#check BraidingTransport.reverse
#check DoubleTriple.subcategory_fpDim
#check ClosedSimpleClasses.fpDim_comapEquivalence
#check transversal_comap_iff
#check FinitePairing.order
#check FinitePairing.cover
#check GroupIndicator.SubgroupMaps.regular_scalar
#check GroupIndicator.SubgroupMaps.unit_range
#check GroupIndicator.SubgroupMaps.transverse_of_separates
#check GroupIndicator.SubgroupMaps.orbitSum_ne
#check GroupIndicator.SubgroupMaps.transverse_iff
#check GroupIndicator.SubgroupMaps.pairing_row
#check GroupIndicator.SubgroupMaps.pairing_col
#check GroupIndicator.SubgroupMaps.admissible_iff
#check GroupIndicator.SubgroupMaps.morita_unit_iff
#check GroupTheoreticalCategory.centerTriples
#check GroupTheoreticalCategory.triple_transversal
#check GroupTheoreticalCategory.triple_dimension
#check GroupTheoreticalCategory.braidings
#check GroupTheoreticalCategory.no_braiding
#check GroupTheoreticalCategory.no_braiding_simple
#check GroupTheoreticalCategory.moduleBraidings
#check GroupTheoreticalCategory.leftTriples
#check GroupTheoreticalCategory.IsParameter
#check GroupTheoreticalCategory.parameter_iff
#check GroupTheoreticalCategory.full_subgroup_transversal
#check GroupTheoreticalCategory.nikshych
