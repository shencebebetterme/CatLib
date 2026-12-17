/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 23:49:09 +08:00
-/
module

public import CatLib.FusionCategory.Center.ClassifyingBraidings
public import CatLib.FusionCategory.Deligne.Goursat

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
