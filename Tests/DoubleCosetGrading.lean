/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:37:48 +08:00
-/
import CatLib.FusionCategory.Grading.DoubleCoset
import CatLib.FusionCategory.Pointed.InvertibleExtension
import CatLib.FusionCategory.Pointed.NormalizerMultiplier
import CatLib.Models.GradedVec.DoubleCosets

/-! # Double-coset series and full products -/

open CatLib CatLib.DoubleCosetSupport CatLib.DoubleCosetGrading

-- Definitions 3.1 and 3.3, Proposition 3.5.
#print axioms DoubleCosetGrading
#print axioms Faithful
#print axioms FullProducts
#print axioms FullProducts.faithful
#print axioms series_le
#print axioms FullProducts.series_eq
#print axioms upper_bound
#print axioms FullProducts.nilpotent_iff
#print axioms neutral_terminates_iff
#print axioms fusion_upper_bound
#print axioms FullProducts.fusion_nilpotent_iff

-- Distinguishing component products from products of simples.
#print axioms coarsen_faithful
#print axioms GradedVec.doubleCosetGrading_faithful
#print axioms S3.different
#print axioms S3.labels
#print axioms S3.square_support
#print axioms S3.not_subnormal
#print axioms GradedVec.point_stabilizer_example

-- Lemma 3.6 and Proposition 3.7.
#print axioms correspondence
#print axioms Closed.adjoint_le_iff
#print axioms subgroup_series
#print axioms trivial_iff
#print axioms nilpotent_iff_subnormal

-- Remark 4.2.
#print axioms quotientGrading
#print axioms quotient_surjective

open CatLib.GroupTheoreticalCategory

-- Theorem 4.1 and the neutral-component version of Corollary 4.3.
#print axioms hasDegree_iff_hom
#print axioms HasDegree.mul
#print axioms HasDegree.transport
#print axioms hasDegree_tensor_iff
#print axioms HasDegree.unique
#print axioms HasDegree.constituent
#print axioms degree_iff
#print axioms degree_surjective
#print axioms grading_fullProducts
#print axioms grading_faithful
#print axioms GroupTheoreticalCategory.neutral_iff
#print axioms GroupTheoreticalCategory.nilpotent_iff

-- Invertible objects in Section 5.
#print axioms simple_right_tensor
#print axioms invertible_iff_simple_right
#print axioms HasDegree.normalizes
#print axioms HasDegree.right_iso
#print axioms HasDegree.finrank_of_invertible
#print axioms invertible_of_finrank
#print axioms invertible_iff_normalizer_lines
#print axioms normalizerHom
#print axioms normalizerHom_eq
#print axioms mem_kernel_iff

-- Characters, translated multipliers, and Theorem 5.2.
#print axioms Bimodule.exists_regularTwist
#print axioms Bimodule.regularTwist_comp
#print axioms GradedVec.SubgroupAlgebra.characterEnd_comp
#print axioms GradedVec.SubgroupAlgebra.characterEnd_bijective
#print axioms characterHom_injective
#print axioms character_range_eq_ker
#print axioms invertibleExtension
#print axioms simple_of_simple_right
#print axioms normalizerHom_range_iff
#print axioms translated_stabilizer
#print axioms exists_translated_multiplier
#print axioms ExtensionH2.quotientAction
#print axioms ExtensionH2.hasQuotientAction
#print axioms ExtensionH2.crossedEquiv
#print axioms invertibleCrossedEquiv
#print axioms invertibleCrossedEquiv_apply
