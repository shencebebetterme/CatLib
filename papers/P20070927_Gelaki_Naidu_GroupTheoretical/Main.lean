/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:37:46 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DoubleCoset
public import CatLib.FusionCategory.Pointed.DoubleCosetSimples
public import CatLib.FusionCategory.Pointed.InvertibleExtension
public import CatLib.FusionCategory.Pointed.NormalizerMultiplier
public import CatLib.FusionCategory.Pointed.DoubleCosetNilpotence
public import CatLib.FusionCategory.Pointed.NormalUniversalGrading
public import CatLib.Models.GradedVec.DoubleCosets
public import CatLib.GroupTheory.Naidu.ScalarCounterexample
public import CatLib.FusionCategory.Pointed.StabilizerOperators
public import CatLib.FusionCategory.Pointed.StabilizerClassification
public import CatLib.FusionCategory.Pointed.StabilizerExtension

/-! # Some properties of group-theoretical categories

Shlomo Gelaki and Deepak Naidu, [arXiv:0709.4326](https://arxiv.org/abs/0709.4326).
See the [guide](README.md) for the hypothesis in Proposition 3.5.
-/

open CatLib CatLib.DoubleCosetSupport CatLib.DoubleCosetGrading

-- Definitions 3.1 and 3.3, Proposition 3.5.
#check DoubleCosetGrading
#check Faithful
#check FullProducts
#check FullProducts.faithful
#check series_le
#check FullProducts.series_eq
#check upper_bound
#check FullProducts.nilpotent_iff
#check neutral_terminates_iff
#check fusion_upper_bound
#check FullProducts.fusion_nilpotent_iff

-- Distinguishing component products from products of simples.
#check coarsen_faithful
#check GradedVec.doubleCosetGrading_faithful
#check S3.different
#check S3.labels
#check S3.square_support
#check S3.not_subnormal
#check GradedVec.point_stabilizer_example

-- Lemma 3.6 and Proposition 3.7.
#check correspondence
#check Closed.adjoint_le_iff
#check subgroup_series
#check trivial_iff
#check nilpotent_iff_subnormal

-- Remark 4.2.
#check quotientGrading
#check quotient_surjective

open CatLib.GroupTheoreticalCategory

-- Theorem 4.1 and Corollary 4.3.
#check hasDegree_iff_hom
#check HasDegree.mul
#check HasDegree.transport
#check hasDegree_tensor_iff
#check HasDegree.unique
#check HasDegree.constituent
#check degree_iff
#check degree_surjective
#check grading_fullProducts
#check grading_faithful
#check GroupTheoreticalCategory.neutral_iff
#check ModuleFunctor.Stabilizer.move_mul
#check ModuleFunctor.Stabilizer.monoidal
#check ModuleFunctor.Stabilizer.full_faithful
#check neutral_copies
#check neutral_embedding
#check neutral_monoidal
#check neutral_linear
#check generatorHom
#check generatorEnd
#check neutral_dimension
#check neutral_equivalence
#check GroupTheoreticalCategory.nilpotent_iff
#check Fitting.sup_nilpotent
#check Fitting.map_fitting_le
#check Fitting.normalClosure_iff
#check FiniteGroupRepresentations.conjugation
#check FiniteGroupRepresentations.simple_adjoint
#check FiniteGroupRepresentations.fixedBy_adjoint
#check FiniteGroupRepresentations.fixedBy_upper
#check FiniteGroupRepresentations.upper_eq_units_iff
#check FiniteGroupRepresentations.nilpotent_iff
#check upperCentral_of_equivalence
#check GroupTheoreticalCategory.central_lower
#check GroupTheoreticalCategory.central_upper
#check GroupTheoreticalCategory.nilpotent_iff_subnormal_nilpotent
#check GroupTheoreticalCategory.nilpotent_iff_normalClosure

-- Theorem 5.1, with the stabilizer multiplier in a normalized basis.
#check exists_supportedHomBasis
#check ProjectiveEndBasis.irreducible
#check ProjectiveEndBasis.iso_of_intertwiner
#check ProjectiveEndBasis.existsUnique_label
#check ProjectiveEndBasis.classify_fibers
#check ProjectiveEndBasis.cocycle
#check ProjectiveEndBasis.normalized
#check GradedVec.SubgroupAlgebra.basis_presentation
#check GradedVec.SubgroupAlgebra.basis_mul
#check LeftActionModules.exists_stabilizer_basis
#check freeAt_simple
#check stabilizerAt_iff
#check exists_projective_basis
#check evaluationEquiv
#check simple_classification

-- Invertible objects in Section 5.
#check simple_right_tensor
#check invertible_iff_simple_right
#check HasDegree.normalizes
#check HasDegree.right_iso
#check HasDegree.finrank_of_invertible
#check invertible_of_finrank
#check invertible_iff_normalizer_lines
#check normalizerHom
#check normalizerHom_eq
#check mem_kernel_iff

-- Characters, translated multipliers, and Theorem 5.2.
#check Bimodule.exists_regularTwist
#check Bimodule.regularTwist_comp
#check GradedVec.SubgroupAlgebra.characterEnd_comp
#check GradedVec.SubgroupAlgebra.characterEnd_bijective
#check characterHom_injective
#check character_range_eq_ker
#check invertibleExtension
#check simple_of_simple_right
#check normalizerHom_range_iff
#check translated_stabilizer
#check exists_translated_multiplier
#check ExtensionH2.quotientAction
#check ExtensionH2.hasQuotientAction
#check ExtensionH2.crossedEquiv
#check invertibleCrossedEquiv
#check invertibleCrossedEquiv_apply

-- Universal grading groups and the splitting in Section 6.
#check ClosedSimpleClasses.universalInclusion
#check ClosedSimpleClasses.universalInclusion_degree
#check ClosedSimpleClasses.universalInclusion_component
#check ClosedSimpleClasses.universalInclusion_injective_iff
#check ClosedSimpleClasses.adjoint_of_strong
#check ClosedSimpleClasses.universalInclusion_injective
#check ClosedSimpleClasses.universalInclusion_range
#check ClosedSimpleClasses.split_universal
#check ClosedSimpleClasses.split_extension
#check FiniteGroupRepresentations.centerEquivAut
#check FiniteGroupRepresentations.universal_aut
#check FiniteGroupRepresentations.universal_center
#check FiniteGroupRepresentations.universal_of_equivalence
#check Bimodule.extension
#check Bimodule.multiply
#check Bimodule.tensorProjection_natural
#check Bimodule.multiply_apply
#check GradedVec.SubgroupAlgebra.inclusion
#check coset_eq
#check coset_invertible
#check coset_unique
#check summand_product_ne_zero
#check coset_summands
#check GroupTheoreticalCategory.quotientGrading
#check quotient_neutral
#check universal_split_of_extension
#check universal_split
#check universal_semidirect

-- Equations (1), (5)–(7). The printed coefficient need not give a character.
#check CatLib.GelakiNaidu.multiplierValue
#check CatLib.GelakiNaidu.printedBeta
#check CatLib.GelakiNaidu.factor
#check CatLib.GelakiNaidu.compatible_iff_character
#check CatLib.GelakiNaidu.Klein.multipliers
#check CatLib.GelakiNaidu.Klein.beta_value
#check CatLib.GelakiNaidu.Klein.printed_product_fails

-- The printed multiplier and a corrected coefficient for arbitrary representatives.
#check CatLib.GelakiNaidu.multiplier_change
#check CatLib.GelakiNaidu.based_mul
#check CatLib.GelakiNaidu.regular_mul
#check CatLib.GelakiNaidu.correctedBeta
#check CatLib.GelakiNaidu.corrected_compatible
#check CatLib.GelakiNaidu.correctedFactor
#check CatLib.GelakiNaidu.scalar_eq
#check CatLib.GelakiNaidu.scalar_one

-- Theorem 5.1 with the specific operators in (2).
#check CatLib.GelakiNaidu.operator
#check CatLib.GelakiNaidu.evaluation_operator
#check CatLib.GelakiNaidu.operator_iso
#check CatLib.GelakiNaidu.operator_one
#check CatLib.GelakiNaidu.operator_comp
#check CatLib.GelakiNaidu.exists_operator_basis
#check CatLib.GelakiNaidu.exists_explicit_basis
#check CatLib.GelakiNaidu.evaluation_label
#check CatLib.GelakiNaidu.simple_classification

-- The corrected Theorem 5.2 on the balanced tensor product and the group of invertible classes.
#check CatLib.GelakiNaidu.pair_left
#check CatLib.GelakiNaidu.pair_right
#check CatLib.GelakiNaidu.pair_balance
#check CatLib.GelakiNaidu.exists_pair_ne_zero
#check CatLib.GelakiNaidu.BasedEigen.mul
#check CatLib.GelakiNaidu.BasedEigen.translate
#check CatLib.GelakiNaidu.acts_iff
#check CatLib.GelakiNaidu.exists_scalar
#check CatLib.GelakiNaidu.ActsBy.product
#check CatLib.GelakiNaidu.scalar_normalizer
#check CatLib.GelakiNaidu.ActsBy.trivializes
#check CatLib.GelakiNaidu.invertible_of_line
#check CatLib.GelakiNaidu.realize_scalar
#check CatLib.GelakiNaidu.ActsBy.iso
#check CatLib.GelakiNaidu.realize_unit
#check CatLib.GelakiNaidu.in_range_iff
#check CatLib.GelakiNaidu.unit_product
#check CatLib.GelakiNaidu.exists_coordinates
#check CatLib.GelakiNaidu.scalar_bijection
#check CatLib.GelakiNaidu.crossed_product
