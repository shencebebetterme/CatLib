/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:37:48 +08:00
-/
import CatLib.FusionCategory.Grading.DoubleCoset
import CatLib.FusionCategory.Pointed.DoubleCosetSimples
import CatLib.FusionCategory.Pointed.InvertibleExtension
import CatLib.FusionCategory.Pointed.NormalizerMultiplier
import CatLib.FusionCategory.Pointed.DoubleCosetNilpotence
import CatLib.FusionCategory.Pointed.NormalUniversalGrading
import CatLib.Models.GradedVec.DoubleCosets
import CatLib.GroupTheory.Naidu.ScalarCounterexample
import CatLib.FusionCategory.Pointed.StabilizerOperators
import CatLib.FusionCategory.Pointed.StabilizerClassification
import CatLib.FusionCategory.Pointed.StabilizerExtension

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

-- Theorem 4.1 and Corollary 4.3.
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
#print axioms ModuleFunctor.Stabilizer.move_mul
#print axioms ModuleFunctor.Stabilizer.monoidal
#print axioms ModuleFunctor.Stabilizer.full_faithful
#print axioms neutral_copies
#print axioms neutral_embedding
#print axioms neutral_monoidal
#print axioms neutral_linear
#print axioms generatorHom
#print axioms generatorEnd
#print axioms neutral_dimension
#print axioms neutral_equivalence
#print axioms GroupTheoreticalCategory.nilpotent_iff
#print axioms Fitting.sup_nilpotent
#print axioms Fitting.map_fitting_le
#print axioms Fitting.normalClosure_iff
#print axioms FiniteGroupRepresentations.conjugation
#print axioms FiniteGroupRepresentations.simple_adjoint
#print axioms FiniteGroupRepresentations.fixedBy_adjoint
#print axioms FiniteGroupRepresentations.fixedBy_upper
#print axioms FiniteGroupRepresentations.upper_eq_units_iff
#print axioms FiniteGroupRepresentations.nilpotent_iff
#print axioms upperCentral_of_equivalence
#print axioms GroupTheoreticalCategory.central_lower
#print axioms GroupTheoreticalCategory.central_upper
#print axioms GroupTheoreticalCategory.nilpotent_iff_subnormal_nilpotent
#print axioms GroupTheoreticalCategory.nilpotent_iff_normalClosure

-- Theorem 5.1, with the stabilizer multiplier in a normalized basis.
#print axioms exists_supportedHomBasis
#print axioms ProjectiveEndBasis.irreducible
#print axioms ProjectiveEndBasis.iso_of_intertwiner
#print axioms ProjectiveEndBasis.existsUnique_label
#print axioms ProjectiveEndBasis.classify_fibers
#print axioms ProjectiveEndBasis.cocycle
#print axioms ProjectiveEndBasis.normalized
#print axioms GradedVec.SubgroupAlgebra.basis_presentation
#print axioms GradedVec.SubgroupAlgebra.basis_mul
#print axioms LeftActionModules.exists_stabilizer_basis
#print axioms freeAt_simple
#print axioms stabilizerAt_iff
#print axioms exists_projective_basis
#print axioms evaluationEquiv
#print axioms simple_classification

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

-- Universal grading groups and the splitting in Section 6.
#print axioms ClosedSimpleClasses.universalInclusion
#print axioms ClosedSimpleClasses.universalInclusion_degree
#print axioms ClosedSimpleClasses.universalInclusion_component
#print axioms ClosedSimpleClasses.universalInclusion_injective_iff
#print axioms ClosedSimpleClasses.adjoint_of_strong
#print axioms ClosedSimpleClasses.universalInclusion_injective
#print axioms ClosedSimpleClasses.universalInclusion_range
#print axioms ClosedSimpleClasses.split_universal
#print axioms ClosedSimpleClasses.split_extension
#print axioms FiniteGroupRepresentations.centerEquivAut
#print axioms FiniteGroupRepresentations.universal_aut
#print axioms FiniteGroupRepresentations.universal_center
#print axioms FiniteGroupRepresentations.universal_of_equivalence
#print axioms Bimodule.extension
#print axioms Bimodule.multiply
#print axioms Bimodule.tensorProjection_natural
#print axioms Bimodule.multiply_apply
#print axioms GradedVec.SubgroupAlgebra.inclusion
#print axioms coset_eq
#print axioms coset_invertible
#print axioms coset_unique
#print axioms summand_product_ne_zero
#print axioms coset_summands
#print axioms GroupTheoreticalCategory.quotientGrading
#print axioms quotient_neutral
#print axioms universal_split_of_extension
#print axioms universal_split
#print axioms universal_semidirect

-- Equations (1), (5)–(7). The printed coefficient need not give a character.
#print axioms CatLib.GelakiNaidu.multiplierValue
#print axioms CatLib.GelakiNaidu.printedBeta
#print axioms CatLib.GelakiNaidu.factor
#print axioms CatLib.GelakiNaidu.compatible_iff_character
#print axioms CatLib.GelakiNaidu.Klein.multipliers
#print axioms CatLib.GelakiNaidu.Klein.beta_value
#print axioms CatLib.GelakiNaidu.Klein.printed_product_fails

-- The printed multiplier and a corrected coefficient for arbitrary representatives.
#print axioms CatLib.GelakiNaidu.multiplier_change
#print axioms CatLib.GelakiNaidu.based_mul
#print axioms CatLib.GelakiNaidu.regular_mul
#print axioms CatLib.GelakiNaidu.correctedBeta
#print axioms CatLib.GelakiNaidu.corrected_compatible
#print axioms CatLib.GelakiNaidu.correctedFactor
#print axioms CatLib.GelakiNaidu.scalar_eq
#print axioms CatLib.GelakiNaidu.scalar_one

-- Theorem 5.1 with the specific operators in (2).
#print axioms CatLib.GelakiNaidu.operator
#print axioms CatLib.GelakiNaidu.evaluation_operator
#print axioms CatLib.GelakiNaidu.operator_iso
#print axioms CatLib.GelakiNaidu.operator_one
#print axioms CatLib.GelakiNaidu.operator_comp
#print axioms CatLib.GelakiNaidu.exists_operator_basis
#print axioms CatLib.GelakiNaidu.exists_explicit_basis
#print axioms CatLib.GelakiNaidu.evaluation_label
#print axioms CatLib.GelakiNaidu.simple_classification

-- The corrected Theorem 5.2 on the balanced tensor product and the group of invertible classes.
#print axioms CatLib.GelakiNaidu.pair_left
#print axioms CatLib.GelakiNaidu.pair_right
#print axioms CatLib.GelakiNaidu.pair_balance
#print axioms CatLib.GelakiNaidu.exists_pair_ne_zero
#print axioms CatLib.GelakiNaidu.BasedEigen.mul
#print axioms CatLib.GelakiNaidu.BasedEigen.translate
#print axioms CatLib.GelakiNaidu.acts_iff
#print axioms CatLib.GelakiNaidu.exists_scalar
#print axioms CatLib.GelakiNaidu.ActsBy.product
#print axioms CatLib.GelakiNaidu.scalar_normalizer
#print axioms CatLib.GelakiNaidu.ActsBy.trivializes
#print axioms CatLib.GelakiNaidu.invertible_of_line
#print axioms CatLib.GelakiNaidu.realize_scalar
#print axioms CatLib.GelakiNaidu.ActsBy.iso
#print axioms CatLib.GelakiNaidu.realize_unit
#print axioms CatLib.GelakiNaidu.in_range_iff
#print axioms CatLib.GelakiNaidu.unit_product
#print axioms CatLib.GelakiNaidu.exists_coordinates
#print axioms CatLib.GelakiNaidu.scalar_bijection
#print axioms CatLib.GelakiNaidu.crossed_product
