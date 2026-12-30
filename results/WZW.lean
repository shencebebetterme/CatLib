/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:18:21 +08:00
-/
module

public import CatLib.Models.WZW
public import CatLib.FusionCategory.Unitarity.AssociatorGram

/-! # WZW categories and modular data

Import `CatLib.Modular.WZW` for the all-type theory and `CatLib.Models.WZW`
for concrete categories. We take a simple Dynkin type, the full weight
lattice and a nonnegative integral level. The long roots have norm squared
two. The normalized S-matrix has a positive exponential.

The quantum-group construction gives a modular tensor category in all
four classical series and all five exceptional types at every level.
Its simple labels, dimensions, conformal twists, normalized S-matrix,
duals and fusion multiplicities agree with the WZW formulas. The
comparison with affine modules is a separate question.
-/

open CatLib CatLib.WZW

/-! ## Concrete categories

`W t k` is the category of `quantumModel t k`, including when both
parameters are variables. `model t k` chooses an explicit presentation
in small cases. Both models have `.C`, `.labels`, `.line` and `.twist`.
-/

#check W
#check W .E₈ 2
#check quantumModel
#check quantumModel_labels_vacuum
#check quantumModel_labels_charge
#check quantumModel_qdim
#check quantumModel_normalizedS
#check quantumModel_verlinde_finrank
#check DynkinType.survivingClosed
#check DynkinType.quantum_dimension
#check DynkinType.characters
#check DynkinType.modular
#check model?_eq_some
#check model (.A 2) 1
#check model (.A 2) 3
#check model (.C 3) 2
#check model .G₂ 1
#check Model.rank
#check Model.repIso
#check Model.twist
#check Model.rankOne
#check Model.quantumRankOne
#check Model.quantumE6
#check Model.quantumE6_normalizedS
#check Model.quantumE6_verlinde_finrank
#check Model.quantumE7
#check Model.quantumE7_normalizedS
#check Model.quantumE7_verlinde_finrank
#check Model.quantumE8At
#check Model.quantumE8At_normalizedS
#check Model.quantumE8At_verlinde_finrank
#check Model.quantumF4
#check Model.quantumF4_normalizedS
#check Model.quantumF4_verlinde_finrank
#check Model.quantumG2
#check Model.quantumG2_normalizedS
#check Model.quantumG2_verlinde_finrank
#check Model.quantumA
#check Model.quantumA_normalizedS
#check Model.quantumA_verlinde_finrank
#check Model.quantumB
#check Model.quantumB_normalizedS
#check Model.quantumB_verlinde_finrank
#check Model.quantumD
#check Model.quantumD_normalizedS
#check Model.quantumD_verlinde_finrank
#check Model.quantumC
#check Model.quantumC_normalizedS
#check Model.quantumC_verlinde_finrank
#check Model.ofAlcove
#check Model.quantumSingleton
#check Model.quantumLevelZero
#check Model.quantumE8
#check A1Step.rule
#check A1Step.wall_dimension
#check A1Step.rank
#check A1Step.multiplicity
#check A1Step.finrank_verlinde
#check A1Step.normalizedS
#check A1Step.modular
#check DynkinType.modularOfMultiplicity
#check Model.typeA
#check Model.trivial
#check A1.hopfLink_normalizedS
#check A1.verlinde_finrank
#check ALevelOne.tensorLines
#check ALevelOne.sMatrix_eq
#check A2LevelOne.vectorSquare
#check E8LevelOne.hopfLink_normalizedS
#check G2LevelOne.fundamentalSquare
#check G2LevelOne.verlinde_finrank
#check F4LevelOne.hopfLink_normalizedS
#check F4LevelOne.verlinde_finrank

/-! ## Alcove and Kac–Peterson transform in every finite type -/

#check DynkinType
#check Weight
#check DynkinType.coroot_highestRoot
#check DynkinType.shiftedEquiv
#check DynkinType.affine_reduce
#check DynkinType.normalizedS_apply
#check DynkinType.normalizedS_unitary
#check DynkinType.normalizedS_square
#check DynkinType.normalizedS_vacuum
#check DynkinType.normalizedS_qdim
#check Weight.qdim_pos
#check Weight.twist
#check DynkinType.twistMatrix_pow
#check DynkinType.modularRelation
#check DynkinType.anomaly_norm

/-! ## Verlinde algebra and a multiplicity beyond rank one

Complex structure constants come from the normalized character basis.
The finite Weyl numerator determines the classical multiplicities.
Folding them by the affine action computes intertwiner dimensions in
both realizations. The formula with a supplied decomposition is retained.
-/

#check DynkinType.foldWeightsEquiv
#check DynkinType.characterBasis
#check DynkinType.verlinde_eq
#check DynkinType.verlinde_unit
#check DynkinType.verlinde_assoc
#check DynkinType.verlinde_nat
#check DynkinType.kacWalton
#check Weight.tensorNumerator_expansion
#check Weight.classicalMultiplicity_eq
#check classicalMultiplicity_finrank
#check Weight.affineRacah_finite
#check Weight.rootRacah_coefficient
#check Weight.kacWalton_finsum
#check quantumModel_kacWalton
#check AlcoveQuotient.kacWalton
#check AlcoveQuotient.verlinde
#check DynkinType.balancing
#check A2Adjoint.multiplicity

/-! ## Tensor summands before quotienting

At the standard parameter take sums, duals, tensor products and summands
of alcove modules. The negligible quotient is equivalent to the supported
subcategory of the ambient quotient. Highest-weight existence here uses
the fundamental weights occurring in the given weight.
-/

#check DynkinType.LongestAction.alcoveRibbon
#check DynkinType.LongestAction.alcoveTensor_indecomposable_iff
#check DynkinType.LongestAction.alcoveTensor_dim_ne_zero_iff
#check DynkinType.LongestAction.alcoveTensor_negligible_iff
#check DynkinType.LongestAction.exists_indecomposable_at_order
#check DynkinType.exists_weyl
#check DynkinType.weylModule_universal
#check DynkinType.IsWeylModule.indecomposable
#check DynkinType.weylModule_levelBound_iff
#check DynkinType.weylModule_iso_integrable
#check DynkinType.LevelBound.bothFiltrations
#check DynkinType.LongestAction.survivor_bothFiltrations
#check exists_weyl_retract
#check filteredComparison_equivalence
#check alcoveQuotient_modular
#check alcoveComparison
#check alcoveComparison_twist
#check alcoveQuotientLabels
#check AlcoveQuotient.normalizedS

/-! ## Positive forms and tensor products

The comparison preserves the chosen adjoints and the original ribbon
traces. On an object presentation the dagger respects binary tensor
products and the braiding, twist and unit constraints are unitary.
Associator unitarity is a separate condition.
-/

#check quantumModel_exists_dagger_forms_positive
#check alcoveComparison_exists_dagger
#check quantumModel_hasBinaryDagger
#check alcoveQuotient_hasBinaryDagger
#check quantumModel_hasStrictLeftDagger
#check alcoveQuotient_hasStrictLeftDagger
#check CatLib.DaggerCategory.gramDet_associator_of_unitary
#check CatLib.Strictification.gramDet_append_letter
#check CatLib.Strictification.tensor_powers_letter_adj

/-! ## Quantum groups and highest vectors -/

#check DynkinType.quantumDatum
#check DynkinType.restricted
#check DynkinType.restricted_hasBijectiveAntipode
#check DynkinType.toRestrictedBialgHom
#check DynkinType.representationCategory
#check DynkinType.GradedRep
#check DynkinType.dividedPowers_eventually_zero
#check DynkinType.WeightModules
#check DynkinType.weightTensorCategory
#check DynkinType.weightPivotal
#check DynkinType.weightPivotalTrace
#check DynkinType.weightPivotalDim_eq_qdim
#check QuantumGroup.Lusztig.dp_straightening
#check QuantumGroup.Lusztig.triangularSpan_eq_top
#check Weight.highestQuotient
#check Weight.highestHomEquiv
#check Weight.highestQuotientVacuumIso
#check Weight.highestVector_cyclic_negative
#check Weight.highestVector_binomial
#check Weight.lowering_eq_zero_iff
#check Weight.highest_string_independent
#check Weight.realizable_classical
#check Weight.realizable_E₆
#check Weight.realizable_E₇
#check Weight.realizable_G₂
#check Weight.realizable_F₄
#check Weight.realizable_E₈
#check Weight.realizable
#check Weight.highestVector_ne_zero
#check Weight.alcoveModule
#check Weight.alcoveModule_integral
#check Weight.alcoveVector_highest
#check Weight.alcoveProjection_surjective
#check Weight.alcoveModule_iso_iff
#check Weight.alcoveModule_hom_eq_zero
#check Weight.alcoveClasses
#check Weight.alcoveRepresentationClasses
#check Weight.alcoveRepresentation_iso_iff
#check QuantumGroup.Lusztig.coproduct_toralBinomial
#check QuantumGroup.Lusztig.TypeOne.fullyFaithful
#check QuantumGroup.Lusztig.TypeOne.forget_tensor
#check DynkinType.typeOneTensorCategory
#check DynkinType.typeOneSphericalCategory
#check Weight.integrableModule
#check Weight.integrableClasses
#check Weight.quantumReflection
#check QuantumGroup.Lusztig.WeightModule.Weyl.equiv
#check QuantumGroup.Lusztig.WeightModule.Weyl.conj_pos
#check QuantumGroup.Lusztig.WeightModule.Weyl.conj_neg
#check QuantumGroup.Lusztig.WeightModule.Weyl.conj_dp
#check QuantumGroup.Lusztig.WeightModule.Weyl.conj_uniform
#check QuantumGroup.Lusztig.WeightModule.Weyl.coboundary
#check QuantumGroup.Lusztig.WeightModule.Weyl.factors_eq
#check DynkinType.longestWord_length
#check Weight.longestFactors_highest
#check DynkinType.longest_opposition
#check DynkinType.longestSwap_highest
#check DynkinType.longestCrossing_A1
#check QuantumGroup.Lusztig.Edge.offImage_comm
#check DynkinType.edgeTransfers
#check DynkinType.word_eq
#check DynkinType.longestAction
#check DynkinType.longestAction_simply_laced
#check DynkinType.LongestAction.cactus
#check DynkinType.LongestAction.good
#check Weight.highest_lowest_cyclic
#check Weight.simpleModule
#check Weight.simpleProjection_surjective
#check Weight.highest_line
#check Weight.existsUnique_topIso
#check Weight.simpleModule_iso_iff
#check Weight.classicalSimpleClasses
#check Weight.isIso_simpleProjection_A1
#check Weight.simpleModule_A1_pivotalDim
#check DynkinType.pivotal
#check DynkinType.pivotalTrace_weightBasis
#check DynkinType.HasWeylCharacter
#check DynkinType.pivotalDim_eq_qdim

/-! ## Minuscule modules and the Pieri rule

With one minuscule input the Verlinde coefficient is zero or one.
For two minuscule inputs, a coefficient of one is equivalent to
occurrence as a simple subquotient in the graded category.
-/

#check Weight.minuscule_iff
#check Weight.minusculeModule
#check Weight.minuscule_hasWeylCharacter
#check Weight.minuscule_pivotalDim
#check Weight.verlinde_minuscule
#check Weight.verlinde_minuscule_pair_iff

/-! ## Operators for the R-matrix

The Cartan operator and individual simple-root factors act on the
underlying tensor spaces. The longest word gives a braiding on a tensor
subcategory of the type-one modules containing every alcove line.
-/
#check DynkinType.cartanFactor_apply
#check DynkinType.cartanPhase_shift
#check DynkinType.cartanPhase_square
#check DynkinType.cartanFactor_natural
#check DynkinType.cartanFactor_conj_left
#check DynkinType.cartanFactor_conj_right
#check QuantumGroup.Lusztig.WeightModule.simpleRootFactor
#check QuantumGroup.Lusztig.WeightModule.simpleRootFactor_highest
#check QuantumGroup.Lusztig.WeightModule.simpleRootFactor_naturality
#check DynkinType.rootFactor_action
#check DynkinType.simpleRootFactor_intertwines
#check DynkinType.rootSwap_dp
#check DynkinType.rootCrossing_natural
#check DynkinType.crossingA1
#check DynkinType.rootSwap_forward
#check DynkinType.rootSwap_reverse
#check DynkinType.braidingA1
#check DynkinType.HighestBraiding
#check DynkinType.highestBraidingA1
#check DynkinType.drinfeld_highest
#check Weight.twist_eq_phases
#check Weight.alcoveModule_twist
#check DynkinType.RibbonAmbientA1
#check Weight.alcoveRibbonClassesA1
#check Weight.alcoveRibbonA1_dimension
#check Weight.alcoveRibbonA1_twist
#check DynkinType.projected_semisimple_A1
#check Weight.projectedAlcoveClassesA1
#check Weight.projectedAlcoveA1_dimension
#check Weight.projectedAlcoveA1_twist
#check DynkinType.weightPivotal_isTraceSpherical
#check DynkinType.weightPivotal_isSpherical
#check DynkinType.weightSphericalCategory
#check DynkinType.weightPivotal_isSpherical_rankOne

/-! ## The longest crossing, ribbon quotient and modular category -/

#check DynkinType.actualCharacterMatrix_isUnit
#check Weight.actualCharacter_separates
#check Weight.extension_split
#check DynkinType.LevelBound.simple
#check DynkinType.LevelBound.decomposition
#check Weight.tensor_decomposition
#check Weight.proj_monodromy
#check DynkinType.partial_apply
#check Weight.HasAlcoveCharacter
#check Weight.hasAlcoveCharacter_of_minuscule
#check DynkinType.LongestAction.line_twist
#check DynkinType.LongestAction.loop_integrable
#check DynkinType.LongestAction.hopfLink_actual
#check DynkinType.LongestAction.hopfLink_symm
#check DynkinType.LongestAction.hopfLink
#check DynkinType.LongestAction.projected_semisimple
#check DynkinType.LongestAction.projectedAlcoveClasses
#check DynkinType.LongestAction.projectedAlcove_twist
#check DynkinType.LongestAction.TensorClosed
#check DynkinType.LongestAction.TensorClosed.of_split
#check DynkinType.LongestAction.TensorClosed.modular
#check DynkinType.LongestAction.TensorClosed.normalizedS
#check DynkinType.LongestAction.TensorClosed.labels_charge
#check DynkinType.LongestAction.TensorClosed.verlinde_finrank

/-! ## Closed alcove and tensor generators -/

#check Weight.tensor_decomposition_closed
#check DynkinType.LongestAction.dimension_nonzero
#check DynkinType.LongestAction.SurvivingClosed.modular
#check DynkinType.LongestAction.SurvivingClosed.characters
#check DynkinType.LongestAction.SurvivingClosed.alcove_labels_charge
#check DynkinType.compare_probes
#check DynkinType.probeSpace_separates
#check TypeA.vector_difference
#check TypeA.closed
#check TypeA.characters
#check TypeC.exterior_character
#check TypeC.vector_difference
#check TypeC.closed
#check TypeC.characters
#check TypeB.vector_verlinde_all
#check TypeB.vector_difference
#check TypeB.closed
#check TypeB.characters
#check TypeD.vector_difference
#check TypeD.closed
#check TypeD.characters
#check DynkinType.closed_balancing
#check DynkinType.twist_tests
#check TypeG.vector_verlinde_all
#check TypeG.closed
#check TypeG.characters
#check TypeE6.all_rows
#check TypeE6.closed
#check TypeE6.characters
#check TypeE7.all_rows
#check TypeE7.closed
#check TypeE7.characters
#check TypeE8.adjoint_verlinde_all
#check TypeE8.all_rows
#check TypeE8.closed
#check TypeE8.characters
#check TypeF.vector_verlinde_all
#check TypeF.all_rows
#check TypeF.closed
#check TypeF.characters

/-! ## Comparing other ribbon categories with the WZW data

In a ribbon fusion category the normalized Hopf-link matrix determines
quantum dimensions, duals and fusion multiplicities. Conversely, balancing
recovers the matrix from the twists, dimensions and tensor multiplicities.
The ambient trace calculation allows a negligible complement in each product.
-/

#check DynkinType.characterBasis_categorical
#check DynkinType.categorical_qdim
#check DynkinType.categorical_verlinde
#check DynkinType.categorical_charge
#check DynkinType.normalizedS_of_multiplicity
#check DynkinType.isModular_of_multiplicity
#check TensorSplit
#check hopfLink_of_split

-- The order-two current and the positive category of local modules for sp₆ at level 4.
#check CatLib.WZW.quantumModel_positive
#check CatLib.WZW.SymplecticFour.vector_fusion
#check CatLib.WZW.SymplecticFour.two_lt_fpDim
#check CatLib.WZW.SymplecticFour.J_square
#check CatLib.WZW.SymplecticFour.J_tensor
#check CatLib.WZW.SymplecticFour.J_twist
#check CatLib.WZW.SymplecticFour.regular_etale
#check CatLib.WZW.SymplecticFour.witt_E
#check CatLib.WZW.SymplecticFour.E_positive
#check CatLib.WZW.SymplecticFour.E_invertible
#check CatLib.WZW.SymplecticFour.E_unique
#check CatLib.WZW.SymplecticFour.dim_eq
#check CatLib.WZW.SymplecticFour.S_dimension
#check CatLib.WZW.SymplecticFour.S_signature
#check CatLib.WZW.SymplecticFour.S_charge
#check CatLib.WZW.SymplecticFour.twist_eq_one_iff
#check CatLib.WZW.SymplecticFour.etale_support
#check CatLib.WZW.SymplecticFour.adjointCarrier_half
#check CatLib.WZW.SymplecticFour.adjointCarrier_etale
#check CatLib.WZW.SymplecticFour.class_eq_ising_of_etale
#check CatLib.WZW.SymplecticFour.adjointCarrier_finrank
#check CatLib.WZW.SymplecticFour.Branching.vacuum_eq
#check CatLib.WZW.SymplecticFour.Branching.multiplicity
#check CatLib.WZW.SymplecticFour.Branching.etale_on_carrier_iff
#check CatLib.WZW.SymplecticFour.extension_iso_adjointCarrier
#check CatLib.WZW.SymplecticFour.adjoint_etale_of_product
#check CatLib.WZW.SymplecticFour.adjoint_etale_of_not_anisotropic
#check CatLib.WZW.SymplecticFour.class_eq_ising_iff_not_anisotropic

-- The spin construction of the adjoint algebra in W(sp₆,4).
#check CatLib.WZW.SymplecticFour.Spin.spectrum
#check CatLib.WZW.SymplecticFour.Spin.skein
#check CatLib.WZW.SymplecticFour.Spin.path_relation
#check CatLib.WZW.SymplecticFour.Spin.spin_quotient
#check CatLib.WZW.SymplecticFour.adjointAlgebra
#check CatLib.WZW.SymplecticFour.adjointAlgebra_etale
#check CatLib.WZW.SymplecticFour.class_eq_ising
#check CatLib.Ising.model21_class

#check quantumModel_invariant_iff
#check quantumModel_invariant_ncard
#check A1.invariant_iff_ade
#check A1.invariant_ncard
#check A1.quantum_invariant_iff_ade
#check A1.quantum_invariant_ncard

/-! ## Orthogonal level two

For SO(2n+1)₂, `odd_labels` includes the A₁ level-four endpoint.
The two spin labels are the right summand. For any object, including
either spin, apply `PropertyF.finite_multiplicities` to obtain finite
image and `PropertyF.nonuniversal` to restrict to an invariant subspace.
-/

#check WZW.Metaplectic.odd_labels
#check WZW.Metaplectic.odd_propertyF
#check TypeB.LevelTwo.propertyF
#check TypeD.LevelTwo.propertyF
#check ArtinBraid.PropertyF.finite_multiplicities
#check ArtinBraid.PropertyF.nonuniversal
