/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:41:02 +08:00
-/
module

public import CatLib.Modular.Transitive.Classification
public import CatLib.FusionCategory.FusionChannels.GeneratorRecognition
public import CatLib.Models.SlTwo.TadpoleRecognition
public import CatLib.Modular.Transitive.RibbonClassification
public import CatLib.Modular.Transitive.Enumeration
public import CatLib.Modular.Transitive.SuperSplit
public import CatLib.Modular.Transitive.SuperTannakian
public import CatLib.Modular.Transitive.SuperRelativeProduct
public import CatLib.Modular.Transitive.Nonsplit

/-! # Modular categories with transitive Galois actions

Siu-Hung Ng, Yilong Wang and Qing Zhang, arXiv:2007.01366v3.
Section 6 includes a ribbon classification with the actual even SU(2) models
for categories with small morphism spaces.
-/

open CatLib CatLib.Transitive

-- Section 3. The regular orbit and the dimension field.
#check Transitive.Action
#check CharacterOrbit.full
#check CharacterOrbit.independent
#check Action.perron
#check Action.independent_dimension
#check Action.independent
#check Action.self_dual
#check Action.regular
#check Action.dimension_injective
#check Action.squares
#check Action.field
#check Action.degree
#check Action.matrix_field
#check Action.matrix_unit
#check Action.inverse_dimension
#check Action.invertible
#check Independent.integral_trivial
#check Independent.subcategory
#check Independent.symmetric
#check Independent.nondegenerate
#check Action.no_weak
#check action_iff
#check Action.subcategory

-- Theorem 3.11. Internal prime factors and multiplication.
#check Independent.split
#check Independent.perfect_prime
#check Independent.separates
#check Independent.generated
#check Action.factorization
#check Action.canonical
#check Action.product
#check Action.splitLabels
#check multiplication_equivalence

-- Section 4. The even table at an odd level.
#check SlTwo.evenTable_laws
#check SlTwo.evenTable_fpDim
#check even_character
#check EvenData.action

-- Section 5. A proof using the square-zero layer and local determinants.
#check Action.shift
#check Action.charge_period
#check Action.fixed_charge
#check Action.level_coprime
#check Action.short_spectrum
#check TranslationSpectrum.quadratic
#check TranslationSpectrum.curve
#check TranslationSpectrum.obstruction
#check Action.level_squarefree
#check Action.galois_diagonal
#check Action.fiber_iff
#check Action.fiber_move
#check Action.vacuum_fixed
#check TranslationSpectrum.System.bound
#check TranslationSpectrum.System.cycle
#check TranslationSpectrum.cyclic_det
#check TranslationSpectrum.System.determinant_test
#check TranslationSpectrum.System.local_sign
#check TranslationSpectrum.signs
#check Action.vacuum_twist
#check Action.twist_injective
#check Action.minimal
#check Action.irreducible

-- Section 6. Prime level and recovery from the split trace equations.
#check TranslationSpectrum.System.rectangle
#check Action.no_rectangle
#check Action.prime_level
#check PrimeFourier.minor
#check PrimeFourier.vanish
#check PrimeFourier.unique
#check Action.frequencies
#check Action.split_trace
#check Action.sine_diagonal
#check Action.trace_twice
#check Action.global_sine
#check Action.sine_row
#check SquareLabels.alcove
#check Transitive.recover
#check even_comparison
#check EvenData
#check Action.even_data
#check Action.factor_model
#check Action.factor_support
#check Action.distinct_levels
#check Modeled.local_move
#check glued
#check Transitive.classification

-- Recognition via powers of a self-dual generator, for Lemma 4.2.
#check TensorLink
#check TensorLink.value_tensor
#check TensorLink.μ_mul
#check TensorLink.Pairs.braiding
#check TensorLink.Dual.slide
#check TensorLink.Dual.square
#check TensorLink.Cross.powers
#check TensorLink.oneNew_full
#check TensorLink.Dual.full
#check TensorLink.extend
#check TensorLink.of_cover
#check TensorLink.recognition

-- Tadpole graph and ribbon recognition.
#check SlTwo.Tadpole.even_top
#check SlTwo.Tadpole.Graph.oneNew
#check SlTwo.Tadpole.Graph.covers
#check SlTwo.Tadpole.edges
#check SlTwo.Tadpole.Edges.ratio
#check SlTwo.Tadpole.match_of_dim
#check SlTwo.Tadpole.Edges.link
#check SlTwo.Tadpole.Edges.dual
#check SlTwo.Tadpole.Alcove.eigen_eq
#check SlTwo.Tadpole.Alcove.braided
#check SlTwo.Tadpole.Alcove.ribbon

-- Theorems 6.4 and 6.5 with the concrete even SU(2) category.
#check phase_conjugate
#check phase_dimension
#check phase_twist
#check even_independent
#check even_dim
#check even_twist
#check SlTwo.Tadpole.Alcove.conjugate
#check EvenModel
#check EvenData.ribbon
#check Action.ribbon_prime
#check EvenModel.action
#check prime_iff
#check factor_iff
#check ribbon_classification

-- Theorem 6.4. Enumeration by primitive roots of the prime twist order.
#check even_prime
#check even_prime_action
#check EvenData.parameter
#check Profile.primitive
#check Profile.realizes
#check Profile.same_labels
#check Profile.equivalent_iff
#check realized_iff
#check parameter_count

-- Section 7. Reduced rows, the dimension field and split classification.
#check SuperAction
#check OddLine.ofCenter
#check OddLine.free
#check OddLine.sign
#check OddLine.orthogonal
#check OddLine.labels
#check OddLine.norm_row
#check OddLine.same_row
#check Moves.link
#check Moves.row
#check Moves.orbit_squares
#check Moves.degree
#check Moves.regular
#check Moves.exhaustive
#check Moves.field
#check Moves.matrix_field
#check Moves.matrix_unit
#check Moves.integral_square
#check Moves.subcategory
#check SuperAction.symmetric
#check SuperAction.center_le
#check SuperAction.split
#check SuperAction.sub_modular
#check SuperAction.sub_super
#check split_iff
#check split_classification

-- Theorem 7.6(iii), including arbitrary braided embeddings.
#check SuperAction.no_tannakian

-- Theorem 7.13. Relative prime factors and inequivalence.
#check SuperCenter.transparent_support
#check SuperCenter.simple_mixed
#check SuperCenter.projective
#check SSimple
#check SuperAction.invertible
#check SuperAction.adjoint
#check SuperAction.separates
#check SFactorization
#check SuperAction.generated
#check SuperAction.factors
#check SuperAction.complete
#check SuperAction.unique
#check SuperAction.le_of_embedding
#check SuperAction.inequivalent
#check Complementary
#check SuperAction.relative
#check SuperAction.complement
#check SuperAction.remove
#check SuperAction.decomposition
#check SuperAction.product

-- Propositions 7.14 and 7.15. The nonsplit even SU(2) family.
#check EvenRows.normalized
#check EvenRows.test
#check EvenRows.criterion
#check EvenRows.moves_iff
#check even_moves
#check EvenRows.generate
#check EvenRows.nonsplit
#check EvenRows.ends
#check slight_of_line
#check Profile.matrix
#check Profile.orbit
#check Profile.center
#check Profile.slight
#check Profile.s_simple
#check Profile.nonsplit
#check Profile.super_iff
#check even_conjugate
#check NonsplitSeries
#check nonsplit_family
#check nonsplit_power
