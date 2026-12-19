/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 03:41:02 +08:00
-/
module

import CatLib.Modular.Transitive.Classification
import CatLib.FusionCategory.FusionChannels.GeneratorRecognition
import CatLib.Models.SlTwo.TadpoleRecognition
import CatLib.Modular.Transitive.RibbonClassification
import CatLib.Modular.Transitive.Enumeration
import CatLib.Modular.Transitive.SuperSplit
import CatLib.Modular.Transitive.SuperTannakian
import CatLib.Modular.Transitive.SuperRelativeProduct
import CatLib.Modular.Transitive.Nonsplit

/-! # Modular categories with transitive Galois actions

Siu-Hung Ng, Yilong Wang and Qing Zhang, arXiv:2007.01366v3.
Section 6 includes a ribbon classification with the actual even SU(2) models
for categories with small morphism spaces.
-/

open CatLib CatLib.Transitive

-- Section 3. The regular orbit and the dimension field.
#print axioms Transitive.Action
#print axioms CharacterOrbit.full
#print axioms CharacterOrbit.independent
#print axioms Action.perron
#print axioms Action.independent_dimension
#print axioms Action.independent
#print axioms Action.self_dual
#print axioms Action.regular
#print axioms Action.dimension_injective
#print axioms Action.squares
#print axioms Action.field
#print axioms Action.degree
#print axioms Action.matrix_field
#print axioms Action.matrix_unit
#print axioms Action.inverse_dimension
#print axioms Action.invertible
#print axioms Independent.integral_trivial
#print axioms Independent.subcategory
#print axioms Independent.symmetric
#print axioms Independent.nondegenerate
#print axioms Action.no_weak
#print axioms action_iff
#print axioms Action.subcategory

-- Theorem 3.11. Internal prime factors and multiplication.
#print axioms Independent.split
#print axioms Independent.perfect_prime
#print axioms Independent.separates
#print axioms Independent.generated
#print axioms Action.factorization
#print axioms Action.canonical
#print axioms Action.product
#print axioms Action.splitLabels
#print axioms multiplication_equivalence

-- Section 4. The even table at an odd level.
#print axioms SlTwo.evenTable_laws
#print axioms SlTwo.evenTable_fpDim
#print axioms even_character
#print axioms EvenData.action

-- Section 5. A proof using the square-zero layer and local determinants.
#print axioms Action.shift
#print axioms Action.charge_period
#print axioms Action.fixed_charge
#print axioms Action.level_coprime
#print axioms Action.short_spectrum
#print axioms TranslationSpectrum.quadratic
#print axioms TranslationSpectrum.curve
#print axioms TranslationSpectrum.obstruction
#print axioms Action.level_squarefree
#print axioms Action.galois_diagonal
#print axioms Action.fiber_iff
#print axioms Action.fiber_move
#print axioms Action.vacuum_fixed
#print axioms TranslationSpectrum.System.bound
#print axioms TranslationSpectrum.System.cycle
#print axioms TranslationSpectrum.cyclic_det
#print axioms TranslationSpectrum.System.determinant_test
#print axioms TranslationSpectrum.System.local_sign
#print axioms TranslationSpectrum.signs
#print axioms Action.vacuum_twist
#print axioms Action.twist_injective
#print axioms Action.minimal
#print axioms Action.irreducible

-- Section 6. Prime level and recovery from the split trace equations.
#print axioms TranslationSpectrum.System.rectangle
#print axioms Action.no_rectangle
#print axioms Action.prime_level
#print axioms PrimeFourier.minor
#print axioms PrimeFourier.vanish
#print axioms PrimeFourier.unique
#print axioms Action.frequencies
#print axioms Action.split_trace
#print axioms Action.sine_diagonal
#print axioms Action.trace_twice
#print axioms Action.global_sine
#print axioms Action.sine_row
#print axioms SquareLabels.alcove
#print axioms Transitive.recover
#print axioms even_comparison
#print axioms EvenData
#print axioms Action.even_data
#print axioms Action.factor_model
#print axioms Action.factor_support
#print axioms Action.distinct_levels
#print axioms Modeled.local_move
#print axioms glued
#print axioms Transitive.classification

-- Recognition via powers of a self-dual generator, for Lemma 4.2.
#print axioms TensorLink
#print axioms TensorLink.value_tensor
#print axioms TensorLink.μ_mul
#print axioms TensorLink.Pairs.braiding
#print axioms TensorLink.Dual.slide
#print axioms TensorLink.Dual.square
#print axioms TensorLink.Cross.powers
#print axioms TensorLink.oneNew_full
#print axioms TensorLink.Dual.full
#print axioms TensorLink.extend
#print axioms TensorLink.of_cover
#print axioms TensorLink.recognition

-- Tadpole graph and ribbon recognition.
#print axioms SlTwo.Tadpole.even_top
#print axioms SlTwo.Tadpole.Graph.oneNew
#print axioms SlTwo.Tadpole.Graph.covers
#print axioms SlTwo.Tadpole.edges
#print axioms SlTwo.Tadpole.Edges.ratio
#print axioms SlTwo.Tadpole.match_of_dim
#print axioms SlTwo.Tadpole.Edges.link
#print axioms SlTwo.Tadpole.Edges.dual
#print axioms SlTwo.Tadpole.Alcove.eigen_eq
#print axioms SlTwo.Tadpole.Alcove.braided
#print axioms SlTwo.Tadpole.Alcove.ribbon

-- Theorems 6.4 and 6.5 with the concrete even SU(2) category.
#print axioms phase_conjugate
#print axioms phase_dimension
#print axioms phase_twist
#print axioms even_independent
#print axioms even_dim
#print axioms even_twist
#print axioms SlTwo.Tadpole.Alcove.conjugate
#print axioms EvenModel
#print axioms EvenData.ribbon
#print axioms Action.ribbon_prime
#print axioms EvenModel.action
#print axioms prime_iff
#print axioms factor_iff
#print axioms ribbon_classification

-- Theorem 6.4. Enumeration by primitive roots of the prime twist order.
#print axioms even_prime
#print axioms even_prime_action
#print axioms EvenData.parameter
#print axioms Profile.primitive
#print axioms Profile.realizes
#print axioms Profile.same_labels
#print axioms Profile.equivalent_iff
#print axioms realized_iff
#print axioms parameter_count

-- Section 7. Reduced rows, the dimension field and split classification.
#print axioms SuperAction
#print axioms OddLine.ofCenter
#print axioms OddLine.free
#print axioms OddLine.sign
#print axioms OddLine.orthogonal
#print axioms OddLine.labels
#print axioms OddLine.norm_row
#print axioms OddLine.same_row
#print axioms Moves.link
#print axioms Moves.row
#print axioms Moves.orbit_squares
#print axioms Moves.degree
#print axioms Moves.regular
#print axioms Moves.exhaustive
#print axioms Moves.field
#print axioms Moves.matrix_field
#print axioms Moves.matrix_unit
#print axioms Moves.integral_square
#print axioms Moves.subcategory
#print axioms SuperAction.symmetric
#print axioms SuperAction.center_le
#print axioms SuperAction.split
#print axioms SuperAction.sub_modular
#print axioms SuperAction.sub_super
#print axioms split_iff
#print axioms split_classification

-- Theorem 7.6(iii), including arbitrary braided embeddings.
#print axioms SuperAction.no_tannakian

-- Theorem 7.13. Relative prime factors and inequivalence.
#print axioms SuperCenter.transparent_support
#print axioms SuperCenter.simple_mixed
#print axioms SuperCenter.projective
#print axioms SSimple
#print axioms SuperAction.invertible
#print axioms SuperAction.adjoint
#print axioms SuperAction.separates
#print axioms SFactorization
#print axioms SuperAction.generated
#print axioms SuperAction.factors
#print axioms SuperAction.complete
#print axioms SuperAction.unique
#print axioms SuperAction.le_of_embedding
#print axioms SuperAction.inequivalent
#print axioms Complementary
#print axioms SuperAction.relative
#print axioms SuperAction.complement
#print axioms SuperAction.remove
#print axioms SuperAction.decomposition
#print axioms SuperAction.product

-- Propositions 7.14 and 7.15. The nonsplit even SU(2) family.
#print axioms EvenRows.normalized
#print axioms EvenRows.test
#print axioms EvenRows.criterion
#print axioms EvenRows.moves_iff
#print axioms even_moves
#print axioms EvenRows.generate
#print axioms EvenRows.nonsplit
#print axioms EvenRows.ends
#print axioms slight_of_line
#print axioms Profile.matrix
#print axioms Profile.orbit
#print axioms Profile.center
#print axioms Profile.slight
#print axioms Profile.s_simple
#print axioms Profile.nonsplit
#print axioms Profile.super_iff
#print axioms even_conjugate
#print axioms NonsplitSeries
#print axioms nonsplit_family
#print axioms nonsplit_power
