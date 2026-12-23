/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:22:29 +08:00
-/
module

import CatLib.TensorCategory.ExactSequence
import CatLib.Models.Fibonacci.DimensionFive
import CatLib.TensorCategory.ExactSequence.Centrality.SplitCriterion
import CatLib.TensorCategory.ExactSequence.Centrality.EquivariantCriterion
import CatLib.TensorCategory.ExactSequence.Centrality.GrouplikeCounterexample
import CatLib.TensorCategory.ExactSequence.Centrality.AutomorphismOrder
import CatLib.TensorCategory.ExactSequence.Centrality.KernelProduct
import CatLib.TensorCategory.Equivariantization.ExactSequence
import CatLib.TensorCategory.ExactSequence.Centrality.OrbitRecognition

/-! # Exact sequences of tensor categories

Alain Bruguières and Sonia Natale,
[arXiv:1006.0569v1](https://arxiv.org/abs/1006.0569v1).
-/

open CatLib

-- Sections 1 and 2. Trivial objects, dominance, normality and exactness.
#print axioms IsSumOfTensorUnits.subobject
#print axioms IsSumOfTensorUnits.quotient
#print axioms IsSumOfTensorUnits.tensor
#print axioms Bimonad.algebraCategory
#print axioms Bimonad.rightExact
#print axioms Bimonad.forgetTensor
#print axioms DominantBySubobjects.iff_unit
#print axioms DominantBySubobjects.iff_left
#print axioms DominantBySubobjects.iff_monad
#print axioms DominantBySubobjects.iff_quotients
#print axioms DominantBySubobjects.iff_right
#print axioms DominantBySubobjects.iff_dominant
#print axioms tensorKernel
#print axioms TensorFunctor.kernel
#print axioms IsNormalTensorFunctor
#print axioms IsNormalTensorFunctor.iff_left
#print axioms IsNormalTensorFunctor.iff_right
#print axioms TensorExactSequence
#print axioms TensorExactSequence.of_kernel
#print axioms TensorExactSequence.trivial
#print axioms TensorExactSequence.lift
#print axioms TensorExactSequence.fiberMonoidal
#print axioms TensorExactSequence.isFiber
#print axioms TensorExactSequence.induced
#print axioms TensorExactSequence.kernel_comodules

-- Proposition 2.15. Finite kernel, adjoints and induced Hopf algebra.
#print axioms TensorExactSequence.representsUnit
#print axioms TensorExactSequence.hasLeftAdjoint
#print axioms TensorFunctor.rightFromLeft
#print axioms TensorExactSequence.hasRightAdjoint
#print axioms TensorFunctor.leftFromRight
#print axioms TensorExactSequence.finiteKernel
#print axioms MatrixCoefficient.represented
#print axioms IsSumOfTensorUnits.dualEquiv
#print axioms TensorExactSequence.induced_finite
#print axioms TensorExactSequence.inducedHom

-- Section 3. Dimension criterion, short five lemma and index two.
#print axioms TensorFunctor.mono_counit
#print axioms TensorFunctor.kernel_weight
#print axioms TensorFunctor.index
#print axioms TensorFunctor.exact_iff_mem
#print axioms tensorSequence_dimension
#print axioms TensorExactSequence.dimension
#print axioms TensorExactSequence.adjoint_dimension
#print axioms TensorExactSequence.short_five
#print axioms TensorFunctor.index_two_decomposition
#print axioms TensorFunctor.normal_of_index_two
#print axioms TensorFunctor.index_two

-- Section 4. The Hopf monad and its comparison over the target.
#print axioms TensorFunctor.monadic
#print axioms Bimonad.Normal
#print axioms Bimonad.normal_iff
#print axioms Bimonad.exact_iff
#print axioms Bimonad.recover
#print axioms TensorExactSequence.Presented
#print axioms TensorExactSequence.present
#print axioms TensorExactSequence.presentation

-- Section 5. Modules over the induced central algebra.
#print axioms TensorFunctor.leftFormula
#print axioms TensorFunctor.rightFormula
#print axioms RelativeCenter.liftRight
#print axioms TensorFunctor.centralUnit
#print axioms TensorFunctor.modules
#print axioms TensorFunctor.modules_equivalence
#print axioms TensorFunctor.freeIso
#print axioms TensorFunctor.balanced
#print axioms TensorFunctor.tensorator
#print axioms TensorFunctor.strong
#print axioms TensorFunctor.triangle
#print axioms TensorFunctor.triangle_monoidal
#print axioms TensorFunctor.connected
#print axioms TensorFunctor.moduleCategory
#print axioms TensorFunctor.reconstruct
#print axioms CentralMonObj.FreeRetracts
#print axioms CentralMonObj.rigidOfRetracts
#print axioms CentralMonObj.tensorOfConnected
#print axioms CentralMonObj.free_dominant
#print axioms CentralMonObj.free_tensor
#print axioms CentralMonObj.recover_one
#print axioms CentralMonObj.recover_mul
#print axioms CentralMonObj.recover_crossing
#print axioms CentralMonObj.fusionOfRetracts
#print axioms TensorFunctor.exactRight
#print axioms TensorFunctor.induced_retracts
#print axioms TensorFunctor.free_iso_iff
#print axioms TensorFunctor.trivializes_iff
#print axioms TensorFunctor.normal_iff_self
#print axioms TensorFunctor.kernel_generated
#print axioms TensorFunctor.free_sequence
#print axioms TensorFunctor.epi_map_image
#print axioms TensorFunctor.epi_map_whisker
#print axioms TensorFunctor.epi_map_to_unit
#print axioms TensorFunctor.preserves_epis_of_normal
#print axioms TensorFunctor.exact_of_normal
#print axioms TensorExactSequence.central_presentation
#print axioms TensorFunctor.kernel_dimension
#print axioms TensorFunctor.simple_retract
#print axioms TensorFunctor.kernel_multiplicity
#print axioms TensorFunctor.regular_kernel

-- Section 6 and Theorem 0.1. Which global dimension?
#print axioms OddSquarefree.pointed
#print axioms OddSquarefree.transparent_group
#print axioms OddCrossing.of_pointed
#print axioms OddCrossing.of_faithful
#print axioms OddSquarefree.symmetrizable
#print axioms OddSquarefree.classification
#print axioms Fibonacci.pseudoUnitary
#print axioms Fibonacci.global_polynomial
#print axioms OddSquarefree.dimension_five

-- Lemma 5.14 and the construction in Corollary 4.25 and Proposition 5.15.
#print axioms GaloisAlgebra.generators_mono
#print axioms GaloisAlgebra.fixed_cokernel
#print axioms GaloisAlgebra.effectiveFullyFaithful
#print axioms GaloisAlgebra.effective
#print axioms RelativeCenter.tensorCenter
#print axioms TensorFunctor.trivial_crossing_of_swap
#print axioms TensorFunctor.Equivariantization.canSwap
#print axioms TensorFunctor.crossing_iff_cocommutative
#print axioms TensorFunctor.descent_of_galois
#print axioms Tannaka.monoidal_of_character
#print axioms Tannaka.Representative.orbit_spans
#print axioms IsTensorSubcategory.tensorCategory
#print axioms IsTensorSubcategory.tensor_inclusion
#print axioms TensorFunctor.finite_kernel
#print axioms TensorFunctor.kernelHopf
#print axioms KernelOrbit.regular_of_span
#print axioms KernelOrbit.of_characters
#print axioms TensorFunctor.realized_of_crossing
#print axioms TensorFunctor.realized_of_split
#print axioms TensorFunctor.equivariantization_of_split

-- Corollary 4.25 and the criterion in Proposition 5.15, both directions.
#print axioms IsSplitSemisimpleAlgebra
#print axioms IsSplitSemisimpleAlgebra.functions
#print axioms IsSplitSemisimpleAlgebra.of_functions
#print axioms TensorFunctor.kernelCoordinates
#print axioms TensorFunctor.kernelCoordinates_mul
#print axioms TensorFunctor.kernel_commutative
#print axioms TensorFunctor.of_split_semisimple
#print axioms TensorFunctor.Equivariantization.vectors
#print axioms TensorFunctor.Equivariantization.vectors_apply
#print axioms TensorFunctor.Equivariantization.natural
#print axioms TensorFunctor.Equivariantization.tensor
#print axioms TensorFunctor.Equivariantization.induced_iso
#print axioms TensorFunctor.Equivariantization.column
#print axioms TensorFunctor.Equivariantization.column_map
#print axioms TensorFunctor.Equivariantization.diagonal
#print axioms TensorFunctor.Equivariantization.column_iso
#print axioms TensorFunctor.Equivariantization.dominant
#print axioms TensorFunctor.Equivariantization.columns
#print axioms TensorFunctor.Equivariantization.normal
#print axioms TensorFunctor.Equivariantization.functions
#print axioms TensorFunctor.Equivariantization.split
#print axioms TensorFunctor.readColumns
#print axioms TensorFunctor.equivariantization_criterion
#print axioms TensorFunctor.equivariantization_criterion_right

-- Lemma 5.12 and Proposition 5.15. Characters of the coend and the duality correction.
#print axioms TensorExactSequence.rightCoordinates
#print axioms TensorExactSequence.right_entry
#print axioms TensorExactSequence.right_surjective
#print axioms TensorExactSequence.right_one
#print axioms TensorExactSequence.right_mul
#print axioms TensorExactSequence.endDual
#print axioms TensorExactSequence.endDual_apply
#print axioms TensorExactSequence.endDual_one
#print axioms TensorExactSequence.endDual_mul
#print axioms TensorExactSequence.endCharacters
#print axioms TensorExactSequence.character_entry
#print axioms TensorExactSequence.character_comp
#print axioms TensorExactSequence.endGroup
#print axioms TensorExactSequence.automorphismGroup
#print axioms TensorExactSequence.centralCharacters
#print axioms TensorExactSequence.centralCharacters_injective
#print axioms TensorExactSequence.forgetCentralEnd_surjective
#print axioms TensorExactSequence.centralGroup
#print axioms FiniteFunctions.characterGroup
#print axioms TensorFunctor.central_morphism_iff
#print axioms TensorFunctor.forgetCentralEnd
#print axioms TensorFunctor.forgetCentralEnd_injective
#print axioms TensorFunctor.kernelCharacterGroup
#print axioms TensorFunctor.kernelEndGroup
#print axioms TensorFunctor.Equivariantization.aut_card
#print axioms TensorFunctor.Realized.acting_group
#print axioms TensorFunctor.forget_equivariantization
#print axioms TensorFunctor.TwoElementAction.only_one
#print axioms TensorFunctor.TwoElementAction.gap
#print axioms TensorFunctor.TwoElementAction.Discrepancy
#print axioms TensorFunctor.TwoElementAction.discrepancy
#print axioms TensorFunctor.TwoElementAction.counterexample

-- The divisibility assertion in Lemma 5.12.
#print axioms FiniteFunctions.dualPoints
#print axioms FiniteFunctions.card_characters_dvd
#print axioms TensorExactSequence.central_order
#print axioms TensorExactSequence.central_order_end

-- The coend coproduct recovers the law on the original group.
#print axioms TensorFunctor.readVector
#print axioms TensorFunctor.readVector_unit
#print axioms TensorFunctor.readVector_product
#print axioms TensorFunctor.Equivariantization.coordinates
#print axioms TensorFunctor.Equivariantization.acting_group

-- Theorem 4.21 and Corollary 4.22. Orbit monad, Maschke test and canonical kernel.
#print axioms MonadAlgebras.semisimple_iff_counit
#print axioms TensorExactSequence.tensor_embedding
#print axioms EquivariantObject.order_ne_zero
#print axioms EquivariantObject.semisimple_monad
#print axioms EquivariantObject.orbit_sum
#print axioms EquivariantObject.orbit_monad
#print axioms EquivariantObject.homAction
#print axioms EquivariantObject.RepFrame.essImage_iff
#print axioms EquivariantObject.repInclusion
#print axioms EquivariantObject.exact_sequence
#print axioms EquivariantObject.fusion_sequence

-- Theorem 4.24. Transport to the original base and the isomorphism of bimonads.
#print axioms CategoricalGroupAction.alongEquivalence
#print axioms CategoricalGroupAction.comparison
#print axioms CategoricalGroupAction.monoidalAlong
#print axioms CategoricalGroupAction.along_lineator
#print axioms CategoricalGroupAction.tensorAlong
#print axioms CategoricalGroupAction.lift
#print axioms TensorFunctor.Equivariantization.cancel_square
#print axioms TensorFunctor.Equivariantization.over_target
#print axioms Bimonad.canonical_delta
#print axioms Bimonad.canonical_cocommutative
#print axioms Bimonad.coend
#print axioms Bimonad.orbit_recognition
