/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:22:29 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence
public import CatLib.Models.Fibonacci.DimensionFive
public import CatLib.TensorCategory.ExactSequence.Centrality.SplitCriterion
public import CatLib.TensorCategory.ExactSequence.Centrality.EquivariantCriterion

/-! # Exact sequences of tensor categories

Alain Bruguières and Sonia Natale,
[arXiv:1006.0569v1](https://arxiv.org/abs/1006.0569v1).
-/

open CatLib

-- Sections 1 and 2. Trivial objects, dominance, normality and exactness.
#check IsSumOfTensorUnits.subobject
#check IsSumOfTensorUnits.quotient
#check IsSumOfTensorUnits.tensor
#check Bimonad.algebraCategory
#check Bimonad.rightExact
#check Bimonad.forgetTensor
#check DominantBySubobjects.iff_unit
#check DominantBySubobjects.iff_left
#check DominantBySubobjects.iff_monad
#check DominantBySubobjects.iff_quotients
#check DominantBySubobjects.iff_right
#check DominantBySubobjects.iff_dominant
#check tensorKernel
#check TensorFunctor.kernel
#check IsNormalTensorFunctor
#check IsNormalTensorFunctor.iff_left
#check IsNormalTensorFunctor.iff_right
#check TensorExactSequence
#check TensorExactSequence.of_kernel
#check TensorExactSequence.trivial
#check TensorExactSequence.lift
#check TensorExactSequence.fiberMonoidal
#check TensorExactSequence.isFiber
#check TensorExactSequence.induced
#check TensorExactSequence.kernel_comodules

-- Proposition 2.15. Finite kernel, adjoints and induced Hopf algebra.
#check TensorExactSequence.representsUnit
#check TensorExactSequence.hasLeftAdjoint
#check TensorFunctor.rightFromLeft
#check TensorExactSequence.hasRightAdjoint
#check TensorFunctor.leftFromRight
#check TensorExactSequence.finiteKernel
#check MatrixCoefficient.represented
#check IsSumOfTensorUnits.dualEquiv
#check TensorExactSequence.induced_finite
#check TensorExactSequence.inducedHom

-- Section 3. Dimension criterion, short five lemma and index two.
#check TensorFunctor.mono_counit
#check TensorFunctor.kernel_weight
#check TensorFunctor.index
#check TensorFunctor.exact_iff_mem
#check tensorSequence_dimension
#check TensorExactSequence.dimension
#check TensorExactSequence.adjoint_dimension
#check TensorExactSequence.short_five
#check TensorFunctor.index_two_decomposition
#check TensorFunctor.normal_of_index_two
#check TensorFunctor.index_two

-- Section 4. The Hopf monad and its comparison over the target.
#check TensorFunctor.monadic
#check Bimonad.Normal
#check Bimonad.normal_iff
#check Bimonad.exact_iff
#check Bimonad.recover
#check TensorExactSequence.Presented
#check TensorExactSequence.present
#check TensorExactSequence.presentation

-- Section 5. Modules over the induced central algebra.
#check TensorFunctor.leftFormula
#check TensorFunctor.rightFormula
#check RelativeCenter.liftRight
#check TensorFunctor.centralUnit
#check TensorFunctor.modules
#check TensorFunctor.modules_equivalence
#check TensorFunctor.freeIso
#check TensorFunctor.balanced
#check TensorFunctor.tensorator
#check TensorFunctor.strong
#check TensorFunctor.triangle
#check TensorFunctor.triangle_monoidal
#check TensorFunctor.connected
#check TensorFunctor.moduleCategory
#check TensorFunctor.reconstruct
#check CentralMonObj.FreeRetracts
#check CentralMonObj.rigidOfRetracts
#check CentralMonObj.tensorOfConnected
#check CentralMonObj.free_dominant
#check CentralMonObj.free_tensor
#check CentralMonObj.recover_one
#check CentralMonObj.recover_mul
#check CentralMonObj.recover_crossing
#check CentralMonObj.fusionOfRetracts
#check TensorFunctor.exactRight
#check TensorFunctor.induced_retracts
#check TensorFunctor.free_iso_iff
#check TensorFunctor.trivializes_iff
#check TensorFunctor.normal_iff_self
#check TensorFunctor.kernel_generated
#check TensorFunctor.free_sequence
#check TensorFunctor.epi_map_image
#check TensorFunctor.epi_map_whisker
#check TensorFunctor.epi_map_to_unit
#check TensorFunctor.preserves_epis_of_normal
#check TensorFunctor.exact_of_normal
#check TensorExactSequence.central_presentation
#check TensorFunctor.kernel_dimension
#check TensorFunctor.simple_retract
#check TensorFunctor.kernel_multiplicity
#check TensorFunctor.regular_kernel

-- Section 6 and Theorem 0.1. Which global dimension?
#check OddSquarefree.pointed
#check OddSquarefree.transparent_group
#check OddCrossing.of_pointed
#check OddCrossing.of_faithful
#check OddSquarefree.symmetrizable
#check OddSquarefree.classification
#check Fibonacci.pseudoUnitary
#check Fibonacci.global_polynomial
#check OddSquarefree.dimension_five

-- Lemma 5.14 and the construction in Corollary 4.25 and Proposition 5.15.
#check GaloisAlgebra.generators_mono
#check GaloisAlgebra.fixed_cokernel
#check GaloisAlgebra.effectiveFullyFaithful
#check GaloisAlgebra.effective
#check RelativeCenter.tensorCenter
#check TensorFunctor.trivial_crossing_of_swap
#check TensorFunctor.Equivariantization.canSwap
#check TensorFunctor.crossing_iff_cocommutative
#check TensorFunctor.descent_of_galois
#check Tannaka.monoidal_of_character
#check Tannaka.Representative.orbit_spans
#check IsTensorSubcategory.tensorCategory
#check IsTensorSubcategory.tensor_inclusion
#check TensorFunctor.finite_kernel
#check TensorFunctor.kernelHopf
#check KernelOrbit.regular_of_span
#check KernelOrbit.of_characters
#check TensorFunctor.realized_of_crossing
#check TensorFunctor.realized_of_split
#check TensorFunctor.equivariantization_of_split

-- Corollary 4.25 and the criterion in Proposition 5.15, both directions.
#check IsSplitSemisimpleAlgebra
#check IsSplitSemisimpleAlgebra.functions
#check IsSplitSemisimpleAlgebra.of_functions
#check TensorFunctor.kernelCoordinates
#check TensorFunctor.kernelCoordinates_mul
#check TensorFunctor.kernel_commutative
#check TensorFunctor.of_split_semisimple
#check TensorFunctor.Equivariantization.vectors
#check TensorFunctor.Equivariantization.vectors_apply
#check TensorFunctor.Equivariantization.natural
#check TensorFunctor.Equivariantization.tensor
#check TensorFunctor.Equivariantization.induced_iso
#check TensorFunctor.Equivariantization.column
#check TensorFunctor.Equivariantization.column_map
#check TensorFunctor.Equivariantization.diagonal
#check TensorFunctor.Equivariantization.column_iso
#check TensorFunctor.Equivariantization.dominant
#check TensorFunctor.Equivariantization.columns
#check TensorFunctor.Equivariantization.normal
#check TensorFunctor.Equivariantization.functions
#check TensorFunctor.Equivariantization.split
#check TensorFunctor.readColumns
#check TensorFunctor.equivariantization_criterion
#check TensorFunctor.equivariantization_criterion_right
