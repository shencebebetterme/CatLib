/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:29:09 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Centrality.Prime
public import CatLib.TensorCategory.ExactSequence.Centrality.Scheme.Multiplication
public import CatLib.TensorCategory.ExactSequence.Centrality.Scheme.Coproduct
public import CatLib.TensorCategory.SchemeAction.Criterion
public import CatLib.TensorCategory.SchemeAction.Modules.Action
public import CatLib.TensorCategory.SchemeAction.Modules.Algebras
public import CatLib.TensorCategory.SchemeAction.Modules.Equivariantization
public import CatLib.TensorCategory.SchemeAction.Modules.Compatibility
public import CatLib.TensorCategory.SchemeAction.Recognition.AllMaps
public import CatLib.TensorCategory.SchemeAction.Recognition.Central
public import CatLib.TensorCategory.SchemeAction.Recognition.CoordinateCoalgebra
public import CatLib.TensorCategory.ExactSequence.Centrality.Modularization

/-! # Central Exact Sequences of Tensor Categories, Equivariantization and Applications

Alain Bruguières and Sonia Natale,
[arXiv:1112.3135v1](https://arxiv.org/abs/1112.3135v1).
-/

open CatLib

-- Section 2. The full lift of the kernel to the center.
#check RelativeCenter.Central
#check RelativeCenter.kernel_full
#check RelativeCenter.kernel_surjective
#check RelativeCenter.normal_push_iff
#check RelativeCenter.central_iff

-- Lemma 3.1. Evaluate the two Hopf operators and restrict to free algebras.
#check Bimonad.Cocommutative
#check Bimonad.Cocommutative.balanced
#check Bimonad.of_free
#check RelativeCenter.left_operator
#check RelativeCenter.right_operator
#check RelativeCenter.balanced_iff
#check RelativeCenter.cocommutative_iff_projections

-- Sections 3 and 5. Centrality and the normal Hopf monad.
#check RelativeCenter.liftAdjunction
#check RelativeCenter.liftRight
#check RelativeCenter.central_iff_cocommutative

-- Theorems 3.5 and 3.6 in the finite group case.
#check TensorExactSequence.flip_map
#check TensorExactSequence.lifts_flip
#check KernelOrbit
#check KernelOrbit.regular
#check KernelOrbit.exists_of_normal
#check KernelOrbit.translate_mon
#check KernelOrbit.action
#check KernelOrbit.evaluations_iso
#check KernelOrbit.galois
#check KernelOrbit.split
#check GaloisAlgebra.separable
#check TensorFunctor.equivalence_of_separable
#check TensorFunctor.perfect_of_separable
#check TensorFunctor.Descent
#check TensorFunctor.descent_of_galois
#check TensorFunctor.recognition
#check TensorFunctor.Equivariant.swap
#check TensorFunctor.CanSwap.of_iso
#check TensorFunctor.central_of_swap
#check TensorFunctor.Equivariantization
#check TensorFunctor.Equivariantization.adjoints
#check TensorFunctor.central_iff_equivariantization
#check TensorFunctor.equivariantization_iff

-- Proposition 4.1 and the two small index theorems.
#check RelativeCenter.central_of_braided
#check TensorFunctor.pushed_simple
#check TensorFunctor.central_of_gap
#check TensorFunctor.Realized.card
#check TensorFunctor.cyclic_of_gap
#check TensorFunctor.equivariantization_two
#check TensorFunctor.prime_gap
#check TensorFunctor.equivariantization_prime

-- Regular coordinates of the induced group scheme in Theorem 3.5.
#check MatrixCoefficient.mul_comm_of_flip
#check TensorExactSequence.induced_comm
#check TensorExactSequence.entry_value
#check TensorExactSequence.entry_product
#check TensorExactSequence.entry_one
#check TensorExactSequence.induced_mul
#check TensorExactSequence.induced_one

-- The coalgebra under the same identification.
#check TensorExactSequence.entry_comul
#check TensorExactSequence.entry_counit
#check TensorExactSequence.induced_comul
#check TensorExactSequence.induced_counit

-- Theorem 3.5 in the regular-object presentation over arbitrary fields.
#check SchemeAction.left
#check SchemeAction.right
#check SchemeAction.convolution
#check SchemeAction.mul_resolution
#check SchemeAction.Functions
#check SchemeAction.Functions.cocommutative
#check SchemeAction.coregular
#check SchemeAction.Functions.coinduced
#check SchemeAction.Functions.unitFiber
#check SchemeAction.Functions.diagonal
#check SchemeAction.Family
#check SchemeAction.Family.cocommutative
#check SchemeAction.limits
#check SchemeAction.Over
#check SchemeAction.construct
#check SchemeAction.push_cocommutative
#check SchemeAction.Over.exact
#check SchemeAction.RegularEquivariantization
#check SchemeAction.criterion
#check SchemeAction.central_perfect
#check TensorExactSequence.regularFunctions
#check TensorExactSequence.regular_trace

-- The action on all finite modules in covector coordinates.
#check SchemeAction.Points
#check SchemeAction.points
#check SchemeAction.Points.map
#check SchemeAction.Family.act
#check SchemeAction.Family.ev
#check SchemeAction.Family.map
#check SchemeAction.Family.together
#check SchemeAction.Family.unitor
#check SchemeAction.Family.distributor
#check SchemeAction.Family.left_triangle
#check SchemeAction.Family.right_triangle
#check SchemeAction.Family.pentagon
#check SchemeAction.Family.action

-- Equivariant structures and their morphisms in §3.2.
#check SchemeAction.Family.regularIso
#check SchemeAction.Family.Equivariant
#check SchemeAction.Family.equivariant
#check SchemeAction.Family.Equivariant.formula
#check SchemeAction.Family.Equivariant.algebra
#check SchemeAction.Family.equivariant_algebra
#check SchemeAction.Family.algebra_equivariant
#check SchemeAction.Family.intertwines

-- The linear action, equivariant objects and maps for ordinary finite modules.
#check FiniteModuleRep.transposition
#check FiniteModuleRep.covectorCore
#check FiniteModuleRep.transposition_tensor
#check FiniteModuleRep.transposition_unit
#check SchemeAction.Family.parameterAdj
#check SchemeAction.Family.onModules
#check SchemeAction.Family.left_exact
#check SchemeAction.Family.right_lex
#check SchemeAction.Family.linearModule
#check SchemeAction.Family.shift_unit
#check SchemeAction.Family.shift_assoc
#check SchemeAction.Family.evaluate_unit
#check SchemeAction.Family.evaluate_product
#check SchemeAction.Family.Structure
#check SchemeAction.Family.structureOf
#check SchemeAction.Family.atCofree
#check SchemeAction.Family.Structure.formula
#check SchemeAction.Family.Structure.algebra
#check SchemeAction.Family.objects
#check SchemeAction.Family.maps

-- The exterior action, diagonal and module tensor diagrams.
#check SchemeAction.external
#check SchemeAction.alongDiagonal
#check SchemeAction.Points.exterior
#check SchemeAction.Family.onDiagonal
#check SchemeAction.Family.box
#check SchemeAction.Family.pairIso
#check SchemeAction.Family.pair_eval
#check SchemeAction.Family.diagonalIso
#check SchemeAction.Family.diagonal_eval
#check SchemeAction.Family.unit_points
#check SchemeAction.Family.single_universal
#check SchemeAction.Family.pair_ext
#check SchemeAction.Family.pair_parameter
#check SchemeAction.Family.single_parameter
#check SchemeAction.Family.pair_map
#check SchemeAction.Family.pair_unit
#check SchemeAction.Family.single_unit
#check SchemeAction.Family.pair_product
#check SchemeAction.Family.single_product
#check SchemeAction.Family.equivariant_pair
#check SchemeAction.Family.equivariant_single

-- The cofree algebra and equivariant lifts for arbitrary actions in §3.2.
#check SchemeAction.Recognition.algebra
#check SchemeAction.Recognition.bind_tensor
#check SchemeAction.Recognition.Datum
#check SchemeAction.Recognition.Datum.model
#check SchemeAction.Recognition.datum
#check SchemeAction.Recognition.equivalence
#check SchemeAction.Recognition.intertwines
#check SchemeAction.Recognition.Lift
#check SchemeAction.Recognition.Lift.comparison
#check SchemeAction.Recognition.Lift.free
#check SchemeAction.Recognition.Lift.free_app
#check SchemeAction.Recognition.Tests
#check SchemeAction.Recognition.Tests.all
#check SchemeAction.Recognition.Tests.evaluate_map
#check SchemeAction.Recognition.Tests.Coherent
#check SchemeAction.Recognition.Preserves
#check SchemeAction.Recognition.Preserves.equivariant_unit
#check SchemeAction.Recognition.Preserves.equivariant_tensor
#check SchemeAction.Recognition.Preserves.free_pair
#check SchemeAction.Recognition.Preserves.free_unit

-- Theorem 3.5 with the ordinary action and the reduction to centrality.
#check SchemeAction.Recognition.Tests.left_right
#check SchemeAction.Recognition.necessary
#check SchemeAction.Recognition.recovered
#check SchemeAction.Recognition.point_op
#check SchemeAction.Recognition.tests
#check SchemeAction.Recognition.evaluate_tensor
#check SchemeAction.Recognition.simultaneous
#check SchemeAction.Recognition.coherent
#check SchemeAction.Recognition.lift
#check SchemeAction.Recognition.effective
#check SchemeAction.Recognition.preserves
#check SchemeAction.ByModules
#check SchemeAction.module_criterion
#check SchemeAction.byModules_iff_regular
#check SchemeAction.byModules_iff_central
#check SchemeAction.byModules_iff_push

-- Recover the prescribed finite group scheme from the kernel of its equivariantization.
#check SchemeAction.Recognition.Tests.trivial
#check SchemeAction.Recognition.Lift.free_eta
#check SchemeAction.Recognition.Lift.free_mu
#check SchemeAction.Recognition.Lift.normal
#check SchemeAction.Recognition.Lift.dominant
#check SchemeAction.Recognition.Tests.operators
#check SchemeAction.Recognition.Tests.single_injective
#check SchemeAction.Recognition.Tests.functions
#check SchemeAction.Recognition.Tests.functions_apply
#check SchemeAction.Recognition.Tests.functions_one
#check SchemeAction.Recognition.Tests.point_mul
#check SchemeAction.Recognition.Tests.functions_mul
#check SchemeAction.Recognition.Tests.read
#check SchemeAction.Recognition.Tests.free_read
#check SchemeAction.Recognition.Tests.identify
#check SchemeAction.Recognition.Tests.induced_identify
#check SchemeAction.Recognition.Tests.identify_one
#check SchemeAction.Recognition.Tests.identify_mul
#check SchemeAction.Recognition.Tests.dualPair
#check SchemeAction.Recognition.Tests.pair_comul
#check SchemeAction.Recognition.Tests.two
#check SchemeAction.Recognition.Tests.two_comul
#check SchemeAction.Recognition.Tests.two_tmul
#check SchemeAction.Recognition.Tests.eta_functions
#check SchemeAction.Recognition.Tests.free_comul
#check SchemeAction.Recognition.Tests.free_tmul
#check SchemeAction.Recognition.Tests.identify_counit
#check SchemeAction.Recognition.Tests.identify_comul
#check SchemeAction.Recognition.Tests.coordinates

-- Proposition 4.2. The centralizer as an equivariantized center.
#check EquivariantObject.CenterAction.inductionIso
#check EquivariantObject.CenterAction.center_dominant
#check EquivariantObject.CenterAction.carrier_dominant
#check TensorFunctor.Swaps.of_iso
#check RelativeCenter.swaps_of_essSurj
#check EquivariantObject.CenterAction.swaps_of_trivial
#check EquivariantObject.CenterAction.kernel
#check IsTensorSubcategory.fusionCategory
#check TensorExactSequence.fusion_iff
#check EquivariantObject.kernel_sequence
#check EquivariantObject.kernel_dimension
#check RelativeCenter.lift_exact
#check RelativeCenter.lift_comparison
#check FusionCenter.mapEquivalence_forget
#check EquivariantObject.CenterAction.vertical
#check EquivariantObject.CenterAction.carrier_square
#check EquivariantObject.CenterAction.square
#check TensorExactSequence.Modularization
#check TensorExactSequence.modularization_of_dimension
#check EquivariantObject.CenterAction.dominant
#check EquivariantObject.CenterAction.Presents
#check EquivariantObject.CenterAction.presents
#check TensorExactSequence.HasModularization
#check TensorExactSequence.modularization
#check TensorExactSequence.modularization_of_push
