/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:29:11 +08:00
-/
module

import CatLib.TensorCategory.ExactSequence.Centrality.Prime
import CatLib.TensorCategory.ExactSequence.Centrality.Scheme.Multiplication
import CatLib.TensorCategory.ExactSequence.Centrality.Scheme.Coproduct
import CatLib.TensorCategory.SchemeAction.Criterion
import CatLib.TensorCategory.SchemeAction.Modules.Action
import CatLib.TensorCategory.SchemeAction.Modules.Algebras
import CatLib.TensorCategory.SchemeAction.Modules.Equivariantization
import CatLib.TensorCategory.SchemeAction.Modules.Compatibility
import CatLib.TensorCategory.SchemeAction.Recognition.AllMaps
import CatLib.TensorCategory.SchemeAction.Recognition.Central
import CatLib.TensorCategory.SchemeAction.Recognition.CoordinateCoalgebra
import CatLib.TensorCategory.ExactSequence.Centrality.Modularization

/-! # Central Exact Sequences of Tensor Categories, Equivariantization and Applications

Alain Bruguières and Sonia Natale,
[arXiv:1112.3135v1](https://arxiv.org/abs/1112.3135v1).
-/

open CatLib

-- Section 2. The full lift of the kernel to the center.
#print axioms RelativeCenter.Central
#print axioms RelativeCenter.kernel_full
#print axioms RelativeCenter.kernel_surjective
#print axioms RelativeCenter.normal_push_iff
#print axioms RelativeCenter.central_iff

-- Lemma 3.1. Evaluate the two Hopf operators and restrict to free algebras.
#print axioms Bimonad.Cocommutative
#print axioms Bimonad.Cocommutative.balanced
#print axioms Bimonad.of_free
#print axioms RelativeCenter.left_operator
#print axioms RelativeCenter.right_operator
#print axioms RelativeCenter.balanced_iff
#print axioms RelativeCenter.cocommutative_iff_projections

-- Sections 3 and 5. Centrality and the normal Hopf monad.
#print axioms RelativeCenter.liftAdjunction
#print axioms RelativeCenter.liftRight
#print axioms RelativeCenter.central_iff_cocommutative

-- Theorems 3.5 and 3.6 in the finite group case.
#print axioms TensorExactSequence.flip_map
#print axioms TensorExactSequence.lifts_flip
#print axioms KernelOrbit
#print axioms KernelOrbit.regular
#print axioms KernelOrbit.exists_of_normal
#print axioms KernelOrbit.translate_mon
#print axioms KernelOrbit.action
#print axioms KernelOrbit.evaluations_iso
#print axioms KernelOrbit.galois
#print axioms KernelOrbit.split
#print axioms GaloisAlgebra.separable
#print axioms TensorFunctor.equivalence_of_separable
#print axioms TensorFunctor.perfect_of_separable
#print axioms TensorFunctor.Descent
#print axioms TensorFunctor.descent_of_galois
#print axioms TensorFunctor.recognition
#print axioms TensorFunctor.Equivariant.swap
#print axioms TensorFunctor.CanSwap.of_iso
#print axioms TensorFunctor.central_of_swap
#print axioms TensorFunctor.Equivariantization
#print axioms TensorFunctor.Equivariantization.adjoints
#print axioms TensorFunctor.central_iff_equivariantization
#print axioms TensorFunctor.equivariantization_iff

-- Proposition 4.1 and the two small index theorems.
#print axioms RelativeCenter.central_of_braided
#print axioms TensorFunctor.pushed_simple
#print axioms TensorFunctor.central_of_gap
#print axioms TensorFunctor.Realized.card
#print axioms TensorFunctor.cyclic_of_gap
#print axioms TensorFunctor.equivariantization_two
#print axioms TensorFunctor.prime_gap
#print axioms TensorFunctor.equivariantization_prime

-- Regular coordinates of the induced group scheme in Theorem 3.5.
#print axioms MatrixCoefficient.mul_comm_of_flip
#print axioms TensorExactSequence.induced_comm
#print axioms TensorExactSequence.entry_value
#print axioms TensorExactSequence.entry_product
#print axioms TensorExactSequence.entry_one
#print axioms TensorExactSequence.induced_mul
#print axioms TensorExactSequence.induced_one

-- The coalgebra under the same identification.
#print axioms TensorExactSequence.entry_comul
#print axioms TensorExactSequence.entry_counit
#print axioms TensorExactSequence.induced_comul
#print axioms TensorExactSequence.induced_counit

-- Theorem 3.5 in the regular-object presentation over arbitrary fields.
#print axioms SchemeAction.left
#print axioms SchemeAction.right
#print axioms SchemeAction.convolution
#print axioms SchemeAction.mul_resolution
#print axioms SchemeAction.Functions
#print axioms SchemeAction.Functions.cocommutative
#print axioms SchemeAction.coregular
#print axioms SchemeAction.Functions.coinduced
#print axioms SchemeAction.Functions.unitFiber
#print axioms SchemeAction.Functions.diagonal
#print axioms SchemeAction.Family
#print axioms SchemeAction.Family.cocommutative
#print axioms SchemeAction.limits
#print axioms SchemeAction.Over
#print axioms SchemeAction.construct
#print axioms SchemeAction.push_cocommutative
#print axioms SchemeAction.Over.exact
#print axioms SchemeAction.RegularEquivariantization
#print axioms SchemeAction.criterion
#print axioms SchemeAction.central_perfect
#print axioms TensorExactSequence.regularFunctions
#print axioms TensorExactSequence.regular_trace

-- The action on all finite modules in covector coordinates.
#print axioms SchemeAction.Points
#print axioms SchemeAction.points
#print axioms SchemeAction.Points.map
#print axioms SchemeAction.Family.act
#print axioms SchemeAction.Family.ev
#print axioms SchemeAction.Family.map
#print axioms SchemeAction.Family.together
#print axioms SchemeAction.Family.unitor
#print axioms SchemeAction.Family.distributor
#print axioms SchemeAction.Family.left_triangle
#print axioms SchemeAction.Family.right_triangle
#print axioms SchemeAction.Family.pentagon
#print axioms SchemeAction.Family.action

-- Equivariant structures and their morphisms in §3.2.
#print axioms SchemeAction.Family.regularIso
#print axioms SchemeAction.Family.Equivariant
#print axioms SchemeAction.Family.equivariant
#print axioms SchemeAction.Family.Equivariant.formula
#print axioms SchemeAction.Family.Equivariant.algebra
#print axioms SchemeAction.Family.equivariant_algebra
#print axioms SchemeAction.Family.algebra_equivariant
#print axioms SchemeAction.Family.intertwines

-- The linear action, equivariant objects and maps for ordinary finite modules.
#print axioms FiniteModuleRep.transposition
#print axioms FiniteModuleRep.covectorCore
#print axioms FiniteModuleRep.transposition_tensor
#print axioms FiniteModuleRep.transposition_unit
#print axioms SchemeAction.Family.parameterAdj
#print axioms SchemeAction.Family.onModules
#print axioms SchemeAction.Family.left_exact
#print axioms SchemeAction.Family.right_lex
#print axioms SchemeAction.Family.linearModule
#print axioms SchemeAction.Family.shift_unit
#print axioms SchemeAction.Family.shift_assoc
#print axioms SchemeAction.Family.evaluate_unit
#print axioms SchemeAction.Family.evaluate_product
#print axioms SchemeAction.Family.Structure
#print axioms SchemeAction.Family.structureOf
#print axioms SchemeAction.Family.atCofree
#print axioms SchemeAction.Family.Structure.formula
#print axioms SchemeAction.Family.Structure.algebra
#print axioms SchemeAction.Family.objects
#print axioms SchemeAction.Family.maps

-- The exterior action, diagonal and module tensor diagrams.
#print axioms SchemeAction.external
#print axioms SchemeAction.alongDiagonal
#print axioms SchemeAction.Points.exterior
#print axioms SchemeAction.Family.onDiagonal
#print axioms SchemeAction.Family.box
#print axioms SchemeAction.Family.pairIso
#print axioms SchemeAction.Family.pair_eval
#print axioms SchemeAction.Family.diagonalIso
#print axioms SchemeAction.Family.diagonal_eval
#print axioms SchemeAction.Family.unit_points
#print axioms SchemeAction.Family.single_universal
#print axioms SchemeAction.Family.pair_ext
#print axioms SchemeAction.Family.pair_parameter
#print axioms SchemeAction.Family.single_parameter
#print axioms SchemeAction.Family.pair_map
#print axioms SchemeAction.Family.pair_unit
#print axioms SchemeAction.Family.single_unit
#print axioms SchemeAction.Family.pair_product
#print axioms SchemeAction.Family.single_product
#print axioms SchemeAction.Family.equivariant_pair
#print axioms SchemeAction.Family.equivariant_single

-- The cofree algebra and equivariant lifts for arbitrary actions in §3.2.
#print axioms SchemeAction.Recognition.algebra
#print axioms SchemeAction.Recognition.bind_tensor
#print axioms SchemeAction.Recognition.Datum
#print axioms SchemeAction.Recognition.Datum.model
#print axioms SchemeAction.Recognition.datum
#print axioms SchemeAction.Recognition.equivalence
#print axioms SchemeAction.Recognition.intertwines
#print axioms SchemeAction.Recognition.Lift
#print axioms SchemeAction.Recognition.Lift.comparison
#print axioms SchemeAction.Recognition.Lift.free
#print axioms SchemeAction.Recognition.Lift.free_app
#print axioms SchemeAction.Recognition.Tests
#print axioms SchemeAction.Recognition.Tests.all
#print axioms SchemeAction.Recognition.Tests.evaluate_map
#print axioms SchemeAction.Recognition.Tests.Coherent
#print axioms SchemeAction.Recognition.Preserves
#print axioms SchemeAction.Recognition.Preserves.equivariant_unit
#print axioms SchemeAction.Recognition.Preserves.equivariant_tensor
#print axioms SchemeAction.Recognition.Preserves.free_pair
#print axioms SchemeAction.Recognition.Preserves.free_unit

-- Theorem 3.5 with the ordinary action and the reduction to centrality.
#print axioms SchemeAction.Recognition.Tests.left_right
#print axioms SchemeAction.Recognition.necessary
#print axioms SchemeAction.Recognition.recovered
#print axioms SchemeAction.Recognition.point_op
#print axioms SchemeAction.Recognition.tests
#print axioms SchemeAction.Recognition.evaluate_tensor
#print axioms SchemeAction.Recognition.simultaneous
#print axioms SchemeAction.Recognition.coherent
#print axioms SchemeAction.Recognition.lift
#print axioms SchemeAction.Recognition.effective
#print axioms SchemeAction.Recognition.preserves
#print axioms SchemeAction.ByModules
#print axioms SchemeAction.module_criterion
#print axioms SchemeAction.byModules_iff_regular
#print axioms SchemeAction.byModules_iff_central
#print axioms SchemeAction.byModules_iff_push

-- Recover the prescribed finite group scheme from the kernel of its equivariantization.
#print axioms SchemeAction.Recognition.Tests.trivial
#print axioms SchemeAction.Recognition.Lift.free_eta
#print axioms SchemeAction.Recognition.Lift.free_mu
#print axioms SchemeAction.Recognition.Lift.normal
#print axioms SchemeAction.Recognition.Lift.dominant
#print axioms SchemeAction.Recognition.Tests.operators
#print axioms SchemeAction.Recognition.Tests.single_injective
#print axioms SchemeAction.Recognition.Tests.functions
#print axioms SchemeAction.Recognition.Tests.functions_apply
#print axioms SchemeAction.Recognition.Tests.functions_one
#print axioms SchemeAction.Recognition.Tests.point_mul
#print axioms SchemeAction.Recognition.Tests.functions_mul
#print axioms SchemeAction.Recognition.Tests.read
#print axioms SchemeAction.Recognition.Tests.free_read
#print axioms SchemeAction.Recognition.Tests.identify
#print axioms SchemeAction.Recognition.Tests.induced_identify
#print axioms SchemeAction.Recognition.Tests.identify_one
#print axioms SchemeAction.Recognition.Tests.identify_mul
#print axioms SchemeAction.Recognition.Tests.dualPair
#print axioms SchemeAction.Recognition.Tests.pair_comul
#print axioms SchemeAction.Recognition.Tests.two
#print axioms SchemeAction.Recognition.Tests.two_comul
#print axioms SchemeAction.Recognition.Tests.two_tmul
#print axioms SchemeAction.Recognition.Tests.eta_functions
#print axioms SchemeAction.Recognition.Tests.free_comul
#print axioms SchemeAction.Recognition.Tests.free_tmul
#print axioms SchemeAction.Recognition.Tests.identify_counit
#print axioms SchemeAction.Recognition.Tests.identify_comul
#print axioms SchemeAction.Recognition.Tests.coordinates

-- Proposition 4.2. The centralizer as an equivariantized center.
#print axioms EquivariantObject.CenterAction.inductionIso
#print axioms EquivariantObject.CenterAction.center_dominant
#print axioms EquivariantObject.CenterAction.carrier_dominant
#print axioms TensorFunctor.Swaps.of_iso
#print axioms RelativeCenter.swaps_of_essSurj
#print axioms EquivariantObject.CenterAction.swaps_of_trivial
#print axioms EquivariantObject.CenterAction.kernel
#print axioms IsTensorSubcategory.fusionCategory
#print axioms TensorExactSequence.fusion_iff
#print axioms EquivariantObject.kernel_sequence
#print axioms EquivariantObject.kernel_dimension
#print axioms RelativeCenter.lift_exact
#print axioms RelativeCenter.lift_comparison
#print axioms FusionCenter.mapEquivalence_forget
#print axioms EquivariantObject.CenterAction.vertical
#print axioms EquivariantObject.CenterAction.carrier_square
#print axioms EquivariantObject.CenterAction.square
#print axioms TensorExactSequence.Modularization
#print axioms TensorExactSequence.modularization_of_dimension
#print axioms EquivariantObject.CenterAction.dominant
#print axioms EquivariantObject.CenterAction.Presents
#print axioms EquivariantObject.CenterAction.presents
#print axioms TensorExactSequence.HasModularization
#print axioms TensorExactSequence.modularization
#print axioms TensorExactSequence.modularization_of_push
