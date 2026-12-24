/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:52:04 +08:00
-/
module

import CatLib.HopfAlgebra.QuasiExponent.Naturality
import CatLib.HopfAlgebra.QuasiExponent.Pointed
import CatLib.HopfAlgebra.QuasiExponent.Twist
import CatLib.Models.FiniteGroupRepresentations.IsocategoricalExponent
import CatLib.HopfAlgebra.QuasiExponent.Opposite
import CatLib.HopfAlgebra.QuasiExponent.Double
import CatLib.HopfAlgebra.QuasiExponent.Filtered
import CatLib.HopfAlgebra.QuasiExponent.PeriodDeterminant
import CatLib.HopfAlgebra.QuasiExponent.QuantumGroup
import CatLib.HopfAlgebra.Quantum.FirstLayer
import CatLib.HopfAlgebra.Quantum.BorelLayer
import CatLib.HopfAlgebra.Quantum.BorelPairing
import CatLib.HopfAlgebra.Quantum.PairedSimplicity
import CatLib.HopfAlgebra.Quantum.TwistedElementary
import CatLib.HopfAlgebra.Quantum.TwistedRank
import CatLib.HopfAlgebra.Quantum.PairedQuotient
import CatLib.HopfAlgebra.Quantum.LowestBounds
import CatLib.HopfAlgebra.Quantum.MinusculeBounds
import CatLib.HopfAlgebra.Quantum.ClassicalBounds
import CatLib.HopfAlgebra.Quantum.OddVectorBounds
import CatLib.HopfAlgebra.Quantum.SimplePowers
import CatLib.HopfAlgebra.Quantum.LiteralPresentation
import CatLib.HopfAlgebra.QuantumDouble.ScalarMonodromy
import CatLib.HopfAlgebra.Quantum.QuantumCoefficient

/-! # On the quasi-exponent of finite-dimensional Hopf algebras

Pavel Etingof and Shlomo Gelaki, [arXiv:math/0109196v2](https://arxiv.org/abs/math/0109196v2).
-/

open CatLib

-- Definition 2.1 and Remark 2.2.
#print axioms QuasiExponent.Near.torsion_part
#print axioms QuasiExponent.Near.torsion_eq
#print axioms QuasiExponent.Near.unique
#print axioms QuasiExponent.part
#print axioms QuasiExponent.near_part
#print axioms QuasiExponent.qexp
#print axioms QuasiExponent.dvd_bound
#print axioms QuasiExponent.positive
#print axioms QuasiExponent.dvd_iff
#print axioms QuasiExponent.least
#print axioms QuasiExponent.dvd_exponent
#print axioms QuasiExponent.eq_exponent
#print axioms QuasiExponent.semisimple

-- Proposition 2.3 and Corollary 2.4.
#print axioms QuasiExponent.decode_aeval
#print axioms QuasiExponent.embed_aeval
#print axioms QuasiExponent.powerSum_iff
#print axioms QuasiExponent.rSum_iff
#print axioms QuasiExponent.difference_test
#print axioms QuasiExponent.power_test
#print axioms QuasiExponent.r_test

-- Proposition 2.5(1, 2, 5, 6).
#print axioms QuasiExponent.map_difference
#print axioms QuasiExponent.subalgebra
#print axioms QuasiExponent.quotient
#print axioms QuasiExponent.baseChange
#print axioms QuasiExponent.groupLike_order
#print axioms QuasiExponent.central_of_power
#print axioms QuasiExponent.central
#print axioms QuasiExponent.square_order
#print axioms QuasiExponent.trivial_of_one

-- Proposition 3.2, Theorem 3.3, Remark 3.4 and Corollary 3.5.
#print axioms QuasiExponent.grouplike_polynomial
#print axioms QuasiExponent.groupLike_part
#print axioms QuasiExponent.monodromy_test
#print axioms QuasiExponent.groupLike_eq_one
#print axioms QuasiExponent.unique_solution
#print axioms QuasiExponent.unipotent_product
#print axioms QuasiExponent.invariant
#print axioms QuasiExponent.twist
#print axioms QuasiExponent.balance_iff
#print axioms QuasiExponent.balance
#print axioms QuasiExponent.balance_unique
#print axioms QuasiExponent.map_power
#print axioms QuasiExponent.doubleEquiv
#print axioms QuasiExponent.twist_power
#print axioms QuasiExponent.twist_group_dvd

-- Theorem 4.4 and Corollary 4.5.
#print axioms dual_subalgebra_eq_top
#print axioms finite_order_eq_one_of_first
#print axioms QuasiExponent.group_exponent_dvd
#print axioms QuasiExponent.square_skew
#print axioms QuasiExponent.skew_fixed
#print axioms QuasiExponent.pointed_square
#print axioms QuasiExponent.pointed_square_dimension

-- Theorem 4.6, Corollaries 4.7–4.8 and Example 4.9.
#print axioms IsPointedCoalgebra.coefficient_mem
#print axioms IsPointedCoalgebra.nilpotent
#print axioms QuasiExponent.power_add
#print axioms QuasiExponent.power_period
#print axioms QuasiExponent.difference_period
#print axioms QuasiExponent.convolution_test
#print axioms QuasiExponent.group_dvd
#print axioms QuasiExponent.pointed
#print axioms QuasiExponent.pointed_twist_dvd
#print axioms QuasiExponent.pointed_twist
#print axioms QuasiExponent.group_algebra
#print axioms Isocategorical.exponent_eq

-- Proposition 2.5(3, 4, 7), including reversal of uniform braiding periods.
#print axioms BraidingPeriod.reverse_iff
#print axioms BraidingPeriod.braided_iff
#print axioms BraidingPeriod.center_reverse_iff
#print axioms QuasiExponent.transpose_shift
#print axioms QuasiExponent.transpose_shift_pow
#print axioms QuasiExponent.power_last
#print axioms QuasiExponent.transpose_power
#print axioms QuasiExponent.transpose_difference
#print axioms QuasiExponent.transpose_zero
#print axioms QuasiExponent.dual
#print axioms QuasiExponent.shift_tmul
#print axioms QuasiExponent.power_tmul
#print axioms QuasiExponent.difference_later
#print axioms QuasiExponent.tensor_difference
#print axioms QuasiExponent.tensor_left
#print axioms QuasiExponent.tensor_right
#print axioms QuasiExponent.tensor
#print axioms QuasiExponent.reverse_period
#print axioms QuasiExponent.reverse_exponent
#print axioms QuasiExponent.reverse_invariant
#print axioms QuasiExponent.congr
#print axioms QuasiExponent.opposite
#print axioms QuasiExponent.coopposite
#print axioms QuasiExponent.dual_cop

-- Corollary 3.6 and the ordinary exponent.
#print axioms BraidingPeriod.pair
#print axioms BraidingPeriod.of_epi
#print axioms BraidingPeriod.pair_epi
#print axioms BraidingPeriod.factorizable
#print axioms BraidingPeriod.of_center
#print axioms BraidingPeriod.double_center
#print axioms QuasiExponent.double_test
#print axioms QuasiExponent.from_double
#print axioms QuasiExponent.to_double
#print axioms QuasiExponent.exponent_double
#print axioms QuasiExponent.double

-- Filtered and graded Hopf algebras, nilpotent quotients and the Chevalley property.
#print axioms QuasiExponent.convolution_pow_mem
#print axioms QuasiExponent.convolution_nilpotent
#print axioms QuasiExponent.nilpotent_kernel
#print axioms QuasiExponent.groupLike_quotient
#print axioms QuasiExponent.pivotal_quotient
#print axioms QuasiExponent.triangular_chevalley
#print axioms SplitGrading.bounded
#print axioms SplitGrading.conv_zero_stage
#print axioms SplitGrading.conv_nilpotent
#print axioms SplitGrading.conv_filtered
#print axioms SplitGrading.gr_conv
#print axioms SplitGrading.conv_one_filtered
#print axioms SplitGrading.gr_conv_one
#print axioms SplitGrading.gr_conv_pow
#print axioms SplitGrading.gr_conv_nilpotent_iff
#print axioms SplitGrading.gr_end_pow
#print axioms SplitGrading.gr_unipotent
#print axioms SplitGrading.gr_order
#print axioms SplitGrading.gr_square_order
#print axioms SplitGrading.gr_shift
#print axioms SplitGrading.gr_power
#print axioms SplitGrading.gr_sub
#print axioms SplitGrading.gr_qexp
#print axioms SplitGrading.filtered_qexp
#print axioms SplitGrading.graded_qexp

-- Lemma 4.1 for connected rational bases.
#print axioms QuasiExponent.shift_formula
#print axioms QuasiExponent.transfer
#print axioms QuasiExponent.transfer_apply
#print axioms QuasiExponent.transfer_pow
#print axioms QuasiExponent.transfer_difference
#print axioms QuasiExponent.transfer_test
#print axioms QuasiExponent.transfer_baseChange
#print axioms QuasiExponent.det_sum_of_unipotent
#print axioms QuasiExponent.det_sum_of_nonunipotent
#print axioms QuasiExponent.constant_zero
#print axioms QuasiExponent.endHom_pow
#print axioms QuasiExponent.uniformBound
#print axioms QuasiExponent.periodDet
#print axioms QuasiExponent.uniformBound_eq
#print axioms QuasiExponent.periodDet_fiber
#print axioms QuasiExponent.periodDet_constant
#print axioms QuasiExponent.family
#print axioms QuasiExponent.fiberQexp
#print axioms QuasiExponent.fiberQexp_eq

-- Skew generation, Example 4.10 and Corollary 4.11.
#print axioms SplitGrading.tensor_mul_stage
#print axioms SkewGeneration.Degree
#print axioms SkewGeneration.stage
#print axioms SkewGeneration.generated
#print axioms SkewGeneration.exhaustive
#print axioms SkewGeneration.splitting
#print axioms SkewGeneration.stages
#print axioms SkewGeneration.stage_zero_le
#print axioms SkewGeneration.vanishes
#print axioms SkewGeneration.groupLike_mem
#print axioms SkewGeneration.pointed
#print axioms SkewGeneration.square_order
#print axioms SkewGeneration.quasi_exponent
#print axioms SkewGeneration.exponent_iff
#print axioms QuantumGroup.toral
#print axioms QuantumGroup.toral_commute
#print axioms QuantumGroup.toral_mem
#print axioms QuantumGroup.toral_inverse
#print axioms QuantumGroup.skew_generated
#print axioms QuantumGroup.toral_generators
#print axioms QuantumGroup.qexp_iff
#print axioms QuantumGroup.twist_order
#print axioms QuantumGroup.toral_subalgebra
#print axioms QuantumGroup.weight_period
#print axioms QuantumGroup.qexp_of_weight
#print axioms QuantumGroup.toral_of_zero_commutator
#print axioms QuantumGroup.vanish_of_toral
#print axioms QuantumGroup.trivial_of_toral
#print axioms QuantumGroup.diagonal_primitive
#print axioms QuantumGroup.qexp_root

-- Theorem 5.1 through injectivity on the displayed span. The coradical bound is explicit.
#print axioms SkewGeneration.weight_projection
#print axioms SkewGeneration.translates_independent
#print axioms SkewGeneration.injOn_span_of_independent
#print axioms QuantumGroup.dvd_coords
#print axioms QuantumGroup.toral_separation
#print axioms QuantumGroup.toral_abelian
#print axioms QuantumGroup.toral_word
#print axioms QuantumGroup.weight_ne_one
#print axioms QuantumGroup.roots_survive
#print axioms QuantumGroup.toral_faithful
#print axioms QuantumGroup.degreeVector_small
#print axioms QuantumGroup.degreeVector_injective
#print axioms QuantumGroup.directionWeight_injective
#print axioms QuantumGroup.direction_action
#print axioms QuantumGroup.direction_skew
#print axioms QuantumGroup.layerVector
#print axioms QuantumGroup.layer
#print axioms QuantumGroup.layer_independent
#print axioms QuantumGroup.layer_injective
#print axioms QuantumGroup.simple_of_layer

-- The first coradical bound from Borel projections and generators of their duals.
#print axioms TriangularDecomposition.product
#print axioms TriangularDecomposition.cv_product
#print axioms TriangularDecomposition.anti_product
#print axioms TriangularDecomposition.reconstruction
#print axioms TriangularDecomposition.first_order
#print axioms CoradicalGenerators.Presentation
#print axioms CoradicalGenerators.coordinate
#print axioms CoradicalGenerators.detects
#print axioms CoradicalGenerators.dimension
#print axioms CoradicalGenerators.image_eq_span
#print axioms QuantumGroup.first_map
#print axioms QuantumGroup.layer_first
#print axioms QuantumGroup.halfIndex_injective
#print axioms QuantumGroup.Half
#print axioms QuantumGroup.Half.fixed
#print axioms QuantumGroup.Half.mem
#print axioms QuantumGroup.Borel.Products
#print axioms QuantumGroup.Borel.coradical
#print axioms QuantumGroup.Borel.simple

-- Theorem 5.1 from paired Borels.
#print axioms TriangularDecomposition.descend
#print axioms TriangularDecomposition.SplitTorus
#print axioms TriangularDecomposition.relations
#print axioms TriangularDecomposition.Balanced
#print axioms TriangularDecomposition.Balanced.lift
#print axioms TriangularDecomposition.Balanced.projections
#print axioms QuantumGroup.Borel.radical_of_retract
#print axioms QuantumGroup.Borel.eval_mul
#print axioms QuantumGroup.Borel.vanish_of_weight
#print axioms QuantumGroup.Borel.Side
#print axioms QuantumGroup.Borel.Side.torus_val
#print axioms QuantumGroup.Borel.Side.normalize_toral
#print axioms QuantumGroup.Borel.Side.normalize
#print axioms QuantumGroup.Borel.Side.dualPresentation
#print axioms QuantumGroup.Borel.Side.contains
#print axioms QuantumGroup.Borel.Side.half
#print axioms QuantumGroup.Borel.product_surjective
#print axioms QuantumGroup.Borel.simple_of_pairing

-- The balanced coalgebra and the full multiplication kernel in Theorem 5.1.
#print axioms SkewGeneration.map_generated
#print axioms SkewGeneration.left
#print axioms SkewGeneration.right
#print axioms SkewGeneration.tensor
#print axioms SkewGeneration.radical
#print axioms SkewGeneration.quotient_pointed
#print axioms SkewGeneration.quotient_groupLike
#print axioms TriangularDecomposition.coideal_of_pair
#print axioms TriangularDecomposition.relations_coideal
#print axioms TriangularDecomposition.Space
#print axioms TriangularDecomposition.quotient
#print axioms TriangularDecomposition.balance
#print axioms TriangularDecomposition.quotient_surj
#print axioms TriangularDecomposition.lift_product
#print axioms TriangularDecomposition.mix
#print axioms TriangularDecomposition.shift
#print axioms TriangularDecomposition.mix_right
#print axioms TriangularDecomposition.mix_left
#print axioms TriangularDecomposition.mix_precomp
#print axioms TriangularDecomposition.reduce
#print axioms TriangularDecomposition.restore
#print axioms TriangularDecomposition.recover
#print axioms TriangularDecomposition.first_balanced
#print axioms TriangularDecomposition.first_image
#print axioms TriangularDecomposition.first_of_split
#print axioms QuantumGroup.Borel.Side.presentation
#print axioms QuantumGroup.Borel.Side.group
#print axioms QuantumGroup.Borel.Side.fixed
#print axioms QuantumGroup.Borel.Side.skew
#print axioms QuantumGroup.Borel.Side.root_skew
#print axioms QuantumGroup.Borel.Side.generated_top
#print axioms QuantumGroup.Borel.Side.vec
#print axioms QuantumGroup.Borel.Side.vec_image
#print axioms QuantumGroup.Borel.Side.vec_mem
#print axioms QuantumGroup.Borel.Side.first
#print axioms QuantumGroup.Borel.lifted
#print axioms QuantumGroup.Borel.lifted_pos
#print axioms QuantumGroup.Borel.lifted_neg
#print axioms QuantumGroup.Borel.lifted_image
#print axioms QuantumGroup.Borel.first_lifted
#print axioms QuantumGroup.Borel.kernel_eq
#print axioms QuantumGroup.Borel.simple_paired

-- Theorem 5.3 via faithful restriction and determinants.
#print axioms TwistedBy.relation
#print axioms TwistedBy.killed
#print axioms TwistedBy.identifies
#print axioms TwistedBy.conjugate
#print axioms TwistedBy.delta
#print axioms TwistedBy.antipode_image
#print axioms TwistedBy.hopf_relation
#print axioms TwistedBy.detects
#print axioms TwistedBy.action
#print axioms TwistedBy.elementary
#print axioms SmallDegree.moving_eigenvalue
#print axioms SmallDegree.central_det
#print axioms SmallDegree.commutative
#print axioms QuantumGroup.Borel.elementary

-- Theorem 5.7 via projective faithfulness and paired weights.
#print axioms SmallDegree.Weight
#print axioms SmallDegree.commuting
#print axioms SmallDegree.ordinary
#print axioms SmallDegree.weight_bound
#print axioms SmallDegree.by_weights
#print axioms SmallDegree.scalar
#print axioms SmallDegree.character
#print axioms SmallDegree.value
#print axioms SmallDegree.evaluate
#print axioms SmallDegree.weight_exists
#print axioms SmallDegree.cardinal
#print axioms SmallDegree.projective_bound
#print axioms SmallDegree.inverse_weight
#print axioms SmallDegree.selfdual_bound
#print axioms SmallDegree.rank_le
#print axioms TwistedBy.rightAntipode
#print axioms TwistedBy.conjugation
#print axioms TwistedBy.conjugation_tmul
#print axioms TwistedBy.adjoint
#print axioms TwistedBy.adjoint_nontrivial
#print axioms TwistedBy.scalar_adjoint
#print axioms TwistedBy.projective
#print axioms TwistedBy.invariant_form
#print axioms TwistedBy.rank_bounds
#print axioms QuantumGroup.noncentral
#print axioms QuantumGroup.Borel.rank_bounds

-- Theorems 5.1, 5.3 and 5.7 from a single pairing of the canonical halves.
#print axioms HopfReduction.restrictBialgebra
#print axioms SkewSubalgebra.Induced
#print axioms SkewSubalgebra.induced
#print axioms SkewSubalgebra.algebra
#print axioms SkewSubalgebra.torus_mem
#print axioms SkewSubalgebra.root_mem
#print axioms SkewSubalgebra.comul_mem
#print axioms SkewSubalgebra.antipode_mem
#print axioms SkewSubalgebra.structureOf
#print axioms ToralRetraction.restriction
#print axioms ToralRetraction.restriction_surj
#print axioms ToralRetraction.toral_surj
#print axioms ToralRetraction.bialgebra
#print axioms ToralRetraction.split
#print axioms SkewPairing.transpose
#print axioms SkewPairing.transpose_apply
#print axioms SkewPairing.Skew
#print axioms SkewPairing.opposite
#print axioms QuantumGroup.Borel.Canonical.X
#print axioms QuantumGroup.Borel.Canonical.skew
#print axioms QuantumGroup.Borel.Canonical.algebra
#print axioms QuantumGroup.Borel.Canonical.hopf
#print axioms QuantumGroup.Borel.Canonical.incl
#print axioms QuantumGroup.Borel.Canonical.incl_val
#print axioms QuantumGroup.Borel.Canonical.inj
#print axioms QuantumGroup.Borel.Canonical.root
#print axioms QuantumGroup.Borel.Canonical.reflect
#print axioms QuantumGroup.Borel.Canonical.group
#print axioms QuantumGroup.Borel.Canonical.torus
#print axioms QuantumGroup.Borel.Canonical.basis
#print axioms QuantumGroup.Borel.Canonical.toral
#print axioms QuantumGroup.Borel.Canonical.torus_injective
#print axioms QuantumGroup.Borel.Canonical.generate
#print axioms QuantumGroup.Borel.Canonical.root_skew
#print axioms QuantumGroup.Borel.Canonical.normal
#print axioms QuantumGroup.Borel.Canonical.retract
#print axioms QuantumGroup.Borel.Canonical.side
#print axioms QuantumGroup.Borel.Canonical.Paired
#print axioms QuantumGroup.Borel.Canonical.simple
#print axioms QuantumGroup.Borel.Canonical.elementary
#print axioms QuantumGroup.Borel.Canonical.rank_bounds

-- Sections 5.3 and 5.7, descent from the ordinary quantum group.
#print axioms cyclic_descent
#print axioms QuantumGroup.lowest_coefficient_zero
#print axioms QuantumGroup.lowest_coefficient_ext
#print axioms QuantumGroup.toral_character
#print axioms QuantumGroup.Borel.Side.evaluation
#print axioms QuantumGroup.Borel.Side.evaluation_torus
#print axioms QuantumGroup.Borel.Side.evaluation_root
#print axioms QuantumGroup.Borel.torus_coefficient
#print axioms QuantumGroup.Borel.coefficient_descends
#print axioms QuantumGroup.Borel.Canonical.lowest_coefficient
#print axioms QuantumGroup.Borel.Canonical.lowest_descent
#print axioms QuantumGroup.Borel.Canonical.lowest_bounds

-- Theorems 5.3 and 5.7, connected minuscule orbits.
#print axioms QuantumGroup.invariant_of_generators
#print axioms QuantumGroup.MinusculeOrbit.step_at
#print axioms QuantumGroup.MinusculeOrbit.ordinary_step
#print axioms QuantumGroup.MinusculeOrbit.ordinary_cyclic
#print axioms QuantumGroup.MinusculeOrbit.ordinary_separates
#print axioms QuantumGroup.MinusculeOrbit.diagonal_at
#print axioms QuantumGroup.MinusculeOrbit.pairing
#print axioms QuantumGroup.MinusculeOrbit.pairing_basis
#print axioms QuantumGroup.MinusculeOrbit.pairing_nondegenerate
#print axioms QuantumGroup.MinusculeOrbit.pairing_invariant
#print axioms QuantumGroup.MinusculeOrbit.exists_invariant
#print axioms QuantumGroup.Borel.Canonical.minuscule_bounds

-- Example 5.4 and Theorem 5.7, the defining representations in types A, C and D.
#print axioms QuantumGroup.MinusculeOrbit.vectorA
#print axioms QuantumGroup.MinusculeOrbit.vectorA_connected
#print axioms QuantumGroup.MinusculeOrbit.vectorA_low
#print axioms QuantumGroup.MinusculeOrbit.vectorA_edge
#print axioms QuantumGroup.MinusculeOrbit.Signed.row
#print axioms QuantumGroup.MinusculeOrbit.Signed.coord
#print axioms QuantumGroup.MinusculeOrbit.Signed.vector
#print axioms QuantumGroup.MinusculeOrbit.Signed.low
#print axioms QuantumGroup.MinusculeOrbit.Signed.edge
#print axioms QuantumGroup.MinusculeOrbit.Signed.connected
#print axioms QuantumGroup.MinusculeOrbit.Signed.opposite
#print axioms QuantumGroup.Borel.Canonical.typeA_bounds
#print axioms QuantumGroup.Borel.Canonical.typeCD_bounds

-- Example 5.4 and Theorem 5.7, the odd orthogonal defining representation.
#print axioms QuantumGroup.invariant_of_coefficients
#print axioms QuantumGroup.invariant_of_extremal
#print axioms QuantumGroup.OddVector.graph
#print axioms QuantumGroup.OddVector.row
#print axioms QuantumGroup.OddVector.coord
#print axioms QuantumGroup.OddVector.arrow
#print axioms QuantumGroup.OddVector.follow
#print axioms QuantumGroup.OddVector.path
#print axioms QuantumGroup.OddVector.triple
#print axioms QuantumGroup.OddVector.alternating
#print axioms QuantumGroup.OddVector.cross
#print axioms QuantumGroup.OddVector.twice
#print axioms QuantumGroup.OddVector.distant
#print axioms QuantumGroup.OddVector.step_scale
#print axioms QuantumGroup.OddVector.bond
#print axioms QuantumGroup.OddVector.comm
#print axioms QuantumGroup.OddVector.valid
#print axioms QuantumGroup.OddVector.two_ne
#print axioms QuantumGroup.OddVector.adjacent
#print axioms QuantumGroup.OddVector.reach
#print axioms QuantumGroup.OddVector.spans
#print axioms QuantumGroup.OddVector.extremal
#print axioms QuantumGroup.OddVector.down_at
#print axioms QuantumGroup.OddVector.separates
#print axioms QuantumGroup.OddVector.away
#print axioms QuantumGroup.OddVector.raise
#print axioms QuantumGroup.OddVector.lower
#print axioms QuantumGroup.OddVector.character
#print axioms QuantumGroup.OddVector.wt
#print axioms QuantumGroup.OddVector.opposite
#print axioms QuantumGroup.OddVector.dual
#print axioms QuantumGroup.OddVector.form
#print axioms QuantumGroup.OddVector.moves
#print axioms QuantumGroup.Borel.Canonical.typeB_bounds

-- Section 5, the literal simple-root presentation in type A₂.
#print axioms QuantumGroup.SimplePower
#print axioms QuantumGroup.simpleIdeal
#print axioms QuantumGroup.SimpleQuotient
#print axioms QuantumGroup.project
#print axioms QuantumGroup.simple_powers
#print axioms QuantumGroup.powerLift
#print axioms QuantumGroup.powerLift_project
#print axioms QuantumGroup.Oscillator.datum
#print axioms QuantumGroup.Oscillator.stop
#print axioms QuantumGroup.Oscillator.recurrence
#print axioms QuantumGroup.Oscillator.diff
#print axioms QuantumGroup.Oscillator.genOp
#print axioms QuantumGroup.Oscillator.apply
#print axioms QuantumGroup.Oscillator.expansion
#print axioms QuantumGroup.Oscillator.both
#print axioms QuantumGroup.Oscillator.relations
#print axioms QuantumGroup.Oscillator.multiple
#print axioms QuantumGroup.Oscillator.descending
#print axioms QuantumGroup.Oscillator.ascending
#print axioms QuantumGroup.Oscillator.nilpotent
#print axioms QuantumGroup.Oscillator.toral
#print axioms QuantumGroup.Oscillator.shift
#print axioms QuantumGroup.Oscillator.independent
#print axioms QuantumGroup.Oscillator.shift_independent
#print axioms QuantumGroup.Oscillator.admissible
#print axioms QuantumGroup.Oscillator.infinite

-- Section 5, the Hopf ideal omitted by the literal reading of the presentation.
#print axioms skew_span_hopf
#print axioms QuantumGroup.skew_E_pow
#print axioms QuantumGroup.skew_F_pow
#print axioms QuantumGroup.simpleIdeal_hopf
#print axioms QuantumGroup.finite_simple_powers
#print axioms QuantumGroup.SingleEdge.parameter
#print axioms QuantumGroup.SingleEdge.coproduct_root
#print axioms QuantumGroup.SingleEdge.toral_root
#print axioms QuantumGroup.SingleEdge.torus_one
#print axioms QuantumGroup.SingleEdge.torus_two
#print axioms QuantumGroup.SingleEdge.twist_left
#print axioms QuantumGroup.SingleEdge.twist_right
#print axioms QuantumGroup.SingleEdge.plane_outer
#print axioms QuantumGroup.SingleEdge.plane_first
#print axioms QuantumGroup.SingleEdge.plane_last
#print axioms QuantumGroup.SingleEdge.coproduct_power
#print axioms QuantumGroup.SingleEdge.primitive_power
#print axioms QuantumGroup.SingleEdge.finite_power
#print axioms QuantumGroup.Oscillator.composite
#print axioms QuantumGroup.Oscillator.unbounded
#print axioms QuantumGroup.Oscillator.detects
#print axioms QuantumGroup.Oscillator.diagonal
#print axioms QuantumGroup.Oscillator.powerHopf
#print axioms QuantumGroup.Oscillator.proper_hopf_ideal
#print axioms QuantumGroup.Oscillator.order_five

-- Corollary 3.6 over the original field, including the explicit nilpotence bound.
#print axioms QuantumDouble.Scalar.extend_mul
#print axioms QuantumDouble.Scalar.inverse_extend
#print axioms QuantumDouble.Scalar.translate_extend
#print axioms QuantumDouble.Scalar.dual_comul_extend
#print axioms QuantumDouble.Scalar.extend_basis
#print axioms QuantumDouble.Scalar.cross_extend
#print axioms QuantumDouble.Scalar.lift_bijective
#print axioms QuantumDouble.Scalar.lift_comul_left
#print axioms QuantumDouble.Scalar.lift_comul_right
#print axioms QuantumDouble.Scalar.lift_counit_left
#print axioms QuantumDouble.Scalar.lift_counit_right
#print axioms QuantumDouble.Scalar.equiv
#print axioms QuantumDouble.Scalar.equiv_left
#print axioms QuantumDouble.Scalar.equiv_right
#print axioms QuantumDouble.Scalar.liftTwo_injective
#print axioms QuantumDouble.Scalar.map_R
#print axioms QuantumDouble.Scalar.map_monodromy
#print axioms QuantumDouble.Scalar.monodromy_iff
#print axioms QuantumDouble.Scalar.double_iff
#print axioms QuasiExponent.to_double_split

-- Section 5, cyclic modules and the universal matrix of word coefficients.
#print axioms CyclicCoefficient.action_vector
#print axioms CyclicCoefficient.cyclic
#print axioms CyclicCoefficient.realize
#print axioms CyclicCoefficient.separates
#print axioms CyclicCoefficient.minimal
#print axioms CyclicCoefficient.dimension
#print axioms QuantumGroup.Borel.Canonical.lowest_form
#print axioms QuantumGroup.Borel.Canonical.word_span
#print axioms QuantumGroup.Borel.Canonical.realize_weight
#print axioms QuantumGroup.Borel.Canonical.LowestForm.normalized
#print axioms QuantumGroup.Borel.Canonical.LowestForm.low
#print axioms QuantumGroup.Borel.Canonical.LowestForm.eigen
#print axioms QuantumGroup.Borel.Canonical.LowestForm.top
#print axioms QuantumGroup.Borel.Canonical.LowestForm.nontrivial
#print axioms QuantumGroup.Borel.Canonical.LowestForm.dimension
#print axioms QuantumGroup.WordCoefficient.map_lower
#print axioms QuantumGroup.WordCoefficient.map_run
#print axioms QuantumGroup.WordCoefficient.number_one
#print axioms QuantumGroup.WordCoefficient.specialize_number
#print axioms QuantumGroup.WordCoefficient.specialize
#print axioms QuantumGroup.WordCoefficient.classical
#print axioms QuantumGroup.WordCoefficient.Rules.lowering
#print axioms QuantumGroup.WordCoefficient.Rules.evaluate
#print axioms QuantumGroup.WordCoefficient.Rules.coefficient
#print axioms QuantumGroup.WordCoefficient.quantum_rules
#print axioms QuantumGroup.Borel.Canonical.LowestForm.word_value
#print axioms QuantumGroup.Borel.Canonical.LowestForm.word_dimension
#print axioms QuantumGroup.Borel.Canonical.elementary_of_word_dimension
