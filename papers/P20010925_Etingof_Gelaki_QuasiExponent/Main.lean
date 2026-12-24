/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 18:52:03 +08:00
-/
module

public import CatLib.HopfAlgebra.QuasiExponent.Naturality
public import CatLib.HopfAlgebra.QuasiExponent.Pointed
public import CatLib.HopfAlgebra.QuasiExponent.Twist
public import CatLib.Models.FiniteGroupRepresentations.IsocategoricalExponent
public import CatLib.HopfAlgebra.QuasiExponent.Opposite
public import CatLib.HopfAlgebra.QuasiExponent.Double
public import CatLib.HopfAlgebra.QuasiExponent.Filtered
public import CatLib.HopfAlgebra.QuasiExponent.PeriodDeterminant
public import CatLib.HopfAlgebra.QuasiExponent.QuantumGroup
public import CatLib.HopfAlgebra.Quantum.FirstLayer
public import CatLib.HopfAlgebra.Quantum.BorelLayer
public import CatLib.HopfAlgebra.Quantum.BorelPairing
public import CatLib.HopfAlgebra.Quantum.PairedSimplicity
public import CatLib.HopfAlgebra.Quantum.TwistedElementary
public import CatLib.HopfAlgebra.Quantum.TwistedRank
public import CatLib.HopfAlgebra.Quantum.PairedQuotient
public import CatLib.HopfAlgebra.Quantum.LowestBounds
public import CatLib.HopfAlgebra.Quantum.MinusculeBounds
public import CatLib.HopfAlgebra.Quantum.ClassicalBounds
public import CatLib.HopfAlgebra.Quantum.OddVectorBounds
public import CatLib.HopfAlgebra.Quantum.SimplePowers
public import CatLib.HopfAlgebra.Quantum.LiteralPresentation
public import CatLib.HopfAlgebra.QuantumDouble.ScalarMonodromy
public import CatLib.HopfAlgebra.Quantum.QuantumCoefficient

/-! # On the quasi-exponent of finite-dimensional Hopf algebras

Pavel Etingof and Shlomo Gelaki, [arXiv:math/0109196v2](https://arxiv.org/abs/math/0109196v2).
-/

open CatLib

-- Definition 2.1 and Remark 2.2.
#check QuasiExponent.Near.torsion_part
#check QuasiExponent.Near.torsion_eq
#check QuasiExponent.Near.unique
#check QuasiExponent.part
#check QuasiExponent.near_part
#check QuasiExponent.qexp
#check QuasiExponent.dvd_bound
#check QuasiExponent.positive
#check QuasiExponent.dvd_iff
#check QuasiExponent.least
#check QuasiExponent.dvd_exponent
#check QuasiExponent.eq_exponent
#check QuasiExponent.semisimple

-- Proposition 2.3 and Corollary 2.4.
#check QuasiExponent.decode_aeval
#check QuasiExponent.embed_aeval
#check QuasiExponent.powerSum_iff
#check QuasiExponent.rSum_iff
#check QuasiExponent.difference_test
#check QuasiExponent.power_test
#check QuasiExponent.r_test

-- Proposition 2.5(1, 2, 5, 6).
#check QuasiExponent.map_difference
#check QuasiExponent.subalgebra
#check QuasiExponent.quotient
#check QuasiExponent.baseChange
#check QuasiExponent.groupLike_order
#check QuasiExponent.central_of_power
#check QuasiExponent.central
#check QuasiExponent.square_order
#check QuasiExponent.trivial_of_one

-- Proposition 3.2, Theorem 3.3, Remark 3.4 and Corollary 3.5.
#check QuasiExponent.grouplike_polynomial
#check QuasiExponent.groupLike_part
#check QuasiExponent.monodromy_test
#check QuasiExponent.groupLike_eq_one
#check QuasiExponent.unique_solution
#check QuasiExponent.unipotent_product
#check QuasiExponent.invariant
#check QuasiExponent.twist
#check QuasiExponent.balance_iff
#check QuasiExponent.balance
#check QuasiExponent.balance_unique
#check QuasiExponent.map_power
#check QuasiExponent.doubleEquiv
#check QuasiExponent.twist_power
#check QuasiExponent.twist_group_dvd

-- Theorem 4.4 and Corollary 4.5.
#check dual_subalgebra_eq_top
#check finite_order_eq_one_of_first
#check QuasiExponent.group_exponent_dvd
#check QuasiExponent.square_skew
#check QuasiExponent.skew_fixed
#check QuasiExponent.pointed_square
#check QuasiExponent.pointed_square_dimension

-- Theorem 4.6, Corollaries 4.7–4.8 and Example 4.9.
#check IsPointedCoalgebra.coefficient_mem
#check IsPointedCoalgebra.nilpotent
#check QuasiExponent.power_add
#check QuasiExponent.power_period
#check QuasiExponent.difference_period
#check QuasiExponent.convolution_test
#check QuasiExponent.group_dvd
#check QuasiExponent.pointed
#check QuasiExponent.pointed_twist_dvd
#check QuasiExponent.pointed_twist
#check QuasiExponent.group_algebra
#check Isocategorical.exponent_eq

-- Proposition 2.5(3, 4, 7), including reversal of uniform braiding periods.
#check BraidingPeriod.reverse_iff
#check BraidingPeriod.braided_iff
#check BraidingPeriod.center_reverse_iff
#check QuasiExponent.transpose_shift
#check QuasiExponent.transpose_shift_pow
#check QuasiExponent.power_last
#check QuasiExponent.transpose_power
#check QuasiExponent.transpose_difference
#check QuasiExponent.transpose_zero
#check QuasiExponent.dual
#check QuasiExponent.shift_tmul
#check QuasiExponent.power_tmul
#check QuasiExponent.difference_later
#check QuasiExponent.tensor_difference
#check QuasiExponent.tensor_left
#check QuasiExponent.tensor_right
#check QuasiExponent.tensor
#check QuasiExponent.reverse_period
#check QuasiExponent.reverse_exponent
#check QuasiExponent.reverse_invariant
#check QuasiExponent.congr
#check QuasiExponent.opposite
#check QuasiExponent.coopposite
#check QuasiExponent.dual_cop

-- Corollary 3.6 and the ordinary exponent.
#check BraidingPeriod.pair
#check BraidingPeriod.of_epi
#check BraidingPeriod.pair_epi
#check BraidingPeriod.factorizable
#check BraidingPeriod.of_center
#check BraidingPeriod.double_center
#check QuasiExponent.double_test
#check QuasiExponent.from_double
#check QuasiExponent.to_double
#check QuasiExponent.exponent_double
#check QuasiExponent.double

-- Filtered and graded Hopf algebras, nilpotent quotients and the Chevalley property.
#check QuasiExponent.convolution_pow_mem
#check QuasiExponent.convolution_nilpotent
#check QuasiExponent.nilpotent_kernel
#check QuasiExponent.groupLike_quotient
#check QuasiExponent.pivotal_quotient
#check QuasiExponent.triangular_chevalley
#check SplitGrading.bounded
#check SplitGrading.conv_zero_stage
#check SplitGrading.conv_nilpotent
#check SplitGrading.conv_filtered
#check SplitGrading.gr_conv
#check SplitGrading.conv_one_filtered
#check SplitGrading.gr_conv_one
#check SplitGrading.gr_conv_pow
#check SplitGrading.gr_conv_nilpotent_iff
#check SplitGrading.gr_end_pow
#check SplitGrading.gr_unipotent
#check SplitGrading.gr_order
#check SplitGrading.gr_square_order
#check SplitGrading.gr_shift
#check SplitGrading.gr_power
#check SplitGrading.gr_sub
#check SplitGrading.gr_qexp
#check SplitGrading.filtered_qexp
#check SplitGrading.graded_qexp

-- Lemma 4.1 for connected rational bases.
#check QuasiExponent.shift_formula
#check QuasiExponent.transfer
#check QuasiExponent.transfer_apply
#check QuasiExponent.transfer_pow
#check QuasiExponent.transfer_difference
#check QuasiExponent.transfer_test
#check QuasiExponent.transfer_baseChange
#check QuasiExponent.det_sum_of_unipotent
#check QuasiExponent.det_sum_of_nonunipotent
#check QuasiExponent.constant_zero
#check QuasiExponent.endHom_pow
#check QuasiExponent.uniformBound
#check QuasiExponent.periodDet
#check QuasiExponent.uniformBound_eq
#check QuasiExponent.periodDet_fiber
#check QuasiExponent.periodDet_constant
#check QuasiExponent.family
#check QuasiExponent.fiberQexp
#check QuasiExponent.fiberQexp_eq

-- Skew generation, Example 4.10 and Corollary 4.11.
#check SplitGrading.tensor_mul_stage
#check SkewGeneration.Degree
#check SkewGeneration.stage
#check SkewGeneration.generated
#check SkewGeneration.exhaustive
#check SkewGeneration.splitting
#check SkewGeneration.stages
#check SkewGeneration.stage_zero_le
#check SkewGeneration.vanishes
#check SkewGeneration.groupLike_mem
#check SkewGeneration.pointed
#check SkewGeneration.square_order
#check SkewGeneration.quasi_exponent
#check SkewGeneration.exponent_iff
#check QuantumGroup.toral
#check QuantumGroup.toral_commute
#check QuantumGroup.toral_mem
#check QuantumGroup.toral_inverse
#check QuantumGroup.skew_generated
#check QuantumGroup.toral_generators
#check QuantumGroup.qexp_iff
#check QuantumGroup.twist_order
#check QuantumGroup.toral_subalgebra
#check QuantumGroup.weight_period
#check QuantumGroup.qexp_of_weight
#check QuantumGroup.toral_of_zero_commutator
#check QuantumGroup.vanish_of_toral
#check QuantumGroup.trivial_of_toral
#check QuantumGroup.diagonal_primitive
#check QuantumGroup.qexp_root

-- Theorem 5.1 through injectivity on the displayed span. The coradical bound is explicit.
#check SkewGeneration.weight_projection
#check SkewGeneration.translates_independent
#check SkewGeneration.injOn_span_of_independent
#check QuantumGroup.dvd_coords
#check QuantumGroup.toral_separation
#check QuantumGroup.toral_abelian
#check QuantumGroup.toral_word
#check QuantumGroup.weight_ne_one
#check QuantumGroup.roots_survive
#check QuantumGroup.toral_faithful
#check QuantumGroup.degreeVector_small
#check QuantumGroup.degreeVector_injective
#check QuantumGroup.directionWeight_injective
#check QuantumGroup.direction_action
#check QuantumGroup.direction_skew
#check QuantumGroup.layerVector
#check QuantumGroup.layer
#check QuantumGroup.layer_independent
#check QuantumGroup.layer_injective
#check QuantumGroup.simple_of_layer

-- The first coradical bound from Borel projections and generators of their duals.
#check TriangularDecomposition.product
#check TriangularDecomposition.cv_product
#check TriangularDecomposition.anti_product
#check TriangularDecomposition.reconstruction
#check TriangularDecomposition.first_order
#check CoradicalGenerators.Presentation
#check CoradicalGenerators.coordinate
#check CoradicalGenerators.detects
#check CoradicalGenerators.dimension
#check CoradicalGenerators.image_eq_span
#check QuantumGroup.first_map
#check QuantumGroup.layer_first
#check QuantumGroup.halfIndex_injective
#check QuantumGroup.Half
#check QuantumGroup.Half.fixed
#check QuantumGroup.Half.mem
#check QuantumGroup.Borel.Products
#check QuantumGroup.Borel.coradical
#check QuantumGroup.Borel.simple

-- Theorem 5.1 from paired Borels.
#check TriangularDecomposition.descend
#check TriangularDecomposition.SplitTorus
#check TriangularDecomposition.relations
#check TriangularDecomposition.Balanced
#check TriangularDecomposition.Balanced.lift
#check TriangularDecomposition.Balanced.projections
#check QuantumGroup.Borel.radical_of_retract
#check QuantumGroup.Borel.eval_mul
#check QuantumGroup.Borel.vanish_of_weight
#check QuantumGroup.Borel.Side
#check QuantumGroup.Borel.Side.torus_val
#check QuantumGroup.Borel.Side.normalize_toral
#check QuantumGroup.Borel.Side.normalize
#check QuantumGroup.Borel.Side.dualPresentation
#check QuantumGroup.Borel.Side.contains
#check QuantumGroup.Borel.Side.half
#check QuantumGroup.Borel.product_surjective
#check QuantumGroup.Borel.simple_of_pairing

-- The balanced coalgebra and the full multiplication kernel in Theorem 5.1.
#check SkewGeneration.map_generated
#check SkewGeneration.left
#check SkewGeneration.right
#check SkewGeneration.tensor
#check SkewGeneration.radical
#check SkewGeneration.quotient_pointed
#check SkewGeneration.quotient_groupLike
#check TriangularDecomposition.coideal_of_pair
#check TriangularDecomposition.relations_coideal
#check TriangularDecomposition.Space
#check TriangularDecomposition.quotient
#check TriangularDecomposition.balance
#check TriangularDecomposition.quotient_surj
#check TriangularDecomposition.lift_product
#check TriangularDecomposition.mix
#check TriangularDecomposition.shift
#check TriangularDecomposition.mix_right
#check TriangularDecomposition.mix_left
#check TriangularDecomposition.mix_precomp
#check TriangularDecomposition.reduce
#check TriangularDecomposition.restore
#check TriangularDecomposition.recover
#check TriangularDecomposition.first_balanced
#check TriangularDecomposition.first_image
#check TriangularDecomposition.first_of_split
#check QuantumGroup.Borel.Side.presentation
#check QuantumGroup.Borel.Side.group
#check QuantumGroup.Borel.Side.fixed
#check QuantumGroup.Borel.Side.skew
#check QuantumGroup.Borel.Side.root_skew
#check QuantumGroup.Borel.Side.generated_top
#check QuantumGroup.Borel.Side.vec
#check QuantumGroup.Borel.Side.vec_image
#check QuantumGroup.Borel.Side.vec_mem
#check QuantumGroup.Borel.Side.first
#check QuantumGroup.Borel.lifted
#check QuantumGroup.Borel.lifted_pos
#check QuantumGroup.Borel.lifted_neg
#check QuantumGroup.Borel.lifted_image
#check QuantumGroup.Borel.first_lifted
#check QuantumGroup.Borel.kernel_eq
#check QuantumGroup.Borel.simple_paired

-- Theorem 5.3 via faithful restriction and determinants.
#check TwistedBy.relation
#check TwistedBy.killed
#check TwistedBy.identifies
#check TwistedBy.conjugate
#check TwistedBy.delta
#check TwistedBy.antipode_image
#check TwistedBy.hopf_relation
#check TwistedBy.detects
#check TwistedBy.action
#check TwistedBy.elementary
#check SmallDegree.moving_eigenvalue
#check SmallDegree.central_det
#check SmallDegree.commutative
#check QuantumGroup.Borel.elementary

-- Theorem 5.7 via projective faithfulness and paired weights.
#check SmallDegree.Weight
#check SmallDegree.commuting
#check SmallDegree.ordinary
#check SmallDegree.weight_bound
#check SmallDegree.by_weights
#check SmallDegree.scalar
#check SmallDegree.character
#check SmallDegree.value
#check SmallDegree.evaluate
#check SmallDegree.weight_exists
#check SmallDegree.cardinal
#check SmallDegree.projective_bound
#check SmallDegree.inverse_weight
#check SmallDegree.selfdual_bound
#check SmallDegree.rank_le
#check TwistedBy.rightAntipode
#check TwistedBy.conjugation
#check TwistedBy.conjugation_tmul
#check TwistedBy.adjoint
#check TwistedBy.adjoint_nontrivial
#check TwistedBy.scalar_adjoint
#check TwistedBy.projective
#check TwistedBy.invariant_form
#check TwistedBy.rank_bounds
#check QuantumGroup.noncentral
#check QuantumGroup.Borel.rank_bounds

-- Theorems 5.1, 5.3 and 5.7 from a single pairing of the canonical halves.
#check HopfReduction.restrictBialgebra
#check SkewSubalgebra.Induced
#check SkewSubalgebra.induced
#check SkewSubalgebra.algebra
#check SkewSubalgebra.torus_mem
#check SkewSubalgebra.root_mem
#check SkewSubalgebra.comul_mem
#check SkewSubalgebra.antipode_mem
#check SkewSubalgebra.structureOf
#check ToralRetraction.restriction
#check ToralRetraction.restriction_surj
#check ToralRetraction.toral_surj
#check ToralRetraction.bialgebra
#check ToralRetraction.split
#check SkewPairing.transpose
#check SkewPairing.transpose_apply
#check SkewPairing.Skew
#check SkewPairing.opposite
#check QuantumGroup.Borel.Canonical.X
#check QuantumGroup.Borel.Canonical.skew
#check QuantumGroup.Borel.Canonical.algebra
#check QuantumGroup.Borel.Canonical.hopf
#check QuantumGroup.Borel.Canonical.incl
#check QuantumGroup.Borel.Canonical.incl_val
#check QuantumGroup.Borel.Canonical.inj
#check QuantumGroup.Borel.Canonical.root
#check QuantumGroup.Borel.Canonical.reflect
#check QuantumGroup.Borel.Canonical.group
#check QuantumGroup.Borel.Canonical.torus
#check QuantumGroup.Borel.Canonical.basis
#check QuantumGroup.Borel.Canonical.toral
#check QuantumGroup.Borel.Canonical.torus_injective
#check QuantumGroup.Borel.Canonical.generate
#check QuantumGroup.Borel.Canonical.root_skew
#check QuantumGroup.Borel.Canonical.normal
#check QuantumGroup.Borel.Canonical.retract
#check QuantumGroup.Borel.Canonical.side
#check QuantumGroup.Borel.Canonical.Paired
#check QuantumGroup.Borel.Canonical.simple
#check QuantumGroup.Borel.Canonical.elementary
#check QuantumGroup.Borel.Canonical.rank_bounds

-- Sections 5.3 and 5.7, descent from the ordinary quantum group.
#check cyclic_descent
#check QuantumGroup.lowest_coefficient_zero
#check QuantumGroup.lowest_coefficient_ext
#check QuantumGroup.toral_character
#check QuantumGroup.Borel.Side.evaluation
#check QuantumGroup.Borel.Side.evaluation_torus
#check QuantumGroup.Borel.Side.evaluation_root
#check QuantumGroup.Borel.torus_coefficient
#check QuantumGroup.Borel.coefficient_descends
#check QuantumGroup.Borel.Canonical.lowest_coefficient
#check QuantumGroup.Borel.Canonical.lowest_descent
#check QuantumGroup.Borel.Canonical.lowest_bounds

-- Theorems 5.3 and 5.7, connected minuscule orbits.
#check QuantumGroup.invariant_of_generators
#check QuantumGroup.MinusculeOrbit.step_at
#check QuantumGroup.MinusculeOrbit.ordinary_step
#check QuantumGroup.MinusculeOrbit.ordinary_cyclic
#check QuantumGroup.MinusculeOrbit.ordinary_separates
#check QuantumGroup.MinusculeOrbit.diagonal_at
#check QuantumGroup.MinusculeOrbit.pairing
#check QuantumGroup.MinusculeOrbit.pairing_basis
#check QuantumGroup.MinusculeOrbit.pairing_nondegenerate
#check QuantumGroup.MinusculeOrbit.pairing_invariant
#check QuantumGroup.MinusculeOrbit.exists_invariant
#check QuantumGroup.Borel.Canonical.minuscule_bounds

-- Example 5.4 and Theorem 5.7, the defining representations in types A, C and D.
#check QuantumGroup.MinusculeOrbit.vectorA
#check QuantumGroup.MinusculeOrbit.vectorA_connected
#check QuantumGroup.MinusculeOrbit.vectorA_low
#check QuantumGroup.MinusculeOrbit.vectorA_edge
#check QuantumGroup.MinusculeOrbit.Signed.row
#check QuantumGroup.MinusculeOrbit.Signed.coord
#check QuantumGroup.MinusculeOrbit.Signed.vector
#check QuantumGroup.MinusculeOrbit.Signed.low
#check QuantumGroup.MinusculeOrbit.Signed.edge
#check QuantumGroup.MinusculeOrbit.Signed.connected
#check QuantumGroup.MinusculeOrbit.Signed.opposite
#check QuantumGroup.Borel.Canonical.typeA_bounds
#check QuantumGroup.Borel.Canonical.typeCD_bounds

-- Example 5.4 and Theorem 5.7, the odd orthogonal defining representation.
#check QuantumGroup.invariant_of_coefficients
#check QuantumGroup.invariant_of_extremal
#check QuantumGroup.OddVector.graph
#check QuantumGroup.OddVector.row
#check QuantumGroup.OddVector.coord
#check QuantumGroup.OddVector.arrow
#check QuantumGroup.OddVector.follow
#check QuantumGroup.OddVector.path
#check QuantumGroup.OddVector.triple
#check QuantumGroup.OddVector.alternating
#check QuantumGroup.OddVector.cross
#check QuantumGroup.OddVector.twice
#check QuantumGroup.OddVector.distant
#check QuantumGroup.OddVector.step_scale
#check QuantumGroup.OddVector.bond
#check QuantumGroup.OddVector.comm
#check QuantumGroup.OddVector.valid
#check QuantumGroup.OddVector.two_ne
#check QuantumGroup.OddVector.adjacent
#check QuantumGroup.OddVector.reach
#check QuantumGroup.OddVector.spans
#check QuantumGroup.OddVector.extremal
#check QuantumGroup.OddVector.down_at
#check QuantumGroup.OddVector.separates
#check QuantumGroup.OddVector.away
#check QuantumGroup.OddVector.raise
#check QuantumGroup.OddVector.lower
#check QuantumGroup.OddVector.character
#check QuantumGroup.OddVector.wt
#check QuantumGroup.OddVector.opposite
#check QuantumGroup.OddVector.dual
#check QuantumGroup.OddVector.form
#check QuantumGroup.OddVector.moves
#check QuantumGroup.Borel.Canonical.typeB_bounds

-- Section 5, the literal simple-root presentation in type A₂.
#check QuantumGroup.SimplePower
#check QuantumGroup.simpleIdeal
#check QuantumGroup.SimpleQuotient
#check QuantumGroup.project
#check QuantumGroup.simple_powers
#check QuantumGroup.powerLift
#check QuantumGroup.powerLift_project
#check QuantumGroup.Oscillator.datum
#check QuantumGroup.Oscillator.stop
#check QuantumGroup.Oscillator.recurrence
#check QuantumGroup.Oscillator.diff
#check QuantumGroup.Oscillator.genOp
#check QuantumGroup.Oscillator.apply
#check QuantumGroup.Oscillator.expansion
#check QuantumGroup.Oscillator.both
#check QuantumGroup.Oscillator.relations
#check QuantumGroup.Oscillator.multiple
#check QuantumGroup.Oscillator.descending
#check QuantumGroup.Oscillator.ascending
#check QuantumGroup.Oscillator.nilpotent
#check QuantumGroup.Oscillator.toral
#check QuantumGroup.Oscillator.shift
#check QuantumGroup.Oscillator.independent
#check QuantumGroup.Oscillator.shift_independent
#check QuantumGroup.Oscillator.admissible
#check QuantumGroup.Oscillator.infinite

-- Section 5, the Hopf ideal omitted by the literal reading of the presentation.
#check skew_span_hopf
#check QuantumGroup.skew_E_pow
#check QuantumGroup.skew_F_pow
#check QuantumGroup.simpleIdeal_hopf
#check QuantumGroup.finite_simple_powers
#check QuantumGroup.SingleEdge.parameter
#check QuantumGroup.SingleEdge.coproduct_root
#check QuantumGroup.SingleEdge.toral_root
#check QuantumGroup.SingleEdge.torus_one
#check QuantumGroup.SingleEdge.torus_two
#check QuantumGroup.SingleEdge.twist_left
#check QuantumGroup.SingleEdge.twist_right
#check QuantumGroup.SingleEdge.plane_outer
#check QuantumGroup.SingleEdge.plane_first
#check QuantumGroup.SingleEdge.plane_last
#check QuantumGroup.SingleEdge.coproduct_power
#check QuantumGroup.SingleEdge.primitive_power
#check QuantumGroup.SingleEdge.finite_power
#check QuantumGroup.Oscillator.composite
#check QuantumGroup.Oscillator.unbounded
#check QuantumGroup.Oscillator.detects
#check QuantumGroup.Oscillator.diagonal
#check QuantumGroup.Oscillator.powerHopf
#check QuantumGroup.Oscillator.proper_hopf_ideal
#check QuantumGroup.Oscillator.order_five

-- Corollary 3.6 over the original field, including the explicit nilpotence bound.
#check QuantumDouble.Scalar.extend_mul
#check QuantumDouble.Scalar.inverse_extend
#check QuantumDouble.Scalar.translate_extend
#check QuantumDouble.Scalar.dual_comul_extend
#check QuantumDouble.Scalar.extend_basis
#check QuantumDouble.Scalar.cross_extend
#check QuantumDouble.Scalar.lift_bijective
#check QuantumDouble.Scalar.lift_comul_left
#check QuantumDouble.Scalar.lift_comul_right
#check QuantumDouble.Scalar.lift_counit_left
#check QuantumDouble.Scalar.lift_counit_right
#check QuantumDouble.Scalar.equiv
#check QuantumDouble.Scalar.equiv_left
#check QuantumDouble.Scalar.equiv_right
#check QuantumDouble.Scalar.liftTwo_injective
#check QuantumDouble.Scalar.map_R
#check QuantumDouble.Scalar.map_monodromy
#check QuantumDouble.Scalar.monodromy_iff
#check QuantumDouble.Scalar.double_iff
#check QuasiExponent.to_double_split

-- Section 5, cyclic modules and the universal matrix of word coefficients.
#check CyclicCoefficient.action_vector
#check CyclicCoefficient.cyclic
#check CyclicCoefficient.realize
#check CyclicCoefficient.separates
#check CyclicCoefficient.minimal
#check CyclicCoefficient.dimension
#check QuantumGroup.Borel.Canonical.lowest_form
#check QuantumGroup.Borel.Canonical.word_span
#check QuantumGroup.Borel.Canonical.realize_weight
#check QuantumGroup.Borel.Canonical.LowestForm.normalized
#check QuantumGroup.Borel.Canonical.LowestForm.low
#check QuantumGroup.Borel.Canonical.LowestForm.eigen
#check QuantumGroup.Borel.Canonical.LowestForm.top
#check QuantumGroup.Borel.Canonical.LowestForm.nontrivial
#check QuantumGroup.Borel.Canonical.LowestForm.dimension
#check QuantumGroup.WordCoefficient.map_lower
#check QuantumGroup.WordCoefficient.map_run
#check QuantumGroup.WordCoefficient.number_one
#check QuantumGroup.WordCoefficient.specialize_number
#check QuantumGroup.WordCoefficient.specialize
#check QuantumGroup.WordCoefficient.classical
#check QuantumGroup.WordCoefficient.Rules.lowering
#check QuantumGroup.WordCoefficient.Rules.evaluate
#check QuantumGroup.WordCoefficient.Rules.coefficient
#check QuantumGroup.WordCoefficient.quantum_rules
#check QuantumGroup.Borel.Canonical.LowestForm.word_value
#check QuantumGroup.Borel.Canonical.LowestForm.word_dimension
#check QuantumGroup.Borel.Canonical.elementary_of_word_dimension
