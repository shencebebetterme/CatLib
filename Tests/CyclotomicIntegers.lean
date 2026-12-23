/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:40:07 +08:00
-/
module

import CatLib.FusionCategory.Dimension.GraphIndex
import CatLib.NumberTheory.SmallHouse.TwoRoots
import CatLib.NumberTheory.CyclotomicOutliers.DegreeBound
import CatLib.FusionCategory.Dimension.EffectiveGraphIndex
import CatLib.FusionCategory.Dimension.SmallIndex
import CatLib.FusionCategory.Dimension.SmallModels
import CatLib.TwoCategory.PrincipalGraph
import CatLib.Models.Haagerup.Category
import CatLib.FusionCategory.TwoSummandAlgebra.Separable
import CatLib.Models.Haagerup.Realization
import CatLib.Models.IzumiXu.Category
import CatLib.FusionCategory.Dimension.SmallRealizations
import CatLib.Models.WZW.ExceptionalThree.Phases
import CatLib.Models.WZW.ExceptionalThree.Spectrum
import CatLib.Models.WZW.ExceptionalThree.Algebra
import CatLib.Models.WZW.ExceptionalThree.Unique
import CatLib.Models.WZW.ExceptionalThree.IzumiXu
import CatLib.Models.WZW.ExceptionalThree.Witness
import CatLib.Models.WZW.ExceptionalThree.Grading
import CatLib.Models.WZW.ExceptionalThree.Extension
import CatLib.Models.WZW.ExceptionalThree.Rules.Table
import CatLib.OperatorAlgebra.Subfactor.Scaling
import CatLib.OperatorAlgebra.Subfactor.Index
import CatLib.OperatorAlgebra.Subfactor.CStar
import CatLib.OperatorAlgebra.Subfactor.Obstructions
import CatLib.OperatorAlgebra.Subfactor.Stabilization
import CatLib.OperatorAlgebra.Subfactor.FullProjection
import CatLib.OperatorAlgebra.Subfactor.FiniteDepth
import CatLib.OperatorAlgebra.Subfactor.Induction
import CatLib.OperatorAlgebra.Subfactor.PrincipalGraph

/-! # Cyclotomic integers, fusion categories, and subfactors

Frank Calegari, Kim Morrison and Noah Snyder, arXiv:1004.0665v2.
The graph cutoff is computable from the adjacency matrix.
The dimension classification covers the closed upper endpoint in every degree.
-/

open CatLib CatLib.CyclotomicMean

-- Theorem 1.0.1, for arbitrary objects.
#print axioms RadicalValue
#print axioms Exceptional
#print axioms FusionCategory.fp_classification
#print axioms FusionCategory.fp_exceptional
#print axioms FusionCategory.finite_dimensions
#print axioms FusionCategory.fp_reduction

-- Theorem 1.0.3, the FP dimension obstruction for index realizations.
#print axioms RootedGraph
#print axioms RootedGraph.tail
#print axioms RootedGraph.index
#print axioms RootedGraph.IsAD
#print axioms FusionCategory.graph_exclusion

-- Theorems 1.0.5 and 1.0.6.
#print axioms classification
#print axioms house_attained
#print axioms real_house
#print axioms two_endpoint
#print axioms house_cos
#print axioms degree_three
#print axioms RootedGraph.abelian_alternative

-- Section 3. Characters, dimensions, spectral bounds.
#print axioms FusionCategory.character_values_cyclotomic
#print axioms FusionCategory.fusionFPDim_cyclotomic
#print axioms FusionCategory.fp_house
#print axioms FusionCategory.fp_cos
#print axioms kronecker_interval
#print axioms kronecker_max_root

-- Lemma 5.1.1. An alternative log certificate with three factors.
#print axioms log_upper
#print axioms trace_upper
#print axioms Sample.small_mass
#print axioms Sample.torsion_of_mass_lt
#print axioms Sample.two_roots

-- Sections 5 and 6. Prime layers and the length estimate.
#print axioms Sample.repeated
#print axioms Sample.fresh
#print axioms Sample.expansion
#print axioms bounded_length

-- Unrestricted finiteness above two.
#print axioms projection_peak
#print axioms pair_rigidity
#print axioms real_coeff
#print axioms three_terms
#print axioms Sample.few
#print axioms Sample.distance_formula
#print axioms Sample.large_support
#print axioms Harmonic.Modes.four_impossible
#print axioms Harmonic.Modes.five_impossible
#print axioms Small.large_prime
#print axioms Small.repeated
#print axioms Small.eight
#print axioms Small.nine
#print axioms Small.minimal_dvd
#print axioms Small.common
#print axioms finite_small
#print axioms small_modulus
#print axioms Small.remove_eight
#print axioms Small.remove_nine
#print axioms Small.reduction
#print axioms reduction
#print axioms Harmonic.phases_match
#print axioms Harmonic.Modes.real_pairs
#print axioms Harmonic.estimate
#print axioms Harmonic.constant_bound
#print axioms Harmonic.periods
#print axioms Sample.cost_real
#print axioms Sample.two_pairs
#print axioms Small.support_gap
#print axioms Small.six_degree
#print axioms Small.thirteen
#print axioms reduce_thirteen
#print axioms FusionCategory.fp_reduce_thirteen
#print axioms pairing_or_defect
#print axioms Sample.defect_difference
#print axioms Small.paired_eleven
#print axioms Sample.three_pairs
#print axioms Small.eleven
#print axioms reduce_420
#print axioms FusionCategory.fp_reduce_420

-- Conductor 420. Coordinates, trace forms and kernel-checked enumeration.
#print axioms Small.pure
#print axioms Lattice.coordinates
#print axioms Lattice.gram_eval
#print axioms Lattice.box
#print axioms Lattice.digit_pack
#print axioms Lattice.scan_sound
#print axioms Lattice.certify
#print axioms Lattice.rows_exact
#print axioms Lattice.approx_bound
#print axioms Lattice.projected
#print axioms Lattice.candidate_eq
#print axioms Lattice.checked
#print axioms Lattice.values
#print axioms Lattice.classify

-- Alternative arithmetic proof in small degree.
#print axioms quadratic_data
#print axioms quadratic
#print axioms Cubic.integers
#print axioms Cubic.coefficients
#print axioms Cubic.unique
#print axioms Cubic.seventh
#print axioms cubic

-- Sections 9 to 11. Finiteness via moments and the spectral outliers.
#print axioms orbit_degree
#print axioms finite_house_degree
#print axioms upper_of_moments
#print axioms moment_le
#print axioms finite_outliers
#print axioms SpectralOutliers.card_le
#print axioms SpectralOutliers.outliers_le
#print axioms SpectralOutliers.finite_squares
#print axioms RootedGraph.strictMono
#print axioms RootedGraph.uniform
#print axioms RootedGraph.finite_large
#print axioms RootedGraph.eventually_noncyclotomic
#print axioms RootedGraph.supercritical
#print axioms RootedGraph.dichotomy
#print axioms RootedGraph.cyclotomic_iff
#print axioms RootedGraph.small

-- Effective degree bound for squares with few exceptional conjugates.
#print axioms Sample.conductor_length
#print axioms Sample.length_bound
#print axioms lengthCap
#print axioms short_of_house
#print axioms Sample.count_fixing
#print axioms Sample.relative_decay
#print axioms Sample.conditional_moment
#print axioms Sample.fiber_bound
#print axioms Sample.reconstruct
#print axioms power_estimate
#print axioms testPower
#print axioms testPower_gap
#print axioms degreeCap
#print axioms degree_bound

-- Theorems 1.0.6 and 1.0.3 with an explicit cutoff in terms of adjacency entries.
#print axioms orbit_sq_le
#print axioms norm_lower
#print axioms RootedGraph.small_tail
#print axioms RootedGraph.characteristic_step
#print axioms RootedGraph.perron_degree
#print axioms RootedGraph.perron_house
#print axioms RootedGraph.tail_gap
#print axioms RootedGraph.few_outliers
#print axioms RootedGraph.reverse_growth
#print axioms RootedGraph.invariant_tail
#print axioms RootedGraph.invariant_end
#print axioms RootedGraph.invariant_lower
#print axioms RootedGraph.length_estimate
#print axioms RootedGraph.radius_degree
#print axioms RootedGraph.tailCutoff
#print axioms RootedGraph.noncyclotomic_from
#print axioms RootedGraph.effective_alternative
#print axioms RootedGraph.adjacencyCutoff
#print axioms RootedGraph.adjacency_alternative
#print axioms FusionCategory.effective_graph_exclusion

-- Theorem 1.0.8 from an FP realization of the graph index, with the upper endpoint.
#print axioms negative_of_quartic
#print axioms negative_small
#print axioms small_index
#print axioms FusionCategory.small_graph_index

-- Remark 1.0.2, three simple-object realizations.
#print axioms FusionCategory.Realizes
#print axioms FusionCategory.root_realized
#print axioms FusionCategory.seven_realized
#print axioms FusionCategory.product_realized
#print axioms FusionCategory.twenty_realized

-- Theorems 1.0.3 and 1.0.8 in the finite-depth bicategory presentation.
#print axioms RootedGraph.Bipartite.index_eq
#print axioms PrincipalGraph.edges
#print axioms PrincipalGraph.canonical
#print axioms PrincipalGraph.odd_sum
#print axioms PrincipalGraph.weighted_sum
#print axioms PrincipalGraph.even_sum
#print axioms PrincipalGraph.index
#print axioms PrincipalGraph.conjugate_nonneg
#print axioms PrincipalGraph.small_canonical
#print axioms TwoCategory.incidence
#print axioms TwoCategory.IsPrincipal
#print axioms TwoCategory.index_of_principal
#print axioms TwoCategory.index_real
#print axioms TwoCategory.canonical_small
#print axioms TwoCategory.principal_tail
#print axioms TwoCategory.principal_small

-- Haagerup recoupling and rigidity on the six simple lines.
#print axioms Haagerup.s_square
#print axioms Haagerup.Coeff.value_times
#print axioms Haagerup.normalized
#print axioms Haagerup.pentagon
#print axioms Haagerup.inverse
#print axioms Haagerup.recoupling
#print axioms Haagerup.vacuum
#print axioms Haagerup.instRigidCategoryCategory
#print axioms Haagerup.labels
#print axioms Haagerup.table

-- Constructing a separable algebra on the unit plus a simple.
#print axioms TwoSummandAlgebra.product_assoc
#print axioms TwoSummandAlgebra.assoc
#print axioms TwoSummandAlgebra.algebra
#print axioms TwoSummandAlgebra.simple_regular
#print axioms TwoSummandAlgebra.separable

-- Remark 1.0.2, the simple of dimension (1+√13)/2 in the dual Haagerup category.
#print axioms FusionCategory.simple_of_gram
#print axioms FusionCategory.simple_of_gram_with_unit
#print axioms DualModuleCategory.simple_of_free_gram
#print axioms DualModuleCategory.simple_bimodule_of_free_gram
#print axioms Haagerup.trivalent
#print axioms Haagerup.cap_ne
#print axioms Haagerup.scalar
#print axioms Haagerup.vector
#print axioms Haagerup.algebra
#print axioms Haagerup.separable
#print axioms Haagerup.regular_simple
#print axioms Haagerup.character
#print axioms Haagerup.fp
#print axioms Haagerup.component
#print axioms Haagerup.algebra_dimension
#print axioms Haagerup.free_pair
#print axioms Haagerup.free_table
#print axioms Haagerup.realized

-- The Izumi–Xu near-group category from the exact recoupling matrices.
#print axioms FusionMultiplicity.VariableSlots.recoupling
#print axioms IzumiXu.t_square
#print axioms IzumiXu.omega_square
#print axioms IzumiXu.Coeff.value_times
#print axioms IzumiXu.left_inverse
#print axioms IzumiXu.right_inverse
#print axioms IzumiXu.pentagon
#print axioms IzumiXu.recoupling
#print axioms IzumiXu.vacuum
#print axioms IzumiXu.fusionStructure
#print axioms IzumiXu.table
#print axioms IzumiXu.fp

-- Theorem 1.0.1 and Remark 1.0.2, all five realizations.
#print axioms DualModuleCategory.fpDim_carrier
#print axioms DualModuleCategory.simple_of_carrier
#print axioms FusionMultiplicity.Rules.prod
#print axioms FusionMultiplicity.Rules.Recoupling.prod
#print axioms FusionMultiplicity.Rules.Supported.assoc
#print axioms FusionMultiplicity.Rules.Supported.SubgroupData.algebra
#print axioms FusionMultiplicity.Rules.Supported.SubgroupData.bimodule
#print axioms FusionMultiplicity.Rules.Supported.SubgroupData.simple_regular
#print axioms FusionMultiplicity.Rules.Supported.SubgroupData.separable
#print axioms IzumiXu.Diagonal.cancel
#print axioms IzumiXu.Diagonal.joint
#print axioms IzumiXu.Diagonal.joint_character
#print axioms IzumiXu.Diagonal.line_dim
#print axioms IzumiXu.Diagonal.groupData
#print axioms IzumiXu.Diagonal.fixed
#print axioms IzumiXu.Diagonal.alg_dim
#print axioms IzumiXu.Diagonal.fixed_dim
#print axioms IzumiXu.Diagonal.realized
#print axioms FusionCategory.small_realizations

-- Appendix A.4, fusion data of G₂ at level three.
#print axioms WZW.ExceptionalThree.laws
#print axioms WZW.ExceptionalThree.unique
#print axioms WZW.ExceptionalThree.weights
#print axioms WZW.ExceptionalThree.labels
#print axioms WZW.ExceptionalThree.label_zero
#print axioms WZW.ExceptionalThree.vector_fusion
#print axioms WZW.ExceptionalThree.fusion
#print axioms WZW.ExceptionalThree.count
#print axioms WZW.ExceptionalThree.square
#print axioms WZW.ExceptionalThree.quadratic
#print axioms WZW.ExceptionalThree.character
#print axioms WZW.ExceptionalThree.fp
#print axioms WZW.ExceptionalThree.positiveRibbon
#print axioms WZW.ExceptionalThree.ribbon_dim
#print axioms WZW.ExceptionalThree.global
#print axioms WZW.ExceptionalThree.q_prim
#print axioms WZW.ExceptionalThree.casimir
#print axioms WZW.ExceptionalThree.twist_pow
#print axioms WZW.ExceptionalThree.primitive_three
#print axioms WZW.ExceptionalThree.primitive_seven
#print axioms WZW.ExceptionalThree.phases
#print axioms WZW.ExceptionalThree.twist

-- Appendix A.4, the sign constraints from the ribbon trace.
#print axioms WZW.ExceptionalThree.third_sum
#print axioms WZW.ExceptionalThree.seven_sum
#print axioms WZW.ExceptionalThree.shift
#print axioms WZW.ExceptionalThree.uniform
#print axioms WZW.ExceptionalThree.uniform_trace
#print axioms WZW.ExceptionalThree.conjugate_sum
#print axioms WZW.ExceptionalThree.trace_signs
#print axioms WZW.ExceptionalThree.spectrum_of_trace
#print axioms WZW.ExceptionalThree.spectrum_det
#print axioms WZW.ExceptionalThree.sixth_phase
#print axioms WZW.ExceptionalThree.single

-- Appendix A.4, construction of A₁ from the three-strand representation.
#print axioms Scott.inequality
#print axioms Scott.periodic_basis
#print axioms Scott.det
#print axioms Scott.mem_fixed
#print axioms Scott.count
#print axioms Scott.involution
#print axioms Scott.third
#print axioms Scott.repeated
#print axioms Scott.common
#print axioms Scott.sixth
#print axioms Scott.coord
#print axioms Scott.entry_zero
#print axioms Scott.simple_line
#print axioms Scott.support_det
#print axioms Scott.kill
#print axioms ThreeStrands.turn_sq
#print axioms ThreeStrands.turn_cube
#print axioms ThreeStrands.half_sq
#print axioms ThreeStrands.full
#print axioms ThreeStrands.involution
#print axioms ThreeStrands.third
#print axioms TwoSummandAlgebra.scalar
#print axioms TwoSummandAlgebra.vector
#print axioms TwoSummandAlgebra.commutative
#print axioms TwoSummandAlgebra.connectedEtale
#print axioms WZW.ExceptionalThree.Braid.large
#print axioms WZW.ExceptionalThree.Braid.reduced
#print axioms WZW.ExceptionalThree.Braid.positive
#print axioms WZW.ExceptionalThree.Braid.no_third
#print axioms WZW.ExceptionalThree.Braid.trivial_image
#print axioms WZW.ExceptionalThree.Braid.fixed
#print axioms WZW.ExceptionalThree.outgoing
#print axioms WZW.ExceptionalThree.channels
#print axioms WZW.ExceptionalThree.Channels.orth
#print axioms WZW.ExceptionalThree.Channels.total
#print axioms WZW.ExceptionalThree.Channels.basis
#print axioms WZW.ExceptionalThree.Channels.coord
#print axioms WZW.ExceptionalThree.twist_scalar
#print axioms WZW.ExceptionalThree.eigen_out
#print axioms WZW.ExceptionalThree.eigen_in
#print axioms WZW.ExceptionalThree.eigen_sq
#print axioms WZW.ExceptionalThree.eigen_trace
#print axioms WZW.ExceptionalThree.Channels.eigenvector
#print axioms WZW.ExceptionalThree.rotate
#print axioms WZW.ExceptionalThree.Channels.pairing
#print axioms WZW.ExceptionalThree.Channels.bend_left
#print axioms WZW.ExceptionalThree.Channels.bend_right
#print axioms WZW.ExceptionalThree.Channels.vacuum
#print axioms WZW.ExceptionalThree.Channels.last
#print axioms WZW.ExceptionalThree.Channels.row
#print axioms WZW.ExceptionalThree.Channels.column
#print axioms WZW.ExceptionalThree.Channels.braid
#print axioms WZW.ExceptionalThree.Channels.symmetric
#print axioms WZW.ExceptionalThree.Channels.invariant
#print axioms WZW.ExceptionalThree.Channels.trivalent
#print axioms WZW.ExceptionalThree.Channels.scalar
#print axioms WZW.ExceptionalThree.Channels.vector
#print axioms WZW.ExceptionalThree.Channels.connected
#print axioms WZW.ExceptionalThree.etale
#print axioms WZW.ExceptionalThree.carrier
#print axioms WZW.ExceptionalThree.algebra_dim

-- Appendix A.4, uniqueness of the exceptional algebra.
#print axioms WZW.ExceptionalThree.unit_mult
#print axioms WZW.ExceptionalThree.other_mult
#print axioms WZW.ExceptionalThree.etale_dim
#print axioms WZW.ExceptionalThree.boson_mult
#print axioms WZW.ExceptionalThree.etale_unique
#print axioms WZW.ExceptionalThree.etale_dichotomy

-- Proposition A.4.1, tensor multiplicities in the category of right modules.
#print axioms ClosedSimpleClasses.complement_singleton
#print axioms FusionImage.image_invertible
#print axioms FusionImage.nearGroup
#print axioms WZW.ExceptionalThree.ix_dim
#print axioms WZW.ExceptionalThree.local_dim
#print axioms WZW.ExceptionalThree.local_pointed
#print axioms WZW.ExceptionalThree.X_dim
#print axioms WZW.ExceptionalThree.X_simple
#print axioms WZW.ExceptionalThree.exceptional_dim
#print axioms WZW.ExceptionalThree.complement
#print axioms WZW.ExceptionalThree.kappa
#print axioms WZW.ExceptionalThree.cyclic
#print axioms WZW.ExceptionalThree.local_val
#print axioms WZW.ExceptionalThree.image_injective
#print axioms WZW.ExceptionalThree.image_mul
#print axioms WZW.ExceptionalThree.image_ne
#print axioms WZW.ExceptionalThree.image_one
#print axioms WZW.ExceptionalThree.cover
#print axioms WZW.ExceptionalThree.ixLabels
#print axioms WZW.ExceptionalThree.ix_last
#print axioms WZW.ExceptionalThree.ix_group
#print axioms WZW.ExceptionalThree.ix_table
#print axioms WZW.ExceptionalThree.comparison

-- Remark A.4.3 and Theorem A.5.1(i).
#print axioms Witt.anisotropic_of_lt_four
#print axioms Witt.class_eq_of_prime_dimension
#print axioms Witt.equivalence_three
#print axioms Witt.Model.reverse_etale
#print axioms Witt.Model.reverseCondensation
#print axioms Witt.Model.negativeProduct
#print axioms WZW.ExceptionalThree.gauss
#print axioms WZW.ExceptionalThree.normalize
#print axioms WZW.ExceptionalThree.third_conj
#print axioms WZW.ExceptionalThree.charge
#print axioms WZW.ExceptionalThree.loc_positive
#print axioms WZW.ExceptionalThree.loc_charge
#print axioms WZW.ExceptionalThree.a_bij
#print axioms WZW.ExceptionalThree.e_bij
#print axioms WZW.ExceptionalThree.a_dim
#print axioms WZW.ExceptionalThree.e_dim
#print axioms WZW.ExceptionalThree.a_twist
#print axioms WZW.ExceptionalThree.e_twist
#print axioms WZW.ExceptionalThree.data
#print axioms WZW.ExceptionalThree.sl3_dim
#print axioms WZW.ExceptionalThree.exceptional_dim_one
#print axioms WZW.ExceptionalThree.sl3_charge
#print axioms WZW.ExceptionalThree.exceptional_charge
#print axioms WZW.ExceptionalThree.local_equiv
#print axioms WZW.ExceptionalThree.opposite_of_charge
#print axioms WZW.ExceptionalThree.opposite_levels
#print axioms WZW.ExceptionalThree.opposite
#print axioms WZW.ExceptionalThree.xuFusion
#print axioms WZW.ExceptionalThree.replaceLocal
#print axioms WZW.ExceptionalThree.centerE
#print axioms WZW.ExceptionalThree.centerA
#print axioms SlTwo.SU2.Four.dim
#print axioms SlTwo.SU2.Four.square
#print axioms SlTwo.SU2.Four.self
#print axioms SlTwo.SU2.Four.regular
#print axioms SlTwo.SU2.Four.etale
#print axioms SlTwo.SU2.Four.total
#print axioms SlTwo.SU2.Four.fundamental
#print axioms SlTwo.SU2.Four.middle
#print axioms SlTwo.SU2.Four.local_dim
#print axioms SlTwo.SU2.Four.gauss
#print axioms SlTwo.SU2.Four.charge
#print axioms SlTwo.SU2.Four.modularization
#print axioms SlTwo.SU2.Four.witt
#print axioms WZW.ExceptionalThree.cancellation
#print axioms WZW.ExceptionalThree.witness

-- Theorem A.5.1(ii).
#print axioms TensorFunctor.central_ext
#print axioms TensorFunctor.UnitCrossing.negative
#print axioms TensorFunctor.UnitCrossing.lift
#print axioms TensorFunctor.UnitCrossing.corestrict
#print axioms TensorFunctor.UnitCrossing.comm
#print axioms TensorFunctor.UnitCrossing.structure_eq
#print axioms TensorFunctor.UnitCrossing.negativeStrong
#print axioms TensorFunctor.UnitCrossing.etale
#print axioms TensorFunctor.UnitCrossing.equivalence
#print axioms TensorFunctor.UnitCrossing.image
#print axioms TensorFunctor.UnitCrossing.embedding
#print axioms ClosedSimpleClasses.index_two_grading
#print axioms FusionImage.index_two_grading
#print axioms WZW.ExceptionalThree.xu_dim
#print axioms WZW.ExceptionalThree.witness_dim
#print axioms WZW.ExceptionalThree.witness_embedding
#print axioms WZW.ExceptionalThree.witness_grading

-- Theorem A.5.1, all clauses for a common witness.
#print axioms realFusionMatrix_bound
#print axioms column_equality
#print axioms column_multiplicity_one
#print axioms FusionGrading.component_sum
#print axioms FusionGrading.small_column
#print axioms WZW.ExceptionalThree.xu_vector
#print axioms WZW.ExceptionalThree.neutral_vector
#print axioms WZW.ExceptionalThree.witness_fundamental
#print axioms WZW.ExceptionalThree.large
#print axioms WZW.ExceptionalThree.mass
#print axioms WZW.ExceptionalThree.odd_of_dimension
#print axioms WZW.ExceptionalThree.ratio
#print axioms WZW.ExceptionalThree.odd_simples
#print axioms WZW.ExceptionalThree.extension

-- Proposition A.6.1. All eight simples and both orders of multiplication.
#print axioms GrothendieckRing.forget_self_dual
#print axioms GrothendieckRing.dual_fixed_of_central
#print axioms Witt.dual_fixed_image
#print axioms Witt.Product.central_self_dual
#print axioms WZW.ExceptionalThree.all_self_dual
#print axioms WZW.ExceptionalThree.four_self_dual
#print axioms WZW.ExceptionalThree.class_inj
#print axioms WZW.ExceptionalThree.central_fixed
#print axioms WZW.ExceptionalThree.even_count
#print axioms WZW.ExceptionalThree.Rules.qu
#print axioms WZW.ExceptionalThree.Rules.rm
#print axioms WZW.ExceptionalThree.Rules.rr
#print axioms WZW.ExceptionalThree.Rules.bounds
#print axioms WZW.ExceptionalThree.Rules.du
#print axioms WZW.ExceptionalThree.Rules.frame
#print axioms WZW.ExceptionalThree.Rules.Frame.rank
#print axioms WZW.ExceptionalThree.Rules.Frame.unit
#print axioms WZW.ExceptionalThree.Rules.Frame.dim
#print axioms WZW.ExceptionalThree.Rules.Frame.strata
#print axioms WZW.ExceptionalThree.Rules.Frame.dimensions
#print axioms WZW.ExceptionalThree.Rules.Frame.self_dual
#print axioms WZW.ExceptionalThree.Rules.left
#print axioms WZW.ExceptionalThree.Rules.right
#print axioms WZW.ExceptionalThree.Rules.inverse
#print axioms WZW.ExceptionalThree.Rules.Frame.cycle
#print axioms WZW.ExceptionalThree.Rules.Cycle.dg
#print axioms WZW.ExceptionalThree.Rules.Cycle.dh
#print axioms WZW.ExceptionalThree.Rules.Cycle.ng
#print axioms WZW.ExceptionalThree.Rules.Cycle.nh
#print axioms WZW.ExceptionalThree.Rules.Cycle.ne
#print axioms WZW.ExceptionalThree.Rules.Cycle.cancel
#print axioms WZW.ExceptionalThree.Rules.Cycle.product
#print axioms WZW.ExceptionalThree.Rules.Cycle.square
#print axioms WZW.ExceptionalThree.Rules.Cycle.not_self
#print axioms WZW.ExceptionalThree.Rules.Cycle.fix
#print axioms WZW.ExceptionalThree.Rules.Cycle.even_product
#print axioms WZW.ExceptionalThree.Rules.Cycle.mm
#print axioms WZW.ExceptionalThree.Rules.Cycle.exceptional
#print axioms WZW.ExceptionalThree.Rules.Cycle.pair
#print axioms WZW.ExceptionalThree.Rules.Cycle.hx
#print axioms WZW.ExceptionalThree.Rules.Cycle.orbit
#print axioms WZW.ExceptionalThree.Rules.Cycle.rotate
#print axioms WZW.ExceptionalThree.Rules.Frame.eight
#print axioms WZW.ExceptionalThree.Rules.fusion_rules

-- The Pimsner–Popa presentation of finite index.
#print axioms CatLib.Subfactor.Inclusion
#print axioms CatLib.Subfactor.Basis
#print axioms CatLib.Subfactor.Basis.expand_star
#print axioms CatLib.Subfactor.Basis.balanced
#print axioms CatLib.Subfactor.Basis.element_index
#print axioms CatLib.Subfactor.Basis.index_eq
#print axioms CatLib.Subfactor.Basis.trace_right
#print axioms CatLib.Subfactor.Frame.cyclic
#print axioms CatLib.Subfactor.Frame.dim_eq
#print axioms CatLib.Subfactor.Frame.Orthogonal.positive
#print axioms CatLib.Subfactor.Frame.sum_dim
#print axioms CatLib.Subfactor.Basis.orthogonal
#print axioms CatLib.Subfactor.Basis.dim
#print axioms CatLib.Subfactor.Basis.positive
#print axioms CatLib.Subfactor.Basis.adjunction
#print axioms CatLib.Subfactor.Basis.coefficientIso
#print axioms CatLib.Subfactor.Basis.selfAdjunction
#print axioms CatLib.Subfactor.Basis.scaling

-- Recover the even part and the index from tensor powers of the basic bimodule.
#print axioms CatLib.FiniteDepth.System
#print axioms CatLib.FiniteDepth.System.schur
#print axioms CatLib.FiniteDepth.System.rigid
#print axioms CatLib.FiniteDepth.System.fusion
#print axioms CatLib.FiniteDepth.System.dimension
#print axioms CatLib.FiniteDepth.canonical_regular
#print axioms CatLib.FiniteDepth.graph
#print axioms CatLib.FiniteDepth.small
#print axioms CatLib.ModuleEilenbergWatts.coefficientPairing
#print axioms CatLib.ModuleEilenbergWatts.separable_monad
#print axioms CatLib.Subfactor.Inclusion.unit_scalar
#print axioms CatLib.Subfactor.Basis.canonical
#print axioms CatLib.Subfactor.Basis.pairing
#print axioms CatLib.Subfactor.Basis.actionIso
#print axioms CatLib.Subfactor.Depth
#print axioms CatLib.Subfactor.Depth.positive
#print axioms CatLib.Subfactor.Depth.scales
#print axioms CatLib.Subfactor.Depth.evenPart
#print axioms CatLib.Subfactor.Depth.index
#print axioms CatLib.Subfactor.Basis.loop
#print axioms CatLib.Subfactor.Basis.separable
#print axioms CatLib.Subfactor.Basis.even_separable
#print axioms CatLib.Subfactor.Depth.IsPrincipal
#print axioms CatLib.Subfactor.Depth.index_of_principal
#print axioms CatLib.Subfactor.Depth.cyclotomic
#print axioms CatLib.Subfactor.Depth.principal_tail
#print axioms CatLib.Subfactor.Depth.small_index

-- Deriving the projective frames over a C⋆-algebra.
#print axioms CatLib.Subfactor.row_projection
#print axioms CatLib.Subfactor.Frame.idempotent
#print axioms CatLib.Subfactor.Frame.orthogonalize
#print axioms CatLib.Subfactor.Basis.powerFrame
#print axioms CatLib.Subfactor.Basis.summand_frame
#print axioms CatLib.Subfactor.depth
#print axioms CatLib.Subfactor.small_index
#print axioms CatLib.Subfactor.principal_tail

-- Theorems 1.0.3 and 1.0.8 from the Hilbert-module Jones index.
#print axioms CatLib.Subfactor.Standard
#print axioms CatLib.Subfactor.Standard.bounded
#print axioms CatLib.Subfactor.Standard.central
#print axioms CatLib.Subfactor.Standard.average
#print axioms CatLib.Subfactor.Standard.vector_closed
#print axioms CatLib.Subfactor.Standard.unique_trace
#print axioms CatLib.Subfactor.Embedding
#print axioms CatLib.Subfactor.FiniteIndex
#print axioms CatLib.Subfactor.FiniteIndex.coefficient
#print axioms CatLib.Subfactor.FiniteIndex.cyclic
#print axioms CatLib.Subfactor.FiniteIndex.trace_eq
#print axioms CatLib.Subfactor.FiniteIndex.norm_sum
#print axioms CatLib.Subfactor.FiniteIndex.bounded
#print axioms CatLib.Subfactor.Embedding.expectation
#print axioms CatLib.Subfactor.Embedding.preserve
#print axioms CatLib.Subfactor.Embedding.tracial
#print axioms CatLib.Subfactor.FiniteIndex.analysis
#print axioms CatLib.Subfactor.FiniteIndex.basis
#print axioms CatLib.Subfactor.FiniteIndex.basis_index
#print axioms CatLib.Subfactor.FiniteIndex.index_eq
#print axioms CatLib.Subfactor.Embedding.bimodule
#print axioms CatLib.Subfactor.FiniteIndex.bimoduleIso
#print axioms CatLib.Subfactor.FiniteIndex.system
#print axioms CatLib.Subfactor.FiniteIndex.decomposition
#print axioms CatLib.Subfactor.FiniteIndex.index_dimension
#print axioms CatLib.Subfactor.FiniteIndex.cyclotomic
#print axioms CatLib.Subfactor.FiniteIndex.index_of_principal
#print axioms CatLib.Subfactor.FiniteIndex.principal_tail
#print axioms CatLib.Subfactor.FiniteIndex.small_index
#print axioms CatLib.Subfactor.Embedding.Amplification
#print axioms CatLib.Subfactor.Embedding.Amplification.resolve
#print axioms CatLib.Subfactor.Embedding.Amplification.jonesIndex
#print axioms CatLib.Subfactor.Embedding.Amplification.index_eq
#print axioms CatLib.Subfactor.Embedding.Amplification.independent
#print axioms CatLib.Subfactor.Embedding.Amplification.cyclotomic
#print axioms CatLib.Subfactor.Embedding.Amplification.principal_index
#print axioms CatLib.Subfactor.Embedding.Amplification.principal_tail
#print axioms CatLib.Subfactor.Embedding.Amplification.small_index

-- Detect finite depth by a full projection above one finite semisimple level.
#print axioms CatLib.SchurIdempotents.exists_of_semisimple
#print axioms CatLib.FiniteDepth.full_iff
#print axioms CatLib.FiniteDepth.covers_all
#print axioms CatLib.FiniteDepth.System.eventually_full
#print axioms CatLib.FiniteDepth.Level.exists_of_semisimple
#print axioms CatLib.FiniteDepth.Level.system
#print axioms CatLib.FiniteDepth.System.end_power
#print axioms CatLib.FiniteDepth.system_iff
#print axioms CatLib.Subfactor.Embedding.unitRetract
#print axioms CatLib.Subfactor.Embedding.unitRetract_projection
#print axioms CatLib.Subfactor.Embedding.Stabilizes
#print axioms CatLib.Subfactor.Embedding.stabilizes_iff
#print axioms CatLib.Subfactor.Embedding.Amplification.cyclotomic_of_stabilizes

-- Consequences of finite index before imposing finite depth.
#print axioms CatLib.Subfactor.Frame.Orthogonal.adjoint
#print axioms CatLib.Subfactor.Frame.Adj.positive
#print axioms CatLib.Subfactor.Compatible.adjoint
#print axioms CatLib.Subfactor.Basis.power_compatible
#print axioms CatLib.Subfactor.Frame.trace_nonneg
#print axioms CatLib.Subfactor.Compatible.split
#print axioms CatLib.Subfactor.Compatible.finite
#print axioms CatLib.Subfactor.Compatible.bound
#print axioms CatLib.Subfactor.Compatible.semisimple
#print axioms CatLib.Subfactor.Basis.hom_finite
#print axioms CatLib.Subfactor.Basis.power_dim
#print axioms CatLib.Subfactor.Basis.hom_bound
#print axioms CatLib.Subfactor.Basis.end_power
#print axioms CatLib.Subfactor.Embedding.Amplification.level
#print axioms CatLib.Subfactor.Embedding.Amplification.level_bound
#print axioms CatLib.Subfactor.Embedding.Amplification.finite_depth_iff
#print axioms CatLib.Subfactor.Embedding.Amplification.cyclotomic_of_full

-- Section 3. Finite depth as finiteness of simple isomorphism classes.
#print axioms CatLib.FiniteDepth.Vertices
#print axioms CatLib.FiniteDepth.System.vertexEquiv
#print axioms CatLib.FiniteDepth.common_level
#print axioms CatLib.FiniteDepth.vertices_iff
#print axioms CatLib.Subfactor.Embedding.HasFiniteDepth
#print axioms CatLib.Subfactor.Embedding.Amplification.depth_iff_full
#print axioms CatLib.Subfactor.Embedding.Amplification.depth_iff_system
#print axioms CatLib.Subfactor.Embedding.Amplification.summands
#print axioms CatLib.Subfactor.Embedding.Amplification.vertices
#print axioms CatLib.Subfactor.Embedding.Amplification.even
#print axioms CatLib.Subfactor.Embedding.Amplification.index_dimension
#print axioms CatLib.Subfactor.Embedding.Amplification.cyclotomic_of_finite_depth
#print axioms CatLib.Subfactor.Embedding.Amplification.graph_index

-- Comparing free right modules with induced N–M bimodules.
#print axioms CatLib.ModuleEilenbergWatts.Mixed
#print axioms CatLib.ModuleEilenbergWatts.Mixed.evaluationFullyFaithful
#print axioms CatLib.ModuleEilenbergWatts.FreeComparison.homEquiv
#print axioms CatLib.ModuleEilenbergWatts.FreeComparison.fullyFaithful
#print axioms CatLib.ModuleEilenbergWatts.FreeComparison.coefficientFullyFaithful
#print axioms CatLib.RightModules.mapFreeIso
#print axioms CatLib.LinearFamilyEquiv.split
#print axioms CatLib.LinearFamilyEquiv.corners
#print axioms CatLib.LinearFamilyEquiv.scalar_iff
#print axioms CatLib.Subfactor.Inclusion.induce
#print axioms CatLib.Subfactor.Basis.envelopeComparison

-- Section 3. Both vertex sets and the edges from mixed bimodules.
#print axioms CatLib.LinearFamilyEquiv.classEquiv
#print axioms CatLib.LinearFamilyEquiv.multiplicity
#print axioms CatLib.FiniteDepth.freeClasses
#print axioms CatLib.Subfactor.Inclusion.Odd
#print axioms CatLib.Subfactor.Inclusion.odd_classes
#print axioms CatLib.Subfactor.Inclusion.edges
#print axioms CatLib.Subfactor.Inclusion.edges_eq
#print axioms CatLib.Subfactor.Depth.oddEquiv
#print axioms CatLib.Subfactor.Depth.evenEquiv
#print axioms CatLib.Subfactor.Depth.edge_eq
#print axioms CatLib.Subfactor.Depth.principal_iff
#print axioms CatLib.Subfactor.Embedding.Principal
#print axioms CatLib.Subfactor.Embedding.Amplification.principal_iff
#print axioms CatLib.Subfactor.Embedding.Amplification.index_of_graph
