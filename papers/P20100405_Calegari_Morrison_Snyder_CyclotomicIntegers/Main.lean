/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:40:06 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.GraphIndex
public import CatLib.NumberTheory.SmallHouse.TwoRoots
public import CatLib.NumberTheory.CyclotomicOutliers.DegreeBound
public import CatLib.FusionCategory.Dimension.EffectiveGraphIndex
public import CatLib.FusionCategory.Dimension.SmallIndex
public import CatLib.FusionCategory.Dimension.SmallModels
public import CatLib.TwoCategory.PrincipalGraph
public import CatLib.Models.Haagerup.Category
public import CatLib.FusionCategory.TwoSummandAlgebra.Separable
public import CatLib.Models.Haagerup.Realization
public import CatLib.Models.IzumiXu.Category
public import CatLib.FusionCategory.Dimension.SmallRealizations
public import CatLib.Models.WZW.ExceptionalThree.Phases
public import CatLib.Models.WZW.ExceptionalThree.Spectrum
public import CatLib.Models.WZW.ExceptionalThree.Algebra
public import CatLib.Models.WZW.ExceptionalThree.Unique
public import CatLib.Models.WZW.ExceptionalThree.IzumiXu
public import CatLib.Models.WZW.ExceptionalThree.Witness
public import CatLib.Models.WZW.ExceptionalThree.Grading
public import CatLib.Models.WZW.ExceptionalThree.Extension
public import CatLib.Models.WZW.ExceptionalThree.Rules.Table
public import CatLib.OperatorAlgebra.Subfactor.Scaling
public import CatLib.OperatorAlgebra.Subfactor.Index
public import CatLib.OperatorAlgebra.Subfactor.CStar
public import CatLib.OperatorAlgebra.Subfactor.Obstructions
public import CatLib.OperatorAlgebra.Subfactor.Stabilization
public import CatLib.OperatorAlgebra.Subfactor.FullProjection
public import CatLib.OperatorAlgebra.Subfactor.FiniteDepth
public import CatLib.OperatorAlgebra.Subfactor.Induction
public import CatLib.OperatorAlgebra.Subfactor.PrincipalGraph

/-! # Cyclotomic integers, fusion categories, and subfactors

Frank Calegari, Kim Morrison and Noah Snyder, arXiv:1004.0665v2.
The graph cutoff is computable from the adjacency matrix.
The dimension classification covers the closed upper endpoint in every degree.
-/

open CatLib CatLib.CyclotomicMean

-- Theorem 1.0.1, for arbitrary objects.
#check RadicalValue
#check Exceptional
#check FusionCategory.fp_classification
#check FusionCategory.fp_exceptional
#check FusionCategory.finite_dimensions
#check FusionCategory.fp_reduction

-- Theorem 1.0.3, the FP dimension obstruction for index realizations.
#check RootedGraph
#check RootedGraph.tail
#check RootedGraph.index
#check RootedGraph.IsAD
#check FusionCategory.graph_exclusion

-- Theorems 1.0.5 and 1.0.6.
#check classification
#check house_attained
#check real_house
#check two_endpoint
#check house_cos
#check degree_three
#check RootedGraph.abelian_alternative

-- Section 3. Characters, dimensions, spectral bounds.
#check FusionCategory.character_values_cyclotomic
#check FusionCategory.fusionFPDim_cyclotomic
#check FusionCategory.fp_house
#check FusionCategory.fp_cos
#check kronecker_interval
#check kronecker_max_root

-- Lemma 5.1.1. An alternative log certificate with three factors.
#check log_upper
#check trace_upper
#check Sample.small_mass
#check Sample.torsion_of_mass_lt
#check Sample.two_roots

-- Sections 5 and 6. Prime layers and the length estimate.
#check Sample.repeated
#check Sample.fresh
#check Sample.expansion
#check bounded_length

-- Unrestricted finiteness above two.
#check projection_peak
#check pair_rigidity
#check real_coeff
#check three_terms
#check Sample.few
#check Sample.distance_formula
#check Sample.large_support
#check Harmonic.Modes.four_impossible
#check Harmonic.Modes.five_impossible
#check Small.large_prime
#check Small.repeated
#check Small.eight
#check Small.nine
#check Small.minimal_dvd
#check Small.common
#check finite_small
#check small_modulus
#check Small.remove_eight
#check Small.remove_nine
#check Small.reduction
#check reduction
#check Harmonic.phases_match
#check Harmonic.Modes.real_pairs
#check Harmonic.estimate
#check Harmonic.constant_bound
#check Harmonic.periods
#check Sample.cost_real
#check Sample.two_pairs
#check Small.support_gap
#check Small.six_degree
#check Small.thirteen
#check reduce_thirteen
#check FusionCategory.fp_reduce_thirteen
#check pairing_or_defect
#check Sample.defect_difference
#check Small.paired_eleven
#check Sample.three_pairs
#check Small.eleven
#check reduce_420
#check FusionCategory.fp_reduce_420

-- Conductor 420. Coordinates, trace forms and kernel-checked enumeration.
#check Small.pure
#check Lattice.coordinates
#check Lattice.gram_eval
#check Lattice.box
#check Lattice.digit_pack
#check Lattice.scan_sound
#check Lattice.certify
#check Lattice.rows_exact
#check Lattice.approx_bound
#check Lattice.projected
#check Lattice.candidate_eq
#check Lattice.checked
#check Lattice.values
#check Lattice.classify

-- Alternative arithmetic proof in small degree.
#check quadratic_data
#check quadratic
#check Cubic.integers
#check Cubic.coefficients
#check Cubic.unique
#check Cubic.seventh
#check cubic

-- Sections 9 to 11. Finiteness via moments and the spectral outliers.
#check orbit_degree
#check finite_house_degree
#check upper_of_moments
#check moment_le
#check finite_outliers
#check SpectralOutliers.card_le
#check SpectralOutliers.outliers_le
#check SpectralOutliers.finite_squares
#check RootedGraph.strictMono
#check RootedGraph.uniform
#check RootedGraph.finite_large
#check RootedGraph.eventually_noncyclotomic
#check RootedGraph.supercritical
#check RootedGraph.dichotomy
#check RootedGraph.cyclotomic_iff
#check RootedGraph.small

-- Effective degree bound for squares with few exceptional conjugates.
#check Sample.conductor_length
#check Sample.length_bound
#check lengthCap
#check short_of_house
#check Sample.count_fixing
#check Sample.relative_decay
#check Sample.conditional_moment
#check Sample.fiber_bound
#check Sample.reconstruct
#check power_estimate
#check testPower
#check testPower_gap
#check degreeCap
#check degree_bound

-- Theorems 1.0.6 and 1.0.3 with an explicit cutoff in terms of adjacency entries.
#check orbit_sq_le
#check norm_lower
#check RootedGraph.small_tail
#check RootedGraph.characteristic_step
#check RootedGraph.perron_degree
#check RootedGraph.perron_house
#check RootedGraph.tail_gap
#check RootedGraph.few_outliers
#check RootedGraph.reverse_growth
#check RootedGraph.invariant_tail
#check RootedGraph.invariant_end
#check RootedGraph.invariant_lower
#check RootedGraph.length_estimate
#check RootedGraph.radius_degree
#check RootedGraph.tailCutoff
#check RootedGraph.noncyclotomic_from
#check RootedGraph.effective_alternative
#check RootedGraph.adjacencyCutoff
#check RootedGraph.adjacency_alternative
#check FusionCategory.effective_graph_exclusion

-- Theorem 1.0.8 from an FP realization of the graph index, with the upper endpoint.
#check negative_of_quartic
#check negative_small
#check small_index
#check FusionCategory.small_graph_index

-- Remark 1.0.2, three simple-object realizations.
#check FusionCategory.Realizes
#check FusionCategory.root_realized
#check FusionCategory.seven_realized
#check FusionCategory.product_realized
#check FusionCategory.twenty_realized

-- Theorems 1.0.3 and 1.0.8 in the finite-depth bicategory presentation.
#check RootedGraph.Bipartite.index_eq
#check PrincipalGraph.edges
#check PrincipalGraph.canonical
#check PrincipalGraph.odd_sum
#check PrincipalGraph.weighted_sum
#check PrincipalGraph.even_sum
#check PrincipalGraph.index
#check PrincipalGraph.conjugate_nonneg
#check PrincipalGraph.small_canonical
#check TwoCategory.incidence
#check TwoCategory.IsPrincipal
#check TwoCategory.index_of_principal
#check TwoCategory.index_real
#check TwoCategory.canonical_small
#check TwoCategory.principal_tail
#check TwoCategory.principal_small

-- Haagerup recoupling and rigidity on the six simple lines.
#check Haagerup.s_square
#check Haagerup.Coeff.value_times
#check Haagerup.normalized
#check Haagerup.pentagon
#check Haagerup.inverse
#check Haagerup.recoupling
#check Haagerup.vacuum
#check Haagerup.instRigidCategoryCategory
#check Haagerup.labels
#check Haagerup.table

-- Constructing a separable algebra on the unit plus a simple.
#check TwoSummandAlgebra.product_assoc
#check TwoSummandAlgebra.assoc
#check TwoSummandAlgebra.algebra
#check TwoSummandAlgebra.simple_regular
#check TwoSummandAlgebra.separable

-- Remark 1.0.2, the simple of dimension (1+√13)/2 in the dual Haagerup category.
#check FusionCategory.simple_of_gram
#check FusionCategory.simple_of_gram_with_unit
#check DualModuleCategory.simple_of_free_gram
#check DualModuleCategory.simple_bimodule_of_free_gram
#check Haagerup.trivalent
#check Haagerup.cap_ne
#check Haagerup.scalar
#check Haagerup.vector
#check Haagerup.algebra
#check Haagerup.separable
#check Haagerup.regular_simple
#check Haagerup.character
#check Haagerup.fp
#check Haagerup.component
#check Haagerup.algebra_dimension
#check Haagerup.free_pair
#check Haagerup.free_table
#check Haagerup.realized

-- The Izumi–Xu near-group category from the exact recoupling matrices.
#check FusionMultiplicity.VariableSlots.recoupling
#check IzumiXu.t_square
#check IzumiXu.omega_square
#check IzumiXu.Coeff.value_times
#check IzumiXu.left_inverse
#check IzumiXu.right_inverse
#check IzumiXu.pentagon
#check IzumiXu.recoupling
#check IzumiXu.vacuum
#check IzumiXu.fusionStructure
#check IzumiXu.table
#check IzumiXu.fp

-- Theorem 1.0.1 and Remark 1.0.2, all five realizations.
#check DualModuleCategory.fpDim_carrier
#check DualModuleCategory.simple_of_carrier
#check FusionMultiplicity.Rules.prod
#check FusionMultiplicity.Rules.Recoupling.prod
#check FusionMultiplicity.Rules.Supported.assoc
#check FusionMultiplicity.Rules.Supported.SubgroupData.algebra
#check FusionMultiplicity.Rules.Supported.SubgroupData.bimodule
#check FusionMultiplicity.Rules.Supported.SubgroupData.simple_regular
#check FusionMultiplicity.Rules.Supported.SubgroupData.separable
#check IzumiXu.Diagonal.cancel
#check IzumiXu.Diagonal.joint
#check IzumiXu.Diagonal.joint_character
#check IzumiXu.Diagonal.line_dim
#check IzumiXu.Diagonal.groupData
#check IzumiXu.Diagonal.fixed
#check IzumiXu.Diagonal.alg_dim
#check IzumiXu.Diagonal.fixed_dim
#check IzumiXu.Diagonal.realized
#check FusionCategory.small_realizations

-- Appendix A.4, fusion data of G₂ at level three.
#check WZW.ExceptionalThree.laws
#check WZW.ExceptionalThree.unique
#check WZW.ExceptionalThree.weights
#check WZW.ExceptionalThree.labels
#check WZW.ExceptionalThree.label_zero
#check WZW.ExceptionalThree.vector_fusion
#check WZW.ExceptionalThree.fusion
#check WZW.ExceptionalThree.count
#check WZW.ExceptionalThree.square
#check WZW.ExceptionalThree.quadratic
#check WZW.ExceptionalThree.character
#check WZW.ExceptionalThree.fp
#check WZW.ExceptionalThree.positiveRibbon
#check WZW.ExceptionalThree.ribbon_dim
#check WZW.ExceptionalThree.global
#check WZW.ExceptionalThree.q_prim
#check WZW.ExceptionalThree.casimir
#check WZW.ExceptionalThree.twist_pow
#check WZW.ExceptionalThree.primitive_three
#check WZW.ExceptionalThree.primitive_seven
#check WZW.ExceptionalThree.phases
#check WZW.ExceptionalThree.twist

-- Appendix A.4, the sign constraints from the ribbon trace.
#check WZW.ExceptionalThree.third_sum
#check WZW.ExceptionalThree.seven_sum
#check WZW.ExceptionalThree.shift
#check WZW.ExceptionalThree.uniform
#check WZW.ExceptionalThree.uniform_trace
#check WZW.ExceptionalThree.conjugate_sum
#check WZW.ExceptionalThree.trace_signs
#check WZW.ExceptionalThree.spectrum_of_trace
#check WZW.ExceptionalThree.spectrum_det
#check WZW.ExceptionalThree.sixth_phase
#check WZW.ExceptionalThree.single

-- Appendix A.4, construction of A₁ from the three-strand representation.
#check Scott.inequality
#check Scott.periodic_basis
#check Scott.det
#check Scott.mem_fixed
#check Scott.count
#check Scott.involution
#check Scott.third
#check Scott.repeated
#check Scott.common
#check Scott.sixth
#check Scott.coord
#check Scott.entry_zero
#check Scott.simple_line
#check Scott.support_det
#check Scott.kill
#check ThreeStrands.turn_sq
#check ThreeStrands.turn_cube
#check ThreeStrands.half_sq
#check ThreeStrands.full
#check ThreeStrands.involution
#check ThreeStrands.third
#check TwoSummandAlgebra.scalar
#check TwoSummandAlgebra.vector
#check TwoSummandAlgebra.commutative
#check TwoSummandAlgebra.connectedEtale
#check WZW.ExceptionalThree.Braid.large
#check WZW.ExceptionalThree.Braid.reduced
#check WZW.ExceptionalThree.Braid.positive
#check WZW.ExceptionalThree.Braid.no_third
#check WZW.ExceptionalThree.Braid.trivial_image
#check WZW.ExceptionalThree.Braid.fixed
#check WZW.ExceptionalThree.outgoing
#check WZW.ExceptionalThree.channels
#check WZW.ExceptionalThree.Channels.orth
#check WZW.ExceptionalThree.Channels.total
#check WZW.ExceptionalThree.Channels.basis
#check WZW.ExceptionalThree.Channels.coord
#check WZW.ExceptionalThree.twist_scalar
#check WZW.ExceptionalThree.eigen_out
#check WZW.ExceptionalThree.eigen_in
#check WZW.ExceptionalThree.eigen_sq
#check WZW.ExceptionalThree.eigen_trace
#check WZW.ExceptionalThree.Channels.eigenvector
#check WZW.ExceptionalThree.rotate
#check WZW.ExceptionalThree.Channels.pairing
#check WZW.ExceptionalThree.Channels.bend_left
#check WZW.ExceptionalThree.Channels.bend_right
#check WZW.ExceptionalThree.Channels.vacuum
#check WZW.ExceptionalThree.Channels.last
#check WZW.ExceptionalThree.Channels.row
#check WZW.ExceptionalThree.Channels.column
#check WZW.ExceptionalThree.Channels.braid
#check WZW.ExceptionalThree.Channels.symmetric
#check WZW.ExceptionalThree.Channels.invariant
#check WZW.ExceptionalThree.Channels.trivalent
#check WZW.ExceptionalThree.Channels.scalar
#check WZW.ExceptionalThree.Channels.vector
#check WZW.ExceptionalThree.Channels.connected
#check WZW.ExceptionalThree.etale
#check WZW.ExceptionalThree.carrier
#check WZW.ExceptionalThree.algebra_dim

-- Appendix A.4, uniqueness of the exceptional algebra.
#check WZW.ExceptionalThree.unit_mult
#check WZW.ExceptionalThree.other_mult
#check WZW.ExceptionalThree.etale_dim
#check WZW.ExceptionalThree.boson_mult
#check WZW.ExceptionalThree.etale_unique
#check WZW.ExceptionalThree.etale_dichotomy

-- Proposition A.4.1, tensor multiplicities in the category of right modules.
#check ClosedSimpleClasses.complement_singleton
#check FusionImage.image_invertible
#check FusionImage.nearGroup
#check WZW.ExceptionalThree.ix_dim
#check WZW.ExceptionalThree.local_dim
#check WZW.ExceptionalThree.local_pointed
#check WZW.ExceptionalThree.X_dim
#check WZW.ExceptionalThree.X_simple
#check WZW.ExceptionalThree.exceptional_dim
#check WZW.ExceptionalThree.complement
#check WZW.ExceptionalThree.kappa
#check WZW.ExceptionalThree.cyclic
#check WZW.ExceptionalThree.local_val
#check WZW.ExceptionalThree.image_injective
#check WZW.ExceptionalThree.image_mul
#check WZW.ExceptionalThree.image_ne
#check WZW.ExceptionalThree.image_one
#check WZW.ExceptionalThree.cover
#check WZW.ExceptionalThree.ixLabels
#check WZW.ExceptionalThree.ix_last
#check WZW.ExceptionalThree.ix_group
#check WZW.ExceptionalThree.ix_table
#check WZW.ExceptionalThree.comparison

-- Remark A.4.3 and Theorem A.5.1(i).
#check Witt.anisotropic_of_lt_four
#check Witt.class_eq_of_prime_dimension
#check Witt.equivalence_three
#check Witt.Model.reverse_etale
#check Witt.Model.reverseCondensation
#check Witt.Model.negativeProduct
#check WZW.ExceptionalThree.gauss
#check WZW.ExceptionalThree.normalize
#check WZW.ExceptionalThree.third_conj
#check WZW.ExceptionalThree.charge
#check WZW.ExceptionalThree.loc_positive
#check WZW.ExceptionalThree.loc_charge
#check WZW.ExceptionalThree.a_bij
#check WZW.ExceptionalThree.e_bij
#check WZW.ExceptionalThree.a_dim
#check WZW.ExceptionalThree.e_dim
#check WZW.ExceptionalThree.a_twist
#check WZW.ExceptionalThree.e_twist
#check WZW.ExceptionalThree.data
#check WZW.ExceptionalThree.sl3_dim
#check WZW.ExceptionalThree.exceptional_dim_one
#check WZW.ExceptionalThree.sl3_charge
#check WZW.ExceptionalThree.exceptional_charge
#check WZW.ExceptionalThree.local_equiv
#check WZW.ExceptionalThree.opposite_of_charge
#check WZW.ExceptionalThree.opposite_levels
#check WZW.ExceptionalThree.opposite
#check WZW.ExceptionalThree.xuFusion
#check WZW.ExceptionalThree.replaceLocal
#check WZW.ExceptionalThree.centerE
#check WZW.ExceptionalThree.centerA
#check SlTwo.SU2.Four.dim
#check SlTwo.SU2.Four.square
#check SlTwo.SU2.Four.self
#check SlTwo.SU2.Four.regular
#check SlTwo.SU2.Four.etale
#check SlTwo.SU2.Four.total
#check SlTwo.SU2.Four.fundamental
#check SlTwo.SU2.Four.middle
#check SlTwo.SU2.Four.local_dim
#check SlTwo.SU2.Four.gauss
#check SlTwo.SU2.Four.charge
#check SlTwo.SU2.Four.modularization
#check SlTwo.SU2.Four.witt
#check WZW.ExceptionalThree.cancellation
#check WZW.ExceptionalThree.witness

-- Theorem A.5.1(ii).
#check TensorFunctor.central_ext
#check TensorFunctor.UnitCrossing.negative
#check TensorFunctor.UnitCrossing.lift
#check TensorFunctor.UnitCrossing.corestrict
#check TensorFunctor.UnitCrossing.comm
#check TensorFunctor.UnitCrossing.structure_eq
#check TensorFunctor.UnitCrossing.negativeStrong
#check TensorFunctor.UnitCrossing.etale
#check TensorFunctor.UnitCrossing.equivalence
#check TensorFunctor.UnitCrossing.image
#check TensorFunctor.UnitCrossing.embedding
#check ClosedSimpleClasses.index_two_grading
#check FusionImage.index_two_grading
#check WZW.ExceptionalThree.xu_dim
#check WZW.ExceptionalThree.witness_dim
#check WZW.ExceptionalThree.witness_embedding
#check WZW.ExceptionalThree.witness_grading

-- Theorem A.5.1, all clauses for a common witness.
#check realFusionMatrix_bound
#check column_equality
#check column_multiplicity_one
#check FusionGrading.component_sum
#check FusionGrading.small_column
#check WZW.ExceptionalThree.xu_vector
#check WZW.ExceptionalThree.neutral_vector
#check WZW.ExceptionalThree.witness_fundamental
#check WZW.ExceptionalThree.large
#check WZW.ExceptionalThree.mass
#check WZW.ExceptionalThree.odd_of_dimension
#check WZW.ExceptionalThree.ratio
#check WZW.ExceptionalThree.odd_simples
#check WZW.ExceptionalThree.extension

-- Proposition A.6.1. All eight simples and both orders of multiplication.
#check GrothendieckRing.forget_self_dual
#check GrothendieckRing.dual_fixed_of_central
#check Witt.dual_fixed_image
#check Witt.Product.central_self_dual
#check WZW.ExceptionalThree.all_self_dual
#check WZW.ExceptionalThree.four_self_dual
#check WZW.ExceptionalThree.class_inj
#check WZW.ExceptionalThree.central_fixed
#check WZW.ExceptionalThree.even_count
#check WZW.ExceptionalThree.Rules.qu
#check WZW.ExceptionalThree.Rules.rm
#check WZW.ExceptionalThree.Rules.rr
#check WZW.ExceptionalThree.Rules.bounds
#check WZW.ExceptionalThree.Rules.du
#check WZW.ExceptionalThree.Rules.frame
#check WZW.ExceptionalThree.Rules.Frame.rank
#check WZW.ExceptionalThree.Rules.Frame.unit
#check WZW.ExceptionalThree.Rules.Frame.dim
#check WZW.ExceptionalThree.Rules.Frame.strata
#check WZW.ExceptionalThree.Rules.Frame.dimensions
#check WZW.ExceptionalThree.Rules.Frame.self_dual
#check WZW.ExceptionalThree.Rules.left
#check WZW.ExceptionalThree.Rules.right
#check WZW.ExceptionalThree.Rules.inverse
#check WZW.ExceptionalThree.Rules.Frame.cycle
#check WZW.ExceptionalThree.Rules.Cycle.dg
#check WZW.ExceptionalThree.Rules.Cycle.dh
#check WZW.ExceptionalThree.Rules.Cycle.ng
#check WZW.ExceptionalThree.Rules.Cycle.nh
#check WZW.ExceptionalThree.Rules.Cycle.ne
#check WZW.ExceptionalThree.Rules.Cycle.cancel
#check WZW.ExceptionalThree.Rules.Cycle.product
#check WZW.ExceptionalThree.Rules.Cycle.square
#check WZW.ExceptionalThree.Rules.Cycle.not_self
#check WZW.ExceptionalThree.Rules.Cycle.fix
#check WZW.ExceptionalThree.Rules.Cycle.even_product
#check WZW.ExceptionalThree.Rules.Cycle.mm
#check WZW.ExceptionalThree.Rules.Cycle.exceptional
#check WZW.ExceptionalThree.Rules.Cycle.pair
#check WZW.ExceptionalThree.Rules.Cycle.hx
#check WZW.ExceptionalThree.Rules.Cycle.orbit
#check WZW.ExceptionalThree.Rules.Cycle.rotate
#check WZW.ExceptionalThree.Rules.Frame.eight
#check WZW.ExceptionalThree.Rules.fusion_rules

-- The Pimsner–Popa presentation of finite index.
#check CatLib.Subfactor.Inclusion
#check CatLib.Subfactor.Basis
#check CatLib.Subfactor.Basis.expand_star
#check CatLib.Subfactor.Basis.balanced
#check CatLib.Subfactor.Basis.element_index
#check CatLib.Subfactor.Basis.index_eq
#check CatLib.Subfactor.Basis.trace_right
#check CatLib.Subfactor.Frame.cyclic
#check CatLib.Subfactor.Frame.dim_eq
#check CatLib.Subfactor.Frame.Orthogonal.positive
#check CatLib.Subfactor.Frame.sum_dim
#check CatLib.Subfactor.Basis.orthogonal
#check CatLib.Subfactor.Basis.dim
#check CatLib.Subfactor.Basis.positive
#check CatLib.Subfactor.Basis.adjunction
#check CatLib.Subfactor.Basis.coefficientIso
#check CatLib.Subfactor.Basis.selfAdjunction
#check CatLib.Subfactor.Basis.scaling

-- Recover the even part and the index from tensor powers of the basic bimodule.
#check CatLib.FiniteDepth.System
#check CatLib.FiniteDepth.System.schur
#check CatLib.FiniteDepth.System.rigid
#check CatLib.FiniteDepth.System.fusion
#check CatLib.FiniteDepth.System.dimension
#check CatLib.FiniteDepth.canonical_regular
#check CatLib.FiniteDepth.graph
#check CatLib.FiniteDepth.small
#check CatLib.ModuleEilenbergWatts.coefficientPairing
#check CatLib.ModuleEilenbergWatts.separable_monad
#check CatLib.Subfactor.Inclusion.unit_scalar
#check CatLib.Subfactor.Basis.canonical
#check CatLib.Subfactor.Basis.pairing
#check CatLib.Subfactor.Basis.actionIso
#check CatLib.Subfactor.Depth
#check CatLib.Subfactor.Depth.positive
#check CatLib.Subfactor.Depth.scales
#check CatLib.Subfactor.Depth.evenPart
#check CatLib.Subfactor.Depth.index
#check CatLib.Subfactor.Basis.loop
#check CatLib.Subfactor.Basis.separable
#check CatLib.Subfactor.Basis.even_separable
#check CatLib.Subfactor.Depth.IsPrincipal
#check CatLib.Subfactor.Depth.index_of_principal
#check CatLib.Subfactor.Depth.cyclotomic
#check CatLib.Subfactor.Depth.principal_tail
#check CatLib.Subfactor.Depth.small_index

-- Deriving the projective frames over a C⋆-algebra.
#check CatLib.Subfactor.row_projection
#check CatLib.Subfactor.Frame.idempotent
#check CatLib.Subfactor.Frame.orthogonalize
#check CatLib.Subfactor.Basis.powerFrame
#check CatLib.Subfactor.Basis.summand_frame
#check CatLib.Subfactor.depth
#check CatLib.Subfactor.small_index
#check CatLib.Subfactor.principal_tail

-- Theorems 1.0.3 and 1.0.8 from the Hilbert-module Jones index.
#check CatLib.Subfactor.Standard
#check CatLib.Subfactor.Standard.bounded
#check CatLib.Subfactor.Standard.central
#check CatLib.Subfactor.Standard.average
#check CatLib.Subfactor.Standard.vector_closed
#check CatLib.Subfactor.Standard.unique_trace
#check CatLib.Subfactor.Embedding
#check CatLib.Subfactor.FiniteIndex
#check CatLib.Subfactor.FiniteIndex.coefficient
#check CatLib.Subfactor.FiniteIndex.cyclic
#check CatLib.Subfactor.FiniteIndex.trace_eq
#check CatLib.Subfactor.FiniteIndex.norm_sum
#check CatLib.Subfactor.FiniteIndex.bounded
#check CatLib.Subfactor.Embedding.expectation
#check CatLib.Subfactor.Embedding.preserve
#check CatLib.Subfactor.Embedding.tracial
#check CatLib.Subfactor.FiniteIndex.analysis
#check CatLib.Subfactor.FiniteIndex.basis
#check CatLib.Subfactor.FiniteIndex.basis_index
#check CatLib.Subfactor.FiniteIndex.index_eq
#check CatLib.Subfactor.Embedding.bimodule
#check CatLib.Subfactor.FiniteIndex.bimoduleIso
#check CatLib.Subfactor.FiniteIndex.system
#check CatLib.Subfactor.FiniteIndex.decomposition
#check CatLib.Subfactor.FiniteIndex.index_dimension
#check CatLib.Subfactor.FiniteIndex.cyclotomic
#check CatLib.Subfactor.FiniteIndex.index_of_principal
#check CatLib.Subfactor.FiniteIndex.principal_tail
#check CatLib.Subfactor.FiniteIndex.small_index
#check CatLib.Subfactor.Embedding.Amplification
#check CatLib.Subfactor.Embedding.Amplification.resolve
#check CatLib.Subfactor.Embedding.Amplification.jonesIndex
#check CatLib.Subfactor.Embedding.Amplification.index_eq
#check CatLib.Subfactor.Embedding.Amplification.independent
#check CatLib.Subfactor.Embedding.Amplification.cyclotomic
#check CatLib.Subfactor.Embedding.Amplification.principal_index
#check CatLib.Subfactor.Embedding.Amplification.principal_tail
#check CatLib.Subfactor.Embedding.Amplification.small_index

-- Detect finite depth by a full projection above one finite semisimple level.
#check CatLib.SchurIdempotents.exists_of_semisimple
#check CatLib.FiniteDepth.full_iff
#check CatLib.FiniteDepth.covers_all
#check CatLib.FiniteDepth.System.eventually_full
#check CatLib.FiniteDepth.Level.exists_of_semisimple
#check CatLib.FiniteDepth.Level.system
#check CatLib.FiniteDepth.System.end_power
#check CatLib.FiniteDepth.system_iff
#check CatLib.Subfactor.Embedding.unitRetract
#check CatLib.Subfactor.Embedding.unitRetract_projection
#check CatLib.Subfactor.Embedding.Stabilizes
#check CatLib.Subfactor.Embedding.stabilizes_iff
#check CatLib.Subfactor.Embedding.Amplification.cyclotomic_of_stabilizes

-- Consequences of finite index before imposing finite depth.
#check CatLib.Subfactor.Frame.Orthogonal.adjoint
#check CatLib.Subfactor.Frame.Adj.positive
#check CatLib.Subfactor.Compatible.adjoint
#check CatLib.Subfactor.Basis.power_compatible
#check CatLib.Subfactor.Frame.trace_nonneg
#check CatLib.Subfactor.Compatible.split
#check CatLib.Subfactor.Compatible.finite
#check CatLib.Subfactor.Compatible.bound
#check CatLib.Subfactor.Compatible.semisimple
#check CatLib.Subfactor.Basis.hom_finite
#check CatLib.Subfactor.Basis.power_dim
#check CatLib.Subfactor.Basis.hom_bound
#check CatLib.Subfactor.Basis.end_power
#check CatLib.Subfactor.Embedding.Amplification.level
#check CatLib.Subfactor.Embedding.Amplification.level_bound
#check CatLib.Subfactor.Embedding.Amplification.finite_depth_iff
#check CatLib.Subfactor.Embedding.Amplification.cyclotomic_of_full

-- Section 3. Finite depth as finiteness of simple isomorphism classes.
#check CatLib.FiniteDepth.Vertices
#check CatLib.FiniteDepth.System.vertexEquiv
#check CatLib.FiniteDepth.common_level
#check CatLib.FiniteDepth.vertices_iff
#check CatLib.Subfactor.Embedding.HasFiniteDepth
#check CatLib.Subfactor.Embedding.Amplification.depth_iff_full
#check CatLib.Subfactor.Embedding.Amplification.depth_iff_system
#check CatLib.Subfactor.Embedding.Amplification.summands
#check CatLib.Subfactor.Embedding.Amplification.vertices
#check CatLib.Subfactor.Embedding.Amplification.even
#check CatLib.Subfactor.Embedding.Amplification.index_dimension
#check CatLib.Subfactor.Embedding.Amplification.cyclotomic_of_finite_depth
#check CatLib.Subfactor.Embedding.Amplification.graph_index

-- Comparing free right modules with induced N–M bimodules.
#check CatLib.ModuleEilenbergWatts.Mixed
#check CatLib.ModuleEilenbergWatts.Mixed.evaluationFullyFaithful
#check CatLib.ModuleEilenbergWatts.FreeComparison.homEquiv
#check CatLib.ModuleEilenbergWatts.FreeComparison.fullyFaithful
#check CatLib.ModuleEilenbergWatts.FreeComparison.coefficientFullyFaithful
#check CatLib.RightModules.mapFreeIso
#check CatLib.LinearFamilyEquiv.split
#check CatLib.LinearFamilyEquiv.corners
#check CatLib.LinearFamilyEquiv.scalar_iff
#check CatLib.Subfactor.Inclusion.induce
#check CatLib.Subfactor.Basis.envelopeComparison

-- Section 3. Both vertex sets and the edges from mixed bimodules.
#check CatLib.LinearFamilyEquiv.classEquiv
#check CatLib.LinearFamilyEquiv.multiplicity
#check CatLib.FiniteDepth.freeClasses
#check CatLib.Subfactor.Inclusion.Odd
#check CatLib.Subfactor.Inclusion.odd_classes
#check CatLib.Subfactor.Inclusion.edges
#check CatLib.Subfactor.Inclusion.edges_eq
#check CatLib.Subfactor.Depth.oddEquiv
#check CatLib.Subfactor.Depth.evenEquiv
#check CatLib.Subfactor.Depth.edge_eq
#check CatLib.Subfactor.Depth.principal_iff
#check CatLib.Subfactor.Embedding.Principal
#check CatLib.Subfactor.Embedding.Amplification.principal_iff
#check CatLib.Subfactor.Embedding.Amplification.index_of_graph
