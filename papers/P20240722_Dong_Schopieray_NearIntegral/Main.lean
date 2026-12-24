/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:42:24 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Adjoint
public import CatLib.FusionCategory.NearIntegral.Group
public import CatLib.FusionRing.NearIntegral.Ising
public import CatLib.FusionCategory.NearIntegral.PointedCommutativity
public import CatLib.FusionCategory.NearIntegral.CommutativityCriterion
public import CatLib.FusionCategory.NearIntegral.RepeatedRatio
public import CatLib.FusionCategory.NearIntegral.RankSeven
public import CatLib.FusionCategory.NearIntegral.RepeatedProfile
public import CatLib.FusionCategory.NearIntegral.ThreeCycle
public import CatLib.FusionCategory.NearIntegral.ExceptionalPair
public import CatLib.FusionCategory.NearIntegral.RankEight
public import CatLib.FusionCategory.NearIntegral.Translation.Full
public import CatLib.FusionCategory.NearIntegral.Translation.Dual
public import CatLib.FusionCategory.NearIntegral.Squarefree
public import CatLib.FusionCategory.NearIntegral.TraceTest
public import CatLib.FusionCategory.NearIntegral.TraceBound
public import CatLib.FusionCategory.NearIntegral.Spectrum.Cubic
public import CatLib.FusionCategory.NearIntegral.Spectrum.PairBound
public import CatLib.FusionCategory.NearIntegral.Odd
public import CatLib.FusionCategory.Dimension.Odd.Discriminant
public import CatLib.FusionCategory.NearIntegral.CentralRestrictions
public import CatLib.FusionCategory.NearIntegral.Spectrum.FourthTest
public import CatLib.FusionCategory.NearIntegral.Spectrum.FilteredCoefficient
public import CatLib.FusionCategory.NearIntegral.Spectrum.LiftTest
public import CatLib.FusionCategory.NearIntegral.Spectrum.SquareLower
public import CatLib.FusionCategory.NearIntegral.Spectrum.PureProducts
public import CatLib.FusionCategory.NearIntegral.Spectrum.PureBalance
public import CatLib.FusionCategory.NearIntegral.Spectrum.SignedInverse
public import CatLib.FusionCategory.NearIntegral.Spectrum.OrdinaryProduct
public import CatLib.FusionCategory.NearIntegral.Spectrum.TwistMoment
public import CatLib.FusionCategory.NearIntegral.Spectrum.Conductor
public import CatLib.FusionCategory.NearIntegral.Spectrum.OddIndicator
public import CatLib.FusionCategory.NearIntegral.Spectrum.LiftSplitting
public import CatLib.FusionCategory.NearIntegral.Spectrum.PureDefect
public import CatLib.FusionCategory.NearIntegral.Spectrum.PureTail
public import CatLib.FusionCategory.NearIntegral.Spectrum.MissingMass
public import CatLib.FusionCategory.NearIntegral.Spectrum.SharedPrimes
public import CatLib.FusionCategory.NearIntegral.Spectrum.RowRestriction
public import CatLib.FusionCategory.NearIntegral.Spectrum.TwistDivisor
public import CatLib.FusionCategory.NearIntegral.Spectrum.MugerIndex
public import CatLib.FusionCategory.NearIntegral.Spectrum.LiftConductor
public import CatLib.FusionCategory.NearIntegral.NegativeCharacter
public import CatLib.FusionCategory.NearIntegral.TannakianCentralizer
public import CatLib.FusionCategory.NearIntegral.Spectrum.OddLifts
public import CatLib.FusionCategory.NearIntegral.Spectrum.SelfDualLifts

/-! # Near-integral fusion

Jingcheng Dong and Andrew Schopieray,
[arXiv:2407.15955](https://arxiv.org/abs/2407.15955).
See the [guide](README.md) for scope.
-/

open CatLib

-- Section 3.1 and Lemma 3.2.
#check BasedRingData.IsNearIntegralAt.mul_exceptional
#check BasedRingData.IsNearIntegralAt.exceptional_mul
#check BasedRingData.IsNearIntegralAt.integral_left
#check BasedRingData.IsNearIntegralAt.integral_right
#check BasedRingData.IsNearIntegralAt.square_coeff
#check BasedRingData.IsNearIntegralAt.quadratic
#check BasedRingData.IsNearIntegralAt.kappa_lt_mass

-- Proposition 3.3 and Theorem 3.6.
#check BasedRingData.IsNearIntegralAt.negativeCharacter_negative
#check BasedRingData.IsNearIntegralAt.negativeCharacter_ne
#check BasedRingData.IsNearIntegralAt.character_ne_zero_iff
#check BasedRingData.isNearIntegralAt_iff
#check exists_nearIntegralAt_iff
#check isNearIntegralAt_iff_basedRing
#check isNearIntegralAt_iff_character

-- Proposition 3.4 and the representation-indexed correction to Corollary 3.5.
#check BasedRingData.IsNearIntegralAt.regularPart_left
#check BasedRingData.IsNearIntegralAt.regularPart_zero
#check BasedRingData.IsNearIntegralAt.extension
#check BasedRingData.IsNearIntegralAt.exceptional_central
#check BasedRingData.IsNearIntegralAt.nonzero_classification
#check BasedRingData.IsNearIntegralAt.restrict_irreducible
#check BasedRingData.IsNearIntegralAt.restrict_nonPerron
#check BasedRingData.IsNearIntegralAt.codegrees
#check NearIntegral.Ising.inherited_mass

-- Fusion category consequences.
#check IsNearIntegralAt.fusion_natural
#check IsNearIntegralAt.no_other_constituent
#check IsNearIntegralAt.square_multiplicity
#check IsNearIntegralAt.quadratic
#check IsNearIntegralAt.generator

-- Lemma 4.1.
#check NearIntegral.conjugate_of_quadratic
#check IsNearIntegralAt.signed_dimension
#check IsNearIntegralAt.moves_signed_dimension
#check IsNearIntegralAt.signed_quadratic
#check IsNearIntegralAt.conjugate_dimension
#check IsNearIntegralAt.spherical_and_pseudoUnitary_conjugate

-- Lemma 4.8 and Proposition 4.9.
#check IsNearIntegralAt.pivotal_dimension
#check IsNearIntegralAt.transparent_iff_twist
#check IsNearIntegralAt.transparent_iff_drinfeld
#check IsNearIntegralAt.exceptional_transparent_iff
#check IsNearIntegralAt.tannakian_le_center
#check IsNearIntegralAt.center_tannakian

-- Self-crossing traces, symmetry of the complement and Proposition 4.12.
#check FusionCenter.ribbonTrace_self_braiding
#check FusionCenter.channelCrossing_sq
#check FusionCenter.channelCrossing_trace
#check FusionCenter.twist_sq_dimension
#check pow_four_of_mem_gaussian
#check IsNearIntegralAt.monodromy_sign
#check IsNearIntegralAt.twist_sq
#check IsNearIntegralAt.symmetric_complement
#check IsNearIntegralAt.complement_tannakian_iff
#check IsNearIntegralAt.kappa_eq_zero
#check IsNearIntegralAt.ribbon_quadratic
#check IsNearIntegralAt.twist_pow_sixteen
#check IsNearIntegralAt.nontransparent_case
#check IsNearIntegralAt.non_tannakian_case

-- Proposition 4.11.
#check IsNearIntegralAt.exceptional_balancing
#check IsNearIntegralAt.exceptional_entry_nonsymmetric
#check IsNearIntegralAt.twist_relation
#check IsNearIntegralAt.integral_of_central
#check IsNearIntegralAt.trace_integer_cases
#check IsNearIntegralAt.integral_alternatives
#check IsNearIntegralAt.tannakian_case

-- Lemma 4.3 and Proposition 4.10 (intrinsic results and braided equivalence).
#check IsNearIntegralAt.swap_roots
#check IsNearIntegralAt.projector_dimension
#check IsNearIntegralAt.mass_dvd_kappa
#check IsNearIntegralAt.weak_iff_categorical
#check IsNearIntegralAt.central_of_irrational
#check IsNearIntegralAt.irrational_bound
#check IsNearIntegralAt.irrational_parameters
#check IsNearIntegralAt.irrational_rank
#check IsNearIntegralAt.irrational_dimension
#check IsNearIntegralAt.fibonacci_square
#check IsNearIntegralAt.irrational_modular
#check IsNearIntegralAt.fifth_root_twist
#check ChannelComparison.Basis.recognition
#check Fibonacci.Split.MatrixData.hexagon
#check Fibonacci.Split.normal_form
#check Fibonacci.Split.galois_equivalence
#check SlTwo.SU2.adjoint_property
#check SlTwo.SU2.adjoint_iff
#check SlTwo.SU2.even_categoryTable
#check SlTwo.SU2.parameter_at_five
#check SlTwo.SU2.equivalentAtFive_of_fibonacci
#check IsNearIntegralAt.adjoint_of_irrational
#check IsNearIntegralAt.adjoint_of_categorical

-- Proposition 4.13.
#check OddSquarefree.symmetrizable_of_index
#check OddSquarefree.representation_of_symmetrizable
#check IsNearIntegralAt.complement_mass
#check IsNearIntegralAt.group_of_odd_squarefree_index
#check IsNearIntegralAt.group_of_index_three

-- Proposition 4.4 for a pointed complement, without a braiding.
#check IsNearIntegralAt.ordinary_one
#check IsNearIntegralAt.pointed_average
#check IsNearIntegralAt.pointed_character_root
#check IsNearIntegralAt.pointed_row_dimension
#check IsNearIntegralAt.pointed_induction
#check IsNearIntegralAt.ordinary_bound
#check IsNearIntegralAt.pointed_lift
#check IsNearIntegralAt.exceptional_commutes
#check IsNearIntegralAt.pointed_commutes
#check IsNearIntegralAt.commutative_of_pointed_complement

-- Proposition 4.4 and the equality condition in the general case.
#check CatLib.InducedUnit.faithful_transfer
#check CatLib.InducedUnit.commutative_iff_end
#check CatLib.InducedUnit.commutative_iff_multiplicity_free
#check CatLib.InducedUnit.transfer_fixed
#check CatLib.InducedUnit.multiplicity_of_transfer
#check CatLib.IsNearIntegralAt.galois_restriction
#check CatLib.IsNearIntegralAt.pivotal_eigenline
#check CatLib.IsNearIntegralAt.repeated_contains
#check CatLib.IsNearIntegralAt.weighted_count
#check CatLib.IsNearIntegralAt.support_count_le
#check CatLib.IsNearIntegralAt.support_count_eq_iff

-- Restrictions on a possible failure of the unweighted equality in (21)–(25).
#check CatLib.InducedUnit.transfer_conjugate
#check CatLib.InducedUnit.eigenvalue_le
#check CatLib.InducedUnit.transfer_simple_scalar
#check CatLib.InducedUnit.transfer_average
#check CatLib.IsNearIntegralAt.galois_restriction_mass
#check CatLib.IsNearIntegralAt.eigenline_simple
#check CatLib.IsNearIntegralAt.repeated_action
#check CatLib.IsNearIntegralAt.repeated_fixed
#check CatLib.IsNearIntegralAt.repeated_dimension
#check CatLib.IsNearIntegralAt.quotient_integral
#check CatLib.IsNearIntegralAt.repeated_dvd
#check CatLib.IsNearIntegralAt.mass_rank
#check CatLib.IsNearIntegralAt.special_pair
#check CatLib.IsNearIntegralAt.support_norm
#check CatLib.IsNearIntegralAt.repetition_bound
#check CatLib.IsNearIntegralAt.commutative_of_rank_le_six
#check CatLib.IsNearIntegralAt.ordinary_average
#check CatLib.IsNearIntegralAt.repeated_weight
#check CatLib.IsNearIntegralAt.repetition_separates
#check CatLib.IsNearIntegralAt.count_gap
#check CatLib.IsNearIntegralAt.commutative_iff_small_defect

-- Proposition 4.4 through rank seven and the two-exception criterion.
#check CatLib.BasedRingData.basis_central_of_two_exceptions
#check CatLib.BasedRingData.commutative_of_two_exceptions
#check CatLib.IsNearIntegralAt.support_dimension
#check CatLib.IsNearIntegralAt.repetition_seven
#check CatLib.IsNearIntegralAt.noninvertible_count
#check CatLib.IsNearIntegralAt.unit_count
#check CatLib.IsNearIntegralAt.commutative_of_two_noninvertibles
#check CatLib.IsNearIntegralAt.commutative_of_rank_le_seven

-- Ordinary multiplicities in the exceptional block of a repeated constituent.
#check FusionCenter.endFamily_component_zero
#check FusionCenter.endCrossing_block_zero
#check FusionCenter.transfer_block_zero
#check FusionCenter.transfer_block_trace_nonunit
#check InducedUnit.diagonalTrace_mul
#check InducedUnit.diagonalTrace_retract
#check IsNearIntegralAt.cut_transfer
#check IsNearIntegralAt.cut_crossing
#check IsNearIntegralAt.cut_comm
#check IsNearIntegralAt.piece_idem
#check IsNearIntegralAt.piece_trace
#check IsNearIntegralAt.piece_bound
#check IsNearIntegralAt.pieceCrossing
#check IsNearIntegralAt.repeated_piece
#check IsNearIntegralAt.repeated_profile

-- Commutator eigenvalues and the two integral seven-label complements.
#check FusionCenter.Restriction.averageUnit_coefficient
#check InducedUnit.detected
#check InducedUnit.commutator_detected
#check InducedUnit.commutator_average
#check IsNearIntegralAt.commutator_obstruction
#check IsNearIntegralAt.ThreeCycle.orbit
#check IsNearIntegralAt.ThreeCycle.trace_values
#check IsNearIntegralAt.ThreeCycle.eigen
#check IsNearIntegralAt.ThreeCycle.impossible

-- The two exceptional characters and the masses on all other blocks.
#check FusionCenter.Restriction.character_of_line
#check InducedUnit.line_of_vector
#check InducedUnit.line_exists
#check InducedUnit.line_of_transfer
#check InducedUnit.line_of_character
#check InducedUnit.Line.vector
#check InducedUnit.Line.unique
#check InducedUnit.Line.row
#check InducedUnit.Line.constituent
#check InducedUnit.Line.value
#check InducedUnit.integral_of_unique_value
#check InducedUnit.central_scalar
#check InducedUnit.paired_coordinate
#check InducedUnit.trace_by_support
#check InducedUnit.residual_sum
#check InducedUnit.residual_zero
#check InducedUnit.Line.residual
#check IsNearIntegralAt.annihilated_piece
#check IsNearIntegralAt.annihilated_profile
#check IsNearIntegralAt.annihilated_dimension
#check IsNearIntegralAt.annihilated_mass
#check IsNearIntegralAt.exceptional_character
#check IsNearIntegralAt.exceptional_pair

-- Proposition 4.4 through rank eight.
#check IsNearIntegralAt.Eight.pattern
#check IsNearIntegralAt.Eight.Pattern.total
#check IsNearIntegralAt.Eight.Pattern.integers
#check IsNearIntegralAt.Eight.Pattern.average
#check IsNearIntegralAt.Eight.Pattern.profile
#check IsNearIntegralAt.Eight.Sizes.complete
#check IsNearIntegralAt.Eight.dims_complete
#check IsNearIntegralAt.Eight.equal_cases
#check IsNearIntegralAt.Eight.rows_complete
#check IsNearIntegralAt.Eight.profiles_complete
#check IsNearIntegralAt.Eight.survives
#check IsNearIntegralAt.Eight.enumeration
#check IsNearIntegralAt.Eight.Sorted.possibilities_mem
#check IsNearIntegralAt.Eight.Data.trace
#check IsNearIntegralAt.Eight.Data.table
#check IsNearIntegralAt.Eight.Data.candidate
#check IsNearIntegralAt.Eight.count
#check IsNearIntegralAt.Eight.fixed
#check IsNearIntegralAt.Eight.equal_dimensions
#check IsNearIntegralAt.Eight.distinct
#check IsNearIntegralAt.Eight.ordered
#check IsNearIntegralAt.commutative_of_rank_le_eight

-- Translation on the exceptional sector in arbitrary rank.
#check FusionCenter.transfer_family
#check IsNearIntegralAt.fixed_projection
#check IsNearIntegralAt.fixed_mass
#check IsNearIntegralAt.fixed_vanishing
#check IsNearIntegralAt.intertwines_family
#check IsNearIntegralAt.wrapAt_whisker
#check IsNearIntegralAt.intertwines_transfer
#check IsNearIntegralAt.intertwiner_zero
#check IsNearIntegralAt.factors
#check IsNearIntegralAt.Compatible.mate
#check IsNearIntegralAt.translation_full
#check IsNearIntegralAt.Compatible.of_hom
#check IsNearIntegralAt.faithful_translation
#check IsNearIntegralAt.translation_iff

-- Self-duality at the one-simple bimodule.
#check BimoduleCategory.self_dual
#check FiniteSemisimpleBimoduleCategory.dual_of_single
#check IsNearIntegralAt.stable_left
#check IsNearIntegralAt.stable_right
#check IsNearIntegralAt.semisimple_sector
#check IsNearIntegralAt.sector_exact
#check IsNearIntegralAt.sector
#check IsNearIntegralAt.compatible_app
#check IsNearIntegralAt.point_ext
#check IsNearIntegralAt.sector_fullyFaithful
#check IsNearIntegralAt.sector_equivalence

-- Proposition 4.4 under squarefree arithmetic in arbitrary rank.
#check IsNearIntegralAt.Spectrum.dvd_cast
#check IsNearIntegralAt.Spectrum.dvd_squarefree
#check IsNearIntegralAt.Spectrum.trace_ratio
#check IsNearIntegralAt.Spectrum.ratio_dvd
#check IsNearIntegralAt.Spectrum.ratio_extreme
#check IsNearIntegralAt.Spectrum.exists_column
#check IsNearIntegralAt.Spectrum.Column.dim_eq
#check IsNearIntegralAt.Spectrum.Column.nz
#check IsNearIntegralAt.Spectrum.Column.square
#check IsNearIntegralAt.Spectrum.Column.integral
#check IsNearIntegralAt.Spectrum.Column.signed
#check IsNearIntegralAt.Spectrum.Column.inverse
#check IsNearIntegralAt.Spectrum.Column.twice
#check IsNearIntegralAt.Spectrum.Column.integral_inv
#check IsNearIntegralAt.Spectrum.Column.ordinary_nonneg
#check IsNearIntegralAt.Spectrum.Column.independent
#check IsNearIntegralAt.Spectrum.Column.move
#check IsNearIntegralAt.Spectrum.Column.decomp
#check IsNearIntegralAt.Spectrum.Column.decomp_move
#check IsNearIntegralAt.Spectrum.Column.pair_of_pos
#check IsNearIntegralAt.Spectrum.Column.extreme
#check IsNearIntegralAt.Spectrum.Column.unit
#check IsNearIntegralAt.Spectrum.Column.nontrivial
#check IsNearIntegralAt.Spectrum.Column.moment
#check IsNearIntegralAt.Spectrum.Column.weight_eq
#check IsNearIntegralAt.Spectrum.Column.pure
#check IsNearIntegralAt.Spectrum.Column.factor
#check IsNearIntegralAt.Spectrum.Column.mass
#check IsNearIntegralAt.Spectrum.ordinary_line
#check IsNearIntegralAt.Spectrum.ordinary_hom
#check IsNearIntegralAt.Spectrum.ordinary_support
#check IsNearIntegralAt.central_lifts_of_squarefree
#check IsNearIntegralAt.commutative_of_squarefree

-- Intermediate eigenvalues and a finite test in arbitrary rank.
#check FusionCenter.integral_moment
#check FusionCenter.traceFilter
#check FusionCenter.filtered_moment
#check IsNearIntegralAt.Spectrum.candidates
#check IsNearIntegralAt.Spectrum.candidate_of_trace
#check IsNearIntegralAt.Spectrum.intermediate
#check IsNearIntegralAt.Spectrum.Column.pair_term
#check IsNearIntegralAt.Spectrum.Column.outer_value
#check IsNearIntegralAt.Spectrum.Column.roots
#check IsNearIntegralAt.Spectrum.Column.ordinary_eval
#check IsNearIntegralAt.Spectrum.Column.reverse_eval
#check IsNearIntegralAt.Spectrum.Column.filter_zero
#check IsNearIntegralAt.Spectrum.Column.filtered_term
#check IsNearIntegralAt.Spectrum.Column.filtered_mass
#check IsNearIntegralAt.central_lifts_of_dvd
#check IsNearIntegralAt.commutative_of_central_lifts
#check IsNearIntegralAt.Spectrum.traceTest
#check IsNearIntegralAt.Spectrum.examples
#check IsNearIntegralAt.central_lifts_of_traceTest
#check IsNearIntegralAt.commutative_of_traceTest

-- Central subrings and the square of a repeated multiplicity.
#check InducedUnit.TransferRestriction.restrict
#check InducedUnit.TransferRestriction.basis
#check InducedUnit.TransferRestriction.right_mem
#check InducedUnit.TransferRestriction.mul_basis
#check InducedUnit.TransferRestriction.mul
#check InducedUnit.TransferRestriction.trace
#check InducedUnit.TransferRestriction.Central
#check InducedUnit.TransferRestriction.commute_basis
#check InducedUnit.TransferRestriction.commute
#check InducedUnit.TransferRestriction.mask
#check InducedUnit.TransferRestriction.inc
#check InducedUnit.TransferRestriction.proj
#check InducedUnit.TransferRestriction.idem
#check InducedUnit.TransferRestriction.block
#check InducedUnit.TransferRestriction.restrict_basis
#check InducedUnit.TransferRestriction.compressed
#check InducedUnit.TransferRestriction.scalar_action
#check InducedUnit.TransferRestriction.coeff
#check InducedUnit.TransferRestriction.compress
#check InducedUnit.TransferRestriction.block_scalar
#check InducedUnit.TransferRestriction.diagonal
#check InducedUnit.TransferRestriction.full_idem
#check InducedUnit.TransferRestriction.full_trace
#check InducedUnit.TransferRestriction.slice_trace
#check InducedUnit.TransferRestriction.full_right
#check InducedUnit.TransferRestriction.full_left
#check InducedUnit.TransferRestriction.slice_square
#check InducedUnit.TransferRestriction.square_zero
#check InducedUnit.TransferRestriction.nonneg
#check InducedUnit.TransferRestriction.compare
#check InducedUnit.TransferRestriction.below
#check InducedUnit.TransferRestriction.restriction_trace
#check InducedUnit.TransferRestriction.index
#check IsNearIntegralAt.positive_embedding
#check IsNearIntegralAt.submass
#check IsNearIntegralAt.central_index
#check IsNearIntegralAt.lifted_subring
#check IsNearIntegralAt.vacuum_sq_le_gcd
#check IsNearIntegralAt.commutative_of_small_gcd
#check IsNearIntegralAt.Spectrum.traceBound
#check IsNearIntegralAt.Spectrum.small_bounds
#check IsNearIntegralAt.repeated_trace_bound
#check IsNearIntegralAt.commutative_of_trace_bound
#check IsNearIntegralAt.commutative_of_squarefree_bound

-- The complete cubic moment and the overlap with induction.
#check IsNearIntegralAt.Spectrum.Column.traceValue
#check IsNearIntegralAt.Spectrum.Column.trace_eq
#check IsNearIntegralAt.Spectrum.Column.dimension_sum
#check IsNearIntegralAt.Spectrum.Column.cubic_term
#check IsNearIntegralAt.Spectrum.Column.exact_moment
#check IsNearIntegralAt.Spectrum.Column.self_dual
#check IsNearIntegralAt.Spectrum.Column.vacuum_one
#check IsNearIntegralAt.Spectrum.Column.masses
#check IsNearIntegralAt.Spectrum.Column.positive
#check IsNearIntegralAt.Spectrum.Column.gram_identity
#check IsNearIntegralAt.Spectrum.Column.residual
#check IsNearIntegralAt.Spectrum.Column.upper
#check IsNearIntegralAt.Spectrum.Column.minimal

-- Using both columns to bound the intermediate trace.
#check IsNearIntegralAt.Spectrum.Column.trace_nonneg
#check IsNearIntegralAt.Spectrum.Column.contribution
#check IsNearIntegralAt.Spectrum.boundedCandidates
#check IsNearIntegralAt.Spectrum.bound_trace
#check IsNearIntegralAt.Spectrum.Column.pair_bound
#check IsNearIntegralAt.Spectrum.Column.bounded
#check IsNearIntegralAt.Spectrum.reduced_bounds

-- Odd integral dimension, dual pairs and the ordinary subcategory.
#check OddDimension.Data.indicator_zero
#check OddDimension.Data.nonselfdual
#check OddDimension.Data.odd_simple
#check OddDimension.Data.mass_rank
#check OddDimension.Data.divides
#check OddDimension.Data.paired_mass
#check OddDimension.Data.paired_rank
#check OddDimension.Data.repeated
#check OddDimension.Data.commutative
#check OddDimension.data
#check OddDimension.odd_dimensions
#check OddDimension.rank
#check OddDimension.commutative
#check IsNearIntegralAt.complement_size
#check IsNearIntegralAt.commutative_of_complement
#check IsNearIntegralAt.odd_rank
#check IsNearIntegralAt.commutative_of_odd

-- Restricted Hopf rows and the discriminant of a dual pair in any rank.
#check QuadraticOrbit.common
#check QuadraticOrbit.integral_gap
#check QuadraticOrbit.discriminant
#check OddDimension.Data.row_unit
#check OddDimension.Data.row_dual
#check OddDimension.Data.dual_row
#check OddDimension.Data.row_restrict
#check OddDimension.Data.row_product
#check OddDimension.Data.entry
#check OddDimension.Data.row_galois
#check OddDimension.Data.row_integral
#check OddDimension.Data.row_norm
#check OddDimension.Data.gap_sum
#check OddDimension.Data.discriminant_divisor
#check OddDimension.Data.codegree_divisor

-- Dominant restrictions, braidings and the centralizer of the Galois unit.
#check ClosedSimpleClasses.mem_centralizer_galois_iff
#check ClosedSimpleClasses.mem_iff_centralizes_galois
#check ClosedSimpleClasses.centralizer_generated_galois
#check FusionCenter.fullOn_of_dominant_family
#check FusionCenter.dominant_bound
#check FusionCenter.centralizer_product
#check FusionCenter.fullOn_of_dominant_centralizer
#check FusionCenter.section_of_dominant_pair
#check IsNearIntegralAt.dominant_of_exceptional
#check IsNearIntegralAt.braiding_of_centralizes
#check IsNearIntegralAt.braiding_of_scalar
#check IsNearIntegralAt.braiding_of_simple_product
#check IsNearIntegralAt.full_iff_centralizer_dominant
#check IsNearIntegralAt.commutative_of_scalar
#check IsNearIntegralAt.Spectrum.Column.preimage
#check IsNearIntegralAt.Spectrum.Column.fixed
#check IsNearIntegralAt.Spectrum.Column.galois_row
#check IsNearIntegralAt.Spectrum.Column.centralizes_iff
#check IsNearIntegralAt.Spectrum.Column.generated
#check IsNearIntegralAt.Spectrum.Column.generates
#check IsNearIntegralAt.Spectrum.Column.dominant_of_occurs
#check IsNearIntegralAt.Spectrum.Column.dominant_of_not_le
#check IsNearIntegralAt.Spectrum.Column.centralizer_dominant
#check IsNearIntegralAt.Spectrum.Column.full_lifts
#check IsNearIntegralAt.Spectrum.Column.dominant_centralizer_of_missing
#check IsNearIntegralAt.Spectrum.Column.full_of_missing
#check IsNearIntegralAt.Spectrum.Column.section_of_missing
#check IsNearIntegralAt.Spectrum.Column.subcategory_alternative
#check IsNearIntegralAt.Spectrum.Column.dominant_iff
#check IsNearIntegralAt.Spectrum.Column.galois_mem_of_vacuum
#check IsNearIntegralAt.Spectrum.Column.full_iff
#check IsNearIntegralAt.Spectrum.Column.dominant_iff_contains

-- Proposition 4.4. The fourth moment, its equality case and a sufficient inequality.
#check FusionCenter.product_norm
#check IsNearIntegralAt.lifted_index
#check IsNearIntegralAt.Spectrum.Column.square_moment
#check IsNearIntegralAt.Spectrum.Column.square_reverse
#check IsNearIntegralAt.Spectrum.Column.square_term
#check IsNearIntegralAt.Spectrum.Column.fourth_moment
#check IsNearIntegralAt.Spectrum.Column.shifted
#check IsNearIntegralAt.Spectrum.Column.trace_range
#check IsNearIntegralAt.Spectrum.Column.fourth_bound
#check IsNearIntegralAt.Spectrum.Column.fourth_upper
#check IsNearIntegralAt.Spectrum.Column.lower_bounds
#check IsNearIntegralAt.Spectrum.Column.fourth_eq_iff
#check IsNearIntegralAt.Spectrum.Column.endpoints_iff
#check IsNearIntegralAt.Spectrum.Column.repeated_fourth
#check IsNearIntegralAt.Spectrum.Column.commutative_of_fourth

-- Proposition 4.4. Multiplicity formulas and divisibility for every centralizer simple.
#check FusionCenter.ribbon_subcategory_sum
#check FusionCenter.traceFilter_realization
#check FusionCenter.filtered_link
#check IsNearIntegralAt.Spectrum.Column.signed_link
#check IsNearIntegralAt.Spectrum.Column.ordinary_link
#check IsNearIntegralAt.Spectrum.Column.paired_link
#check IsNearIntegralAt.Spectrum.Column.square_link
#check IsNearIntegralAt.Spectrum.Column.coefficient_factor
#check IsNearIntegralAt.Spectrum.Column.square_coefficient
#check IsNearIntegralAt.Spectrum.Column.extreme_of_mass
#check IsNearIntegralAt.Spectrum.Column.square_coefficient_iff
#check IsNearIntegralAt.Spectrum.Column.repeated_coefficient
#check IsNearIntegralAt.Spectrum.Column.commutative_of_coefficient
#check IsNearIntegralAt.Spectrum.Column.filtered_coefficient
#check IsNearIntegralAt.Spectrum.Column.repeated_filtered
#check IsNearIntegralAt.Spectrum.Column.commutative_of_filtered

-- Proposition 4.4. Local trace moments and detection of ordinary lifts.
#check IsNearIntegralAt.Spectrum.Column.isolated
#check IsNearIntegralAt.Spectrum.Column.projected
#check IsNearIntegralAt.Spectrum.Column.projected_reverse
#check IsNearIntegralAt.Spectrum.Column.local_moment
#check IsNearIntegralAt.Spectrum.Column.induced
#check IsNearIntegralAt.Spectrum.Column.moved_induced
#check IsNearIntegralAt.Spectrum.Column.total
#check IsNearIntegralAt.Spectrum.Column.regular
#check IsNearIntegralAt.Spectrum.Column.positive_mass
#check IsNearIntegralAt.Spectrum.Column.oriented
#check IsNearIntegralAt.Spectrum.Column.lift_saturates
#check IsNearIntegralAt.Spectrum.Column.missing_iff
#check IsNearIntegralAt.Spectrum.Column.has_lift_iff
#check IsNearIntegralAt.Spectrum.Column.lift_criterion

-- Signed Galois overlap forces pure exceptional summands of the square.
#check IsNearIntegralAt.Spectrum.Column.signed_rows
#check IsNearIntegralAt.Spectrum.Column.square_row
#check IsNearIntegralAt.Spectrum.Column.reverse_square_row
#check IsNearIntegralAt.Spectrum.Column.signed_overlap
#check IsNearIntegralAt.Spectrum.Column.pure_mass
#check IsNearIntegralAt.Spectrum.Column.pure_occurs
#check IsNearIntegralAt.Spectrum.Column.square_lower

-- Exceptional lifts and commutativity for squarefree quadratic discriminant.
#check IsNearIntegralAt.Spectrum.Column.quotient_dvd
#check IsNearIntegralAt.Spectrum.Column.pure_dvd
#check IsNearIntegralAt.Spectrum.Column.mixed_total
#check IsNearIntegralAt.Spectrum.Column.pure_lower
#check IsNearIntegralAt.Spectrum.Column.pure_one
#check IsNearIntegralAt.Spectrum.Column.pure_lift
#check IsNearIntegralAt.Spectrum.Column.pure_product
#check IsNearIntegralAt.Spectrum.Column.reaches_pure
#check IsNearIntegralAt.Spectrum.Column.pure_gram
#check IsNearIntegralAt.Spectrum.Column.vacuum_bound
#check IsNearIntegralAt.Spectrum.Column.commutative_of_pure_one
#check IsNearIntegralAt.Spectrum.Column.many_lifts
#check IsNearIntegralAt.commutative_of_squarefree_discriminant
#check IsNearIntegralAt.exceptional_lifts_of_squarefree_discriminant

-- Exact pure square sum, its equality case and the exceptional lift count.
#check IsNearIntegralAt.Spectrum.Column.ordinary_squares
#check IsNearIntegralAt.Spectrum.Column.pure_balance
#check IsNearIntegralAt.Spectrum.Column.pure_upper
#check IsNearIntegralAt.Spectrum.Column.pure_upper_iff
#check IsNearIntegralAt.Spectrum.Column.pure_exact
#check IsNearIntegralAt.Spectrum.Column.lift_count
#check IsNearIntegralAt.exceptional_lift_count
#check IsNearIntegralAt.exceptional_lift_count_minimal

-- Signed inverse of multiplication by z and pure intermediate constituents.
#check IsNearIntegralAt.Spectrum.Column.product_row
#check IsNearIntegralAt.Spectrum.Column.inverse_row
#check IsNearIntegralAt.Spectrum.Column.signed_inverse
#check IsNearIntegralAt.Spectrum.Column.path_balance
#check IsNearIntegralAt.Spectrum.Column.pure_path
#check IsNearIntegralAt.Spectrum.Column.square_paths

-- Ordinary lifts detected by fusion with the Galois partner of the unit.
#check IsNearIntegralAt.Spectrum.Column.product_dim
#check IsNearIntegralAt.Spectrum.Column.disjoint
#check IsNearIntegralAt.Spectrum.Column.ordinary_row
#check IsNearIntegralAt.Spectrum.Column.ordinary_product
#check IsNearIntegralAt.Spectrum.Column.product_masses
#check IsNearIntegralAt.Spectrum.Column.mixed_support
#check IsNearIntegralAt.Spectrum.Column.simple_product_iff
#check IsNearIntegralAt.Spectrum.Column.partner_iff

-- Proposition 4.4, twist moments of the quadratic rows.
#check IsNearIntegralAt.Spectrum.Column.twist_permutation
#check IsNearIntegralAt.Spectrum.Column.ordinary_twist
#check IsNearIntegralAt.Spectrum.Column.twist_moments
#check IsNearIntegralAt.Spectrum.Column.twist_first
#check IsNearIntegralAt.Spectrum.Column.twist_second
#check IsNearIntegralAt.Spectrum.Column.twist_weight

-- Conductor bounds on the multiplier and the second indicator.
#check CongruenceProjection.unipotent_moment_bound
#check CongruenceProjection.second_moment_bound
#check QuadraticCharacter.radical_conductor
#check CongruenceProjection.CongruenceMatrices.radical_bounds
#check IsNearIntegralAt.Spectrum.Column.radical_square
#check IsNearIntegralAt.Spectrum.Column.radical_row
#check IsNearIntegralAt.Spectrum.Column.conductor_bounds
#check IsNearIntegralAt.Spectrum.Column.multiplier_one
#check IsNearIntegralAt.kappa_of_squarefree_discriminant

-- The ordinary indicator at odd dimension and the squarefree lift count.
#check IsNearIntegralAt.ordinary_indicator_zero
#check IsNearIntegralAt.ordinary_indicator
#check IsNearIntegralAt.exceptional_sign_bound
#check IsNearIntegralAt.exceptional_indicator_one
#check IsNearIntegralAt.exact_lift_count

-- Twist-order constraints and the ribbon splitting of the center.
#check CongruenceProjection.CongruenceMatrices.radical_estimates
#check ClosedSimpleClasses.transparent_twist_sq
#check ClosedSimpleClasses.nondegenerate_of_twist_sq
#check IsNearIntegralAt.Spectrum.Column.conductor_estimates
#check IsNearIntegralAt.Spectrum.Column.balanced_of_coprime_twist
#check IsNearIntegralAt.Spectrum.Column.lifts_nondegenerate
#check IsNearIntegralAt.Spectrum.Column.lifts_squarefree
#check IsNearIntegralAt.nondegenerate_lifts_of_squarefree
#check IsNearIntegralAt.lift_splitting

-- Proposition 4.4, positivity and a bound on missing pure summands.
#check FusionCenter.fusion_shift_posSemidef
#check FusionCenter.difference_bound
#check IsNearIntegralAt.Spectrum.Column.shifted_positive
#check IsNearIntegralAt.Spectrum.Column.shifted_entry
#check IsNearIntegralAt.Spectrum.Column.square_bound
#check IsNearIntegralAt.Spectrum.Column.pure_ne
#check IsNearIntegralAt.Spectrum.Column.pure_residual
#check IsNearIntegralAt.Spectrum.Column.pure_bound
#check IsNearIntegralAt.Spectrum.Column.pure_equality
#check IsNearIntegralAt.Spectrum.Column.equality_mass
#check IsNearIntegralAt.Spectrum.Column.pure_saturation
#check IsNearIntegralAt.Spectrum.Column.vacuum_defect
#check IsNearIntegralAt.Spectrum.Column.commutative_of_defect

-- Proposition 4.4, simultaneous bounds on repeated constituents.
#check IsNearIntegralAt.Spectrum.Column.repeated_mass
#check IsNearIntegralAt.Spectrum.Column.pure_weight
#check IsNearIntegralAt.Spectrum.Column.remaining
#check IsNearIntegralAt.Spectrum.Column.remaining_eq
#check IsNearIntegralAt.Spectrum.Column.remaining_tail
#check IsNearIntegralAt.Spectrum.Column.tail_bound
#check IsNearIntegralAt.Spectrum.Column.product_restriction
#check IsNearIntegralAt.Spectrum.Column.partner_coeff
#check IsNearIntegralAt.Spectrum.Column.strict_weight
#check IsNearIntegralAt.Spectrum.Column.strict_tail
#check IsNearIntegralAt.Spectrum.Column.commutative_of_tail
#check IsNearIntegralAt.Spectrum.Column.commutative_of_nonlift_mass
#check IsNearIntegralAt.commutative_of_small_pure_tail

-- Proposition 4.4, mass outside the ordinary lifts and the cubic bound.
#check IsNearIntegralAt.Spectrum.Column.product_lower
#check IsNearIntegralAt.Spectrum.Column.outside_ratio
#check IsNearIntegralAt.Spectrum.Column.outside_product
#check IsNearIntegralAt.Spectrum.Column.outside_gap
#check IsNearIntegralAt.Spectrum.Column.outside_exists
#check IsNearIntegralAt.Spectrum.Column.weighted_excess
#check IsNearIntegralAt.Spectrum.Column.single_tail
#check IsNearIntegralAt.Spectrum.Column.repeated_tail
#check IsNearIntegralAt.Spectrum.Column.commutative_of_weighted_tail
#check IsNearIntegralAt.Spectrum.Column.nonliftMass
#check IsNearIntegralAt.Spectrum.Column.row_choice
#check IsNearIntegralAt.Spectrum.Column.nonlift_lower
#check IsNearIntegralAt.Spectrum.Column.cube_test
#check IsNearIntegralAt.Spectrum.Column.nonlift_cube
#check IsNearIntegralAt.commutative_of_pure_cube

-- Proposition 4.4 when the common prime divisors occur only once in N.
#check IsNearIntegralAt.Spectrum.Column.dot
#check IsNearIntegralAt.Spectrum.Column.dual_product
#check IsNearIntegralAt.Spectrum.Column.square_matrix
#check IsNearIntegralAt.Spectrum.Column.row_norm
#check IsNearIntegralAt.Spectrum.Column.row_norm_erase
#check IsNearIntegralAt.Spectrum.Column.norm_z
#check IsNearIntegralAt.Spectrum.Column.scaled_coefficient
#check IsNearIntegralAt.Spectrum.Column.pure_estimate
#check IsNearIntegralAt.Spectrum.Column.pure_distance
#check IsNearIntegralAt.Spectrum.Column.commutative_of_row_bounds
#check IsNearIntegralAt.Spectrum.Column.commutative_of_shared
#check IsNearIntegralAt.commutative_of_shared_primes

-- Proposition 4.4, orthogonality and the involution on corrected fusion rows.
#check IsNearIntegralAt.Spectrum.Column.unit_slot
#check IsNearIntegralAt.Spectrum.Column.reduced_dot
#check IsNearIntegralAt.Spectrum.Column.reduced_norm
#check IsNearIntegralAt.Spectrum.Column.orthogonal
#check IsNearIntegralAt.Spectrum.Column.integral_row
#check IsNearIntegralAt.Spectrum.Column.reduced_dimension
#check IsNearIntegralAt.Spectrum.Column.row_twist
#check IsNearIntegralAt.Spectrum.Column.reduced_twist
#check IsNearIntegralAt.Spectrum.Column.row_partner
#check IsNearIntegralAt.Spectrum.Column.corrected_symm
#check IsNearIntegralAt.Spectrum.Column.partner_mem
#check IsNearIntegralAt.Spectrum.Column.partner_exists
#check IsNearIntegralAt.Spectrum.Column.partner_swap
#check IsNearIntegralAt.Spectrum.Column.row_lower
#check IsNearIntegralAt.Spectrum.Column.row_restrict
#check IsNearIntegralAt.Spectrum.Column.reduced_restrict
#check IsNearIntegralAt.Spectrum.Column.partner_restrict
#check IsNearIntegralAt.Spectrum.Column.row_involution
#check IsNearIntegralAt.Spectrum.Column.exceptional_dvd
#check IsNearIntegralAt.Spectrum.Column.squarefree_involution

-- Proposition 4.4, a nontrivial lift via pure denominators and the two twist moments.
#check IsNearIntegralAt.Spectrum.Column.pure_square_divides
#check IsNearIntegralAt.Spectrum.Column.pure_denominator
#check IsNearIntegralAt.Spectrum.Column.pure_index
#check IsNearIntegralAt.Spectrum.Column.twist_difference
#check IsNearIntegralAt.Spectrum.Column.twist_divisor
#check IsNearIntegralAt.Spectrum.Column.trivial_lift_mass
#check IsNearIntegralAt.Spectrum.Column.trivial_lift_centralizer
#check IsNearIntegralAt.Spectrum.Column.nontrivial_lift
#check IsNearIntegralAt.exists_nontrivial_ordinary_lift

-- Proposition 4.4, the nondegenerate ordinary lift subcategory.
#check FusionCenter.higherGaussSum_mul_conj
#check FusionCenter.secondGaussSum_norm
#check FusionCenter.secondGaussSum_divisibility
#check ClosedSimpleClasses.subcategory_codegree
#check ClosedSimpleClasses.secondGauss_subcategory
#check ClosedSimpleClasses.central_pair_twist
#check ClosedSimpleClasses.muger_weighted_sum
#check ClosedSimpleClasses.muger_square_sum
#check IsNearIntegralAt.Spectrum.Column.denominator_distance
#check IsNearIntegralAt.Spectrum.Column.scaled_denominator
#check IsNearIntegralAt.Spectrum.Column.lift_dimension_sum
#check IsNearIntegralAt.Spectrum.Column.product_dimension
#check IsNearIntegralAt.Spectrum.Column.product_coefficients
#check IsNearIntegralAt.Spectrum.Column.centralizer_dimension
#check IsNearIntegralAt.Spectrum.Column.lift_mass_divides
#check IsNearIntegralAt.Spectrum.Column.centralizer_moment
#check IsNearIntegralAt.Spectrum.Column.pure_factor_codegree
#check IsNearIntegralAt.Spectrum.Column.pure_factor_divides
#check IsNearIntegralAt.Spectrum.Column.pure_factor_index
#check IsNearIntegralAt.Spectrum.Column.index_integral
#check IsNearIntegralAt.Spectrum.Column.index_one
#check IsNearIntegralAt.Spectrum.Column.all_lift_mass
#check IsNearIntegralAt.central_lifts_of_nondegenerate
#check IsNearIntegralAt.commutative_of_nondegenerate_lifts

-- Proposition 4.4, the square part of the ordinary dimension.
#check IsNearIntegralAt.nonunit_ordinary_restriction
#check IsNearIntegralAt.Spectrum.Column.fixed_lift_bound
#check IsNearIntegralAt.Spectrum.Column.nonselfdual_lift
#check IsNearIntegralAt.Spectrum.Column.small_conductor_defect
#check IsNearIntegralAt.central_lifts_of_square_part
#check IsNearIntegralAt.commutative_of_square_part

-- Equations (18)–(19) and Lemmas 4.2–4.3 on the negative character line.
#check InducedUnit.Line.dimension
#check InducedUnit.Line.weak_dimension
#check IsNearIntegralAt.negativeCharacter
#check IsNearIntegralAt.negative_ordinary
#check IsNearIntegralAt.negative_exceptional
#check IsNearIntegralAt.negative_codegree
#check IsNearIntegralAt.weak_kappa_lt
#check IsNearIntegralAt.negative_ratio
#check IsNearIntegralAt.negative_dimension
#check IsNearIntegralAt.weak_negative_dimension
#check IsNearIntegralAt.vacuum_exceptional_bound
#check IsNearIntegralAt.negative_restriction
#check IsNearIntegralAt.weak_negative_summand
#check IsNearIntegralAt.irrational_negative_restriction
#check IsNearIntegralAt.negative_restriction_iff
#check IsNearIntegralAt.weak_iff_kappa_lt
#check IsNearIntegralAt.negative_multiplicity

-- Centralizers of ordinary lifts and the weak integrality criterion
#check ClosedSimpleClasses.mem_centralizer_row_iff
#check ClosedSimpleClasses.mem_iff_centralizes_row
#check ClosedSimpleClasses.centralizer_generated_row
#check IsNearIntegralAt.negative_difference
#check IsNearIntegralAt.negative_generator
#check IsNearIntegralAt.ordinary_generator
#check IsNearIntegralAt.weak_iff_ordinary_centralizer
#check IsNearIntegralAt.weak_iff_tannakian_centralizer

-- Odd exceptional multiplicity, exponent and central lifts
#check Codegree.prime_dvd_dimension_multiple
#check IsNearIntegralAt.Spectrum.Column.dimension_norm
#check IsNearIntegralAt.Spectrum.Column.prime_exponent_divides
#check IsNearIntegralAt.Spectrum.Column.odd_level
#check IsNearIntegralAt.Spectrum.Column.second_eq_first_square
#check IsNearIntegralAt.Spectrum.Column.odd_parameter
#check IsNearIntegralAt.odd_multiplicity
#check IsNearIntegralAt.parameter_one_of_odd_squarefree
#check IsNearIntegralAt.central_lifts_of_odd_squarefree
#check IsNearIntegralAt.commutative_of_odd_squarefree

-- Odd twist level and self-dual central simples
#check FusionCenter.twist_row_convolution
#check FusionCenter.secondIndicator_galois_square
#check FusionCenter.galois_square_multiplicity
#check FusionCenter.odd_level_square
#check IsNearIntegralAt.Spectrum.Column.twist_square_swaps
#check IsNearIntegralAt.Spectrum.Column.twist_square_row
#check IsNearIntegralAt.Spectrum.Column.odd_square
#check IsNearIntegralAt.Spectrum.Column.square_indicator
#check IsNearIntegralAt.Spectrum.Column.square_fixed
#check IsNearIntegralAt.Spectrum.Column.selfdual_count
#check IsNearIntegralAt.Spectrum.Column.half_selfdual
#check IsNearIntegralAt.Spectrum.Column.selfdual_mass
#check IsNearIntegralAt.Spectrum.Column.selfdual_lifts_iff
#check IsNearIntegralAt.Spectrum.Column.selfdual_pure_odd
#check IsNearIntegralAt.Spectrum.Column.pure_simple_iff
#check IsNearIntegralAt.selfdual_lift_test
#check IsNearIntegralAt.commutative_of_selfdual_count
