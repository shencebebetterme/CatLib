/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:42:26 +08:00
-/
import CatLib.FusionCategory.NearIntegral.Adjoint
import CatLib.FusionCategory.NearIntegral.Group
import CatLib.FusionRing.NearIntegral.Ising
import CatLib.FusionCategory.NearIntegral.PointedCommutativity
import CatLib.FusionCategory.NearIntegral.CommutativityCriterion
import CatLib.FusionCategory.NearIntegral.RepeatedRatio
import CatLib.FusionCategory.NearIntegral.RankSeven
import CatLib.FusionCategory.NearIntegral.RepeatedProfile
import CatLib.FusionCategory.NearIntegral.ThreeCycle
import CatLib.FusionCategory.NearIntegral.ExceptionalPair
import CatLib.FusionCategory.NearIntegral.RankEight
import CatLib.FusionCategory.NearIntegral.Translation.Full
import CatLib.FusionCategory.NearIntegral.Translation.Dual
import CatLib.FusionCategory.NearIntegral.Squarefree
import CatLib.FusionCategory.NearIntegral.TraceTest
import CatLib.FusionCategory.NearIntegral.TraceBound
import CatLib.FusionCategory.NearIntegral.Spectrum.Cubic
import CatLib.FusionCategory.NearIntegral.Spectrum.PairBound
import CatLib.FusionCategory.NearIntegral.Odd
import CatLib.FusionCategory.Dimension.Odd.Discriminant
import CatLib.FusionCategory.NearIntegral.CentralRestrictions
import CatLib.FusionCategory.NearIntegral.Spectrum.FourthTest
import CatLib.FusionCategory.NearIntegral.Spectrum.FilteredCoefficient
import CatLib.FusionCategory.NearIntegral.Spectrum.LiftTest
import CatLib.FusionCategory.NearIntegral.Spectrum.SquareLower
import CatLib.FusionCategory.NearIntegral.Spectrum.PureProducts
import CatLib.FusionCategory.NearIntegral.Spectrum.PureBalance
import CatLib.FusionCategory.NearIntegral.Spectrum.SignedInverse
import CatLib.FusionCategory.NearIntegral.Spectrum.OrdinaryProduct
import CatLib.FusionCategory.NearIntegral.Spectrum.TwistMoment
import CatLib.FusionCategory.NearIntegral.Spectrum.Conductor
import CatLib.FusionCategory.NearIntegral.Spectrum.OddIndicator
import CatLib.FusionCategory.NearIntegral.Spectrum.LiftSplitting
import CatLib.FusionCategory.NearIntegral.Spectrum.PureDefect
import CatLib.FusionCategory.NearIntegral.Spectrum.PureTail
import CatLib.FusionCategory.NearIntegral.Spectrum.MissingMass
import CatLib.FusionCategory.NearIntegral.Spectrum.SharedPrimes
import CatLib.FusionCategory.NearIntegral.Spectrum.RowRestriction
import CatLib.FusionCategory.NearIntegral.Spectrum.TwistDivisor
import CatLib.FusionCategory.NearIntegral.Spectrum.MugerIndex
import CatLib.FusionCategory.NearIntegral.Spectrum.LiftConductor
import CatLib.FusionCategory.NearIntegral.NegativeCharacter
import CatLib.FusionCategory.NearIntegral.TannakianCentralizer
import CatLib.FusionCategory.NearIntegral.Spectrum.OddLifts
import CatLib.FusionCategory.NearIntegral.Spectrum.SelfDualLifts

/-! # Near-integral fusion rules and characters -/

open CategoryTheory CatLib

example {I R : Type*} [Fintype I] [Ring R] (B : BasedRingData I R) (hu : B.IsUnital)
    (ρ : I) (h : B.IsNearIntegralAt ρ) :
    ∃ χ : R →+* ℂ, χ (B.basis ρ) ≠ (B.fpDim (B.basis ρ) : ℂ) ∧
      ∀ i, i ≠ ρ → χ (B.basis i) = (B.fpDim (B.basis i) : ℂ) :=
  (B.isNearIntegralAt_iff hu ρ).mp h

example {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ) : IsTensorGenerator ρ.rep :=
  h.generator

-- Section 3.1 and Lemma 3.2.
#print axioms BasedRingData.IsNearIntegralAt.mul_exceptional
#print axioms BasedRingData.IsNearIntegralAt.exceptional_mul
#print axioms BasedRingData.IsNearIntegralAt.integral_left
#print axioms BasedRingData.IsNearIntegralAt.integral_right
#print axioms BasedRingData.IsNearIntegralAt.square_coeff
#print axioms BasedRingData.IsNearIntegralAt.quadratic
#print axioms BasedRingData.IsNearIntegralAt.kappa_lt_mass

-- Proposition 3.3 and Theorem 3.6.
#print axioms BasedRingData.IsNearIntegralAt.negativeCharacter_negative
#print axioms BasedRingData.IsNearIntegralAt.negativeCharacter_ne
#print axioms BasedRingData.IsNearIntegralAt.character_ne_zero_iff
#print axioms BasedRingData.isNearIntegralAt_iff
#print axioms exists_nearIntegralAt_iff
#print axioms isNearIntegralAt_iff_basedRing
#print axioms isNearIntegralAt_iff_character

-- Proposition 3.4 and the representation-indexed correction to Corollary 3.5.
#print axioms BasedRingData.IsNearIntegralAt.regularPart_left
#print axioms BasedRingData.IsNearIntegralAt.regularPart_zero
#print axioms BasedRingData.IsNearIntegralAt.extension
#print axioms BasedRingData.IsNearIntegralAt.exceptional_central
#print axioms BasedRingData.IsNearIntegralAt.nonzero_classification
#print axioms BasedRingData.IsNearIntegralAt.restrict_irreducible
#print axioms BasedRingData.IsNearIntegralAt.restrict_nonPerron
#print axioms BasedRingData.IsNearIntegralAt.codegrees
#print axioms NearIntegral.Ising.inherited_mass

-- Fusion category consequences.
#print axioms IsNearIntegralAt.fusion_natural
#print axioms IsNearIntegralAt.no_other_constituent
#print axioms IsNearIntegralAt.square_multiplicity
#print axioms IsNearIntegralAt.quadratic
#print axioms IsNearIntegralAt.generator

-- Lemma 4.1.
#print axioms NearIntegral.conjugate_of_quadratic
#print axioms IsNearIntegralAt.signed_dimension
#print axioms IsNearIntegralAt.moves_signed_dimension
#print axioms IsNearIntegralAt.signed_quadratic
#print axioms IsNearIntegralAt.conjugate_dimension
#print axioms IsNearIntegralAt.spherical_and_pseudoUnitary_conjugate

-- Lemma 4.8 and Proposition 4.9.
#print axioms IsNearIntegralAt.pivotal_dimension
#print axioms IsNearIntegralAt.transparent_iff_twist
#print axioms IsNearIntegralAt.transparent_iff_drinfeld
#print axioms IsNearIntegralAt.exceptional_transparent_iff
#print axioms IsNearIntegralAt.tannakian_le_center
#print axioms IsNearIntegralAt.center_tannakian

-- Self-crossing traces, symmetry of the complement and Proposition 4.12.
#print axioms FusionCenter.ribbonTrace_self_braiding
#print axioms FusionCenter.channelCrossing_sq
#print axioms FusionCenter.channelCrossing_trace
#print axioms FusionCenter.twist_sq_dimension
#print axioms pow_four_of_mem_gaussian
#print axioms IsNearIntegralAt.monodromy_sign
#print axioms IsNearIntegralAt.twist_sq
#print axioms IsNearIntegralAt.symmetric_complement
#print axioms IsNearIntegralAt.complement_tannakian_iff
#print axioms IsNearIntegralAt.kappa_eq_zero
#print axioms IsNearIntegralAt.ribbon_quadratic
#print axioms IsNearIntegralAt.twist_pow_sixteen
#print axioms IsNearIntegralAt.nontransparent_case
#print axioms IsNearIntegralAt.non_tannakian_case

-- Proposition 4.11.
#print axioms IsNearIntegralAt.exceptional_balancing
#print axioms IsNearIntegralAt.exceptional_entry_nonsymmetric
#print axioms IsNearIntegralAt.twist_relation
#print axioms IsNearIntegralAt.integral_of_central
#print axioms IsNearIntegralAt.trace_integer_cases
#print axioms IsNearIntegralAt.integral_alternatives
#print axioms IsNearIntegralAt.tannakian_case

-- Lemma 4.3 and Proposition 4.10 (intrinsic results and braided equivalence).
#print axioms IsNearIntegralAt.swap_roots
#print axioms IsNearIntegralAt.projector_dimension
#print axioms IsNearIntegralAt.mass_dvd_kappa
#print axioms IsNearIntegralAt.weak_iff_categorical
#print axioms IsNearIntegralAt.central_of_irrational
#print axioms IsNearIntegralAt.irrational_bound
#print axioms IsNearIntegralAt.irrational_parameters
#print axioms IsNearIntegralAt.irrational_rank
#print axioms IsNearIntegralAt.irrational_dimension
#print axioms IsNearIntegralAt.fibonacci_square
#print axioms IsNearIntegralAt.irrational_modular
#print axioms IsNearIntegralAt.fifth_root_twist
#print axioms ChannelComparison.Basis.recognition
#print axioms Fibonacci.Split.MatrixData.hexagon
#print axioms Fibonacci.Split.normal_form
#print axioms Fibonacci.Split.galois_equivalence
#print axioms SlTwo.SU2.adjoint_property
#print axioms SlTwo.SU2.adjoint_iff
#print axioms SlTwo.SU2.even_categoryTable
#print axioms SlTwo.SU2.parameter_at_five
#print axioms SlTwo.SU2.equivalentAtFive_of_fibonacci
#print axioms IsNearIntegralAt.adjoint_of_irrational
#print axioms IsNearIntegralAt.adjoint_of_categorical

-- Proposition 4.13.
#print axioms OddSquarefree.symmetrizable_of_index
#print axioms OddSquarefree.representation_of_symmetrizable
#print axioms IsNearIntegralAt.complement_mass
#print axioms IsNearIntegralAt.group_of_odd_squarefree_index
#print axioms IsNearIntegralAt.group_of_index_three

-- Proposition 4.4 for a pointed complement, without a braiding.
#print axioms IsNearIntegralAt.ordinary_one
#print axioms IsNearIntegralAt.pointed_average
#print axioms IsNearIntegralAt.pointed_character_root
#print axioms IsNearIntegralAt.pointed_row_dimension
#print axioms IsNearIntegralAt.pointed_induction
#print axioms IsNearIntegralAt.ordinary_bound
#print axioms IsNearIntegralAt.pointed_lift
#print axioms IsNearIntegralAt.exceptional_commutes
#print axioms IsNearIntegralAt.pointed_commutes
#print axioms IsNearIntegralAt.commutative_of_pointed_complement

-- Proposition 4.4 and the equality condition in the general case.
#print axioms CatLib.InducedUnit.faithful_transfer
#print axioms CatLib.InducedUnit.commutative_iff_end
#print axioms CatLib.InducedUnit.commutative_iff_multiplicity_free
#print axioms CatLib.InducedUnit.transfer_fixed
#print axioms CatLib.InducedUnit.multiplicity_of_transfer
#print axioms CatLib.IsNearIntegralAt.galois_restriction
#print axioms CatLib.IsNearIntegralAt.pivotal_eigenline
#print axioms CatLib.IsNearIntegralAt.repeated_contains
#print axioms CatLib.IsNearIntegralAt.weighted_count
#print axioms CatLib.IsNearIntegralAt.support_count_le
#print axioms CatLib.IsNearIntegralAt.support_count_eq_iff

-- Restrictions on a possible failure of the unweighted equality in (21)–(25).
#print axioms CatLib.InducedUnit.transfer_conjugate
#print axioms CatLib.InducedUnit.eigenvalue_le
#print axioms CatLib.InducedUnit.transfer_simple_scalar
#print axioms CatLib.InducedUnit.transfer_average
#print axioms CatLib.IsNearIntegralAt.galois_restriction_mass
#print axioms CatLib.IsNearIntegralAt.eigenline_simple
#print axioms CatLib.IsNearIntegralAt.repeated_action
#print axioms CatLib.IsNearIntegralAt.repeated_fixed
#print axioms CatLib.IsNearIntegralAt.repeated_dimension
#print axioms CatLib.IsNearIntegralAt.quotient_integral
#print axioms CatLib.IsNearIntegralAt.repeated_dvd
#print axioms CatLib.IsNearIntegralAt.mass_rank
#print axioms CatLib.IsNearIntegralAt.special_pair
#print axioms CatLib.IsNearIntegralAt.support_norm
#print axioms CatLib.IsNearIntegralAt.repetition_bound
#print axioms CatLib.IsNearIntegralAt.commutative_of_rank_le_six
#print axioms CatLib.IsNearIntegralAt.ordinary_average
#print axioms CatLib.IsNearIntegralAt.repeated_weight
#print axioms CatLib.IsNearIntegralAt.repetition_separates
#print axioms CatLib.IsNearIntegralAt.count_gap
#print axioms CatLib.IsNearIntegralAt.commutative_iff_small_defect

-- Proposition 4.4 through rank seven and the two-exception criterion.
#print axioms CatLib.BasedRingData.basis_central_of_two_exceptions
#print axioms CatLib.BasedRingData.commutative_of_two_exceptions
#print axioms CatLib.IsNearIntegralAt.support_dimension
#print axioms CatLib.IsNearIntegralAt.repetition_seven
#print axioms CatLib.IsNearIntegralAt.noninvertible_count
#print axioms CatLib.IsNearIntegralAt.unit_count
#print axioms CatLib.IsNearIntegralAt.commutative_of_two_noninvertibles
#print axioms CatLib.IsNearIntegralAt.commutative_of_rank_le_seven

-- Ordinary multiplicities in the exceptional block of a repeated constituent.
#print axioms FusionCenter.endFamily_component_zero
#print axioms FusionCenter.endCrossing_block_zero
#print axioms FusionCenter.transfer_block_zero
#print axioms FusionCenter.transfer_block_trace_nonunit
#print axioms InducedUnit.diagonalTrace_mul
#print axioms InducedUnit.diagonalTrace_retract
#print axioms IsNearIntegralAt.cut_transfer
#print axioms IsNearIntegralAt.cut_crossing
#print axioms IsNearIntegralAt.cut_comm
#print axioms IsNearIntegralAt.piece_idem
#print axioms IsNearIntegralAt.piece_trace
#print axioms IsNearIntegralAt.piece_bound
#print axioms IsNearIntegralAt.pieceCrossing
#print axioms IsNearIntegralAt.repeated_piece
#print axioms IsNearIntegralAt.repeated_profile

-- Commutator eigenvalues and the two integral seven-label complements.
#print axioms FusionCenter.Restriction.averageUnit_coefficient
#print axioms InducedUnit.detected
#print axioms InducedUnit.commutator_detected
#print axioms InducedUnit.commutator_average
#print axioms IsNearIntegralAt.commutator_obstruction
#print axioms IsNearIntegralAt.ThreeCycle.orbit
#print axioms IsNearIntegralAt.ThreeCycle.trace_values
#print axioms IsNearIntegralAt.ThreeCycle.eigen
#print axioms IsNearIntegralAt.ThreeCycle.impossible

-- The two exceptional characters and the masses on all other blocks.
#print axioms FusionCenter.Restriction.character_of_line
#print axioms InducedUnit.line_of_vector
#print axioms InducedUnit.line_exists
#print axioms InducedUnit.line_of_transfer
#print axioms InducedUnit.line_of_character
#print axioms InducedUnit.Line.vector
#print axioms InducedUnit.Line.unique
#print axioms InducedUnit.Line.row
#print axioms InducedUnit.Line.constituent
#print axioms InducedUnit.Line.value
#print axioms InducedUnit.integral_of_unique_value
#print axioms InducedUnit.central_scalar
#print axioms InducedUnit.paired_coordinate
#print axioms InducedUnit.trace_by_support
#print axioms InducedUnit.residual_sum
#print axioms InducedUnit.residual_zero
#print axioms InducedUnit.Line.residual
#print axioms IsNearIntegralAt.annihilated_piece
#print axioms IsNearIntegralAt.annihilated_profile
#print axioms IsNearIntegralAt.annihilated_dimension
#print axioms IsNearIntegralAt.annihilated_mass
#print axioms IsNearIntegralAt.exceptional_character
#print axioms IsNearIntegralAt.exceptional_pair

-- Proposition 4.4 through rank eight.
#print axioms IsNearIntegralAt.Eight.pattern
#print axioms IsNearIntegralAt.Eight.Pattern.total
#print axioms IsNearIntegralAt.Eight.Pattern.integers
#print axioms IsNearIntegralAt.Eight.Pattern.average
#print axioms IsNearIntegralAt.Eight.Pattern.profile
#print axioms IsNearIntegralAt.Eight.Sizes.complete
#print axioms IsNearIntegralAt.Eight.dims_complete
#print axioms IsNearIntegralAt.Eight.equal_cases
#print axioms IsNearIntegralAt.Eight.rows_complete
#print axioms IsNearIntegralAt.Eight.profiles_complete
#print axioms IsNearIntegralAt.Eight.survives
#print axioms IsNearIntegralAt.Eight.enumeration
#print axioms IsNearIntegralAt.Eight.Sorted.possibilities_mem
#print axioms IsNearIntegralAt.Eight.Data.trace
#print axioms IsNearIntegralAt.Eight.Data.table
#print axioms IsNearIntegralAt.Eight.Data.candidate
#print axioms IsNearIntegralAt.Eight.count
#print axioms IsNearIntegralAt.Eight.fixed
#print axioms IsNearIntegralAt.Eight.equal_dimensions
#print axioms IsNearIntegralAt.Eight.distinct
#print axioms IsNearIntegralAt.Eight.ordered
#print axioms IsNearIntegralAt.commutative_of_rank_le_eight

-- Translation on the exceptional sector in arbitrary rank.
#print axioms FusionCenter.transfer_family
#print axioms IsNearIntegralAt.fixed_projection
#print axioms IsNearIntegralAt.fixed_mass
#print axioms IsNearIntegralAt.fixed_vanishing
#print axioms IsNearIntegralAt.intertwines_family
#print axioms IsNearIntegralAt.wrapAt_whisker
#print axioms IsNearIntegralAt.intertwines_transfer
#print axioms IsNearIntegralAt.intertwiner_zero
#print axioms IsNearIntegralAt.factors
#print axioms IsNearIntegralAt.Compatible.mate
#print axioms IsNearIntegralAt.translation_full
#print axioms IsNearIntegralAt.Compatible.of_hom
#print axioms IsNearIntegralAt.faithful_translation
#print axioms IsNearIntegralAt.translation_iff

-- Self-duality at the one-simple bimodule.
#print axioms BimoduleCategory.self_dual
#print axioms FiniteSemisimpleBimoduleCategory.dual_of_single
#print axioms IsNearIntegralAt.stable_left
#print axioms IsNearIntegralAt.stable_right
#print axioms IsNearIntegralAt.semisimple_sector
#print axioms IsNearIntegralAt.sector_exact
#print axioms IsNearIntegralAt.sector
#print axioms IsNearIntegralAt.compatible_app
#print axioms IsNearIntegralAt.point_ext
#print axioms IsNearIntegralAt.sector_fullyFaithful
#print axioms IsNearIntegralAt.sector_equivalence

-- Proposition 4.4 under squarefree arithmetic in arbitrary rank.
#print axioms IsNearIntegralAt.Spectrum.dvd_cast
#print axioms IsNearIntegralAt.Spectrum.dvd_squarefree
#print axioms IsNearIntegralAt.Spectrum.trace_ratio
#print axioms IsNearIntegralAt.Spectrum.ratio_dvd
#print axioms IsNearIntegralAt.Spectrum.ratio_extreme
#print axioms IsNearIntegralAt.Spectrum.exists_column
#print axioms IsNearIntegralAt.Spectrum.Column.dim_eq
#print axioms IsNearIntegralAt.Spectrum.Column.nz
#print axioms IsNearIntegralAt.Spectrum.Column.square
#print axioms IsNearIntegralAt.Spectrum.Column.integral
#print axioms IsNearIntegralAt.Spectrum.Column.signed
#print axioms IsNearIntegralAt.Spectrum.Column.inverse
#print axioms IsNearIntegralAt.Spectrum.Column.twice
#print axioms IsNearIntegralAt.Spectrum.Column.integral_inv
#print axioms IsNearIntegralAt.Spectrum.Column.ordinary_nonneg
#print axioms IsNearIntegralAt.Spectrum.Column.independent
#print axioms IsNearIntegralAt.Spectrum.Column.move
#print axioms IsNearIntegralAt.Spectrum.Column.decomp
#print axioms IsNearIntegralAt.Spectrum.Column.decomp_move
#print axioms IsNearIntegralAt.Spectrum.Column.pair_of_pos
#print axioms IsNearIntegralAt.Spectrum.Column.extreme
#print axioms IsNearIntegralAt.Spectrum.Column.unit
#print axioms IsNearIntegralAt.Spectrum.Column.nontrivial
#print axioms IsNearIntegralAt.Spectrum.Column.moment
#print axioms IsNearIntegralAt.Spectrum.Column.weight_eq
#print axioms IsNearIntegralAt.Spectrum.Column.pure
#print axioms IsNearIntegralAt.Spectrum.Column.factor
#print axioms IsNearIntegralAt.Spectrum.Column.mass
#print axioms IsNearIntegralAt.Spectrum.ordinary_line
#print axioms IsNearIntegralAt.Spectrum.ordinary_hom
#print axioms IsNearIntegralAt.Spectrum.ordinary_support
#print axioms IsNearIntegralAt.central_lifts_of_squarefree
#print axioms IsNearIntegralAt.commutative_of_squarefree

-- Intermediate eigenvalues and a finite test in arbitrary rank.
#print axioms FusionCenter.integral_moment
#print axioms FusionCenter.traceFilter
#print axioms FusionCenter.filtered_moment
#print axioms IsNearIntegralAt.Spectrum.candidates
#print axioms IsNearIntegralAt.Spectrum.candidate_of_trace
#print axioms IsNearIntegralAt.Spectrum.intermediate
#print axioms IsNearIntegralAt.Spectrum.Column.pair_term
#print axioms IsNearIntegralAt.Spectrum.Column.outer_value
#print axioms IsNearIntegralAt.Spectrum.Column.roots
#print axioms IsNearIntegralAt.Spectrum.Column.ordinary_eval
#print axioms IsNearIntegralAt.Spectrum.Column.reverse_eval
#print axioms IsNearIntegralAt.Spectrum.Column.filter_zero
#print axioms IsNearIntegralAt.Spectrum.Column.filtered_term
#print axioms IsNearIntegralAt.Spectrum.Column.filtered_mass
#print axioms IsNearIntegralAt.central_lifts_of_dvd
#print axioms IsNearIntegralAt.commutative_of_central_lifts
#print axioms IsNearIntegralAt.Spectrum.traceTest
#print axioms IsNearIntegralAt.Spectrum.examples
#print axioms IsNearIntegralAt.central_lifts_of_traceTest
#print axioms IsNearIntegralAt.commutative_of_traceTest

-- Central subrings and the square of a repeated multiplicity.
#print axioms InducedUnit.TransferRestriction.restrict
#print axioms InducedUnit.TransferRestriction.basis
#print axioms InducedUnit.TransferRestriction.right_mem
#print axioms InducedUnit.TransferRestriction.mul_basis
#print axioms InducedUnit.TransferRestriction.mul
#print axioms InducedUnit.TransferRestriction.trace
#print axioms InducedUnit.TransferRestriction.Central
#print axioms InducedUnit.TransferRestriction.commute_basis
#print axioms InducedUnit.TransferRestriction.commute
#print axioms InducedUnit.TransferRestriction.mask
#print axioms InducedUnit.TransferRestriction.inc
#print axioms InducedUnit.TransferRestriction.proj
#print axioms InducedUnit.TransferRestriction.idem
#print axioms InducedUnit.TransferRestriction.block
#print axioms InducedUnit.TransferRestriction.restrict_basis
#print axioms InducedUnit.TransferRestriction.compressed
#print axioms InducedUnit.TransferRestriction.scalar_action
#print axioms InducedUnit.TransferRestriction.coeff
#print axioms InducedUnit.TransferRestriction.compress
#print axioms InducedUnit.TransferRestriction.block_scalar
#print axioms InducedUnit.TransferRestriction.diagonal
#print axioms InducedUnit.TransferRestriction.full_idem
#print axioms InducedUnit.TransferRestriction.full_trace
#print axioms InducedUnit.TransferRestriction.slice_trace
#print axioms InducedUnit.TransferRestriction.full_right
#print axioms InducedUnit.TransferRestriction.full_left
#print axioms InducedUnit.TransferRestriction.slice_square
#print axioms InducedUnit.TransferRestriction.square_zero
#print axioms InducedUnit.TransferRestriction.nonneg
#print axioms InducedUnit.TransferRestriction.compare
#print axioms InducedUnit.TransferRestriction.below
#print axioms InducedUnit.TransferRestriction.restriction_trace
#print axioms InducedUnit.TransferRestriction.index
#print axioms IsNearIntegralAt.positive_embedding
#print axioms IsNearIntegralAt.submass
#print axioms IsNearIntegralAt.central_index
#print axioms IsNearIntegralAt.lifted_subring
#print axioms IsNearIntegralAt.vacuum_sq_le_gcd
#print axioms IsNearIntegralAt.commutative_of_small_gcd
#print axioms IsNearIntegralAt.Spectrum.traceBound
#print axioms IsNearIntegralAt.Spectrum.small_bounds
#print axioms IsNearIntegralAt.repeated_trace_bound
#print axioms IsNearIntegralAt.commutative_of_trace_bound
#print axioms IsNearIntegralAt.commutative_of_squarefree_bound

-- The complete cubic moment and the overlap with induction.
#print axioms IsNearIntegralAt.Spectrum.Column.traceValue
#print axioms IsNearIntegralAt.Spectrum.Column.trace_eq
#print axioms IsNearIntegralAt.Spectrum.Column.dimension_sum
#print axioms IsNearIntegralAt.Spectrum.Column.cubic_term
#print axioms IsNearIntegralAt.Spectrum.Column.exact_moment
#print axioms IsNearIntegralAt.Spectrum.Column.self_dual
#print axioms IsNearIntegralAt.Spectrum.Column.vacuum_one
#print axioms IsNearIntegralAt.Spectrum.Column.masses
#print axioms IsNearIntegralAt.Spectrum.Column.positive
#print axioms IsNearIntegralAt.Spectrum.Column.gram_identity
#print axioms IsNearIntegralAt.Spectrum.Column.residual
#print axioms IsNearIntegralAt.Spectrum.Column.upper
#print axioms IsNearIntegralAt.Spectrum.Column.minimal

-- Using both columns to bound the intermediate trace.
#print axioms IsNearIntegralAt.Spectrum.Column.trace_nonneg
#print axioms IsNearIntegralAt.Spectrum.Column.contribution
#print axioms IsNearIntegralAt.Spectrum.boundedCandidates
#print axioms IsNearIntegralAt.Spectrum.bound_trace
#print axioms IsNearIntegralAt.Spectrum.Column.pair_bound
#print axioms IsNearIntegralAt.Spectrum.Column.bounded
#print axioms IsNearIntegralAt.Spectrum.reduced_bounds

-- Odd integral dimension, dual pairs and the ordinary subcategory.
#print axioms OddDimension.Data.indicator_zero
#print axioms OddDimension.Data.nonselfdual
#print axioms OddDimension.Data.odd_simple
#print axioms OddDimension.Data.mass_rank
#print axioms OddDimension.Data.divides
#print axioms OddDimension.Data.paired_mass
#print axioms OddDimension.Data.paired_rank
#print axioms OddDimension.Data.repeated
#print axioms OddDimension.Data.commutative
#print axioms OddDimension.data
#print axioms OddDimension.odd_dimensions
#print axioms OddDimension.rank
#print axioms OddDimension.commutative
#print axioms IsNearIntegralAt.complement_size
#print axioms IsNearIntegralAt.commutative_of_complement
#print axioms IsNearIntegralAt.odd_rank
#print axioms IsNearIntegralAt.commutative_of_odd

-- Restricted Hopf rows and the discriminant of a dual pair in any rank.
#print axioms QuadraticOrbit.common
#print axioms QuadraticOrbit.integral_gap
#print axioms QuadraticOrbit.discriminant
#print axioms OddDimension.Data.row_unit
#print axioms OddDimension.Data.row_dual
#print axioms OddDimension.Data.dual_row
#print axioms OddDimension.Data.row_restrict
#print axioms OddDimension.Data.row_product
#print axioms OddDimension.Data.entry
#print axioms OddDimension.Data.row_galois
#print axioms OddDimension.Data.row_integral
#print axioms OddDimension.Data.row_norm
#print axioms OddDimension.Data.gap_sum
#print axioms OddDimension.Data.discriminant_divisor
#print axioms OddDimension.Data.codegree_divisor

-- Dominant restrictions, braidings and the centralizer of the Galois unit.
#print axioms ClosedSimpleClasses.mem_centralizer_galois_iff
#print axioms ClosedSimpleClasses.mem_iff_centralizes_galois
#print axioms ClosedSimpleClasses.centralizer_generated_galois
#print axioms FusionCenter.fullOn_of_dominant_family
#print axioms FusionCenter.dominant_bound
#print axioms FusionCenter.centralizer_product
#print axioms FusionCenter.fullOn_of_dominant_centralizer
#print axioms FusionCenter.section_of_dominant_pair
#print axioms IsNearIntegralAt.dominant_of_exceptional
#print axioms IsNearIntegralAt.braiding_of_centralizes
#print axioms IsNearIntegralAt.braiding_of_scalar
#print axioms IsNearIntegralAt.braiding_of_simple_product
#print axioms IsNearIntegralAt.full_iff_centralizer_dominant
#print axioms IsNearIntegralAt.commutative_of_scalar
#print axioms IsNearIntegralAt.Spectrum.Column.preimage
#print axioms IsNearIntegralAt.Spectrum.Column.fixed
#print axioms IsNearIntegralAt.Spectrum.Column.galois_row
#print axioms IsNearIntegralAt.Spectrum.Column.centralizes_iff
#print axioms IsNearIntegralAt.Spectrum.Column.generated
#print axioms IsNearIntegralAt.Spectrum.Column.generates
#print axioms IsNearIntegralAt.Spectrum.Column.dominant_of_occurs
#print axioms IsNearIntegralAt.Spectrum.Column.dominant_of_not_le
#print axioms IsNearIntegralAt.Spectrum.Column.centralizer_dominant
#print axioms IsNearIntegralAt.Spectrum.Column.full_lifts
#print axioms IsNearIntegralAt.Spectrum.Column.dominant_centralizer_of_missing
#print axioms IsNearIntegralAt.Spectrum.Column.full_of_missing
#print axioms IsNearIntegralAt.Spectrum.Column.section_of_missing
#print axioms IsNearIntegralAt.Spectrum.Column.subcategory_alternative
#print axioms IsNearIntegralAt.Spectrum.Column.dominant_iff
#print axioms IsNearIntegralAt.Spectrum.Column.galois_mem_of_vacuum
#print axioms IsNearIntegralAt.Spectrum.Column.full_iff
#print axioms IsNearIntegralAt.Spectrum.Column.dominant_iff_contains

-- Proposition 4.4. The fourth moment, its equality case and a sufficient inequality.
#print axioms FusionCenter.product_norm
#print axioms IsNearIntegralAt.lifted_index
#print axioms IsNearIntegralAt.Spectrum.Column.square_moment
#print axioms IsNearIntegralAt.Spectrum.Column.square_reverse
#print axioms IsNearIntegralAt.Spectrum.Column.square_term
#print axioms IsNearIntegralAt.Spectrum.Column.fourth_moment
#print axioms IsNearIntegralAt.Spectrum.Column.shifted
#print axioms IsNearIntegralAt.Spectrum.Column.trace_range
#print axioms IsNearIntegralAt.Spectrum.Column.fourth_bound
#print axioms IsNearIntegralAt.Spectrum.Column.fourth_upper
#print axioms IsNearIntegralAt.Spectrum.Column.lower_bounds
#print axioms IsNearIntegralAt.Spectrum.Column.fourth_eq_iff
#print axioms IsNearIntegralAt.Spectrum.Column.endpoints_iff
#print axioms IsNearIntegralAt.Spectrum.Column.repeated_fourth
#print axioms IsNearIntegralAt.Spectrum.Column.commutative_of_fourth

-- Proposition 4.4. Multiplicity formulas and divisibility for every centralizer simple.
#print axioms FusionCenter.ribbon_subcategory_sum
#print axioms FusionCenter.traceFilter_realization
#print axioms FusionCenter.filtered_link
#print axioms IsNearIntegralAt.Spectrum.Column.signed_link
#print axioms IsNearIntegralAt.Spectrum.Column.ordinary_link
#print axioms IsNearIntegralAt.Spectrum.Column.paired_link
#print axioms IsNearIntegralAt.Spectrum.Column.square_link
#print axioms IsNearIntegralAt.Spectrum.Column.coefficient_factor
#print axioms IsNearIntegralAt.Spectrum.Column.square_coefficient
#print axioms IsNearIntegralAt.Spectrum.Column.extreme_of_mass
#print axioms IsNearIntegralAt.Spectrum.Column.square_coefficient_iff
#print axioms IsNearIntegralAt.Spectrum.Column.repeated_coefficient
#print axioms IsNearIntegralAt.Spectrum.Column.commutative_of_coefficient
#print axioms IsNearIntegralAt.Spectrum.Column.filtered_coefficient
#print axioms IsNearIntegralAt.Spectrum.Column.repeated_filtered
#print axioms IsNearIntegralAt.Spectrum.Column.commutative_of_filtered

-- Proposition 4.4. Local trace moments and detection of ordinary lifts.
#print axioms IsNearIntegralAt.Spectrum.Column.isolated
#print axioms IsNearIntegralAt.Spectrum.Column.projected
#print axioms IsNearIntegralAt.Spectrum.Column.projected_reverse
#print axioms IsNearIntegralAt.Spectrum.Column.local_moment
#print axioms IsNearIntegralAt.Spectrum.Column.induced
#print axioms IsNearIntegralAt.Spectrum.Column.moved_induced
#print axioms IsNearIntegralAt.Spectrum.Column.total
#print axioms IsNearIntegralAt.Spectrum.Column.regular
#print axioms IsNearIntegralAt.Spectrum.Column.positive_mass
#print axioms IsNearIntegralAt.Spectrum.Column.oriented
#print axioms IsNearIntegralAt.Spectrum.Column.lift_saturates
#print axioms IsNearIntegralAt.Spectrum.Column.missing_iff
#print axioms IsNearIntegralAt.Spectrum.Column.has_lift_iff
#print axioms IsNearIntegralAt.Spectrum.Column.lift_criterion

-- Signed Galois overlap forces pure exceptional summands of the square.
#print axioms IsNearIntegralAt.Spectrum.Column.signed_rows
#print axioms IsNearIntegralAt.Spectrum.Column.square_row
#print axioms IsNearIntegralAt.Spectrum.Column.reverse_square_row
#print axioms IsNearIntegralAt.Spectrum.Column.signed_overlap
#print axioms IsNearIntegralAt.Spectrum.Column.pure_mass
#print axioms IsNearIntegralAt.Spectrum.Column.pure_occurs
#print axioms IsNearIntegralAt.Spectrum.Column.square_lower

-- Exceptional lifts and commutativity for squarefree quadratic discriminant.
#print axioms IsNearIntegralAt.Spectrum.Column.quotient_dvd
#print axioms IsNearIntegralAt.Spectrum.Column.pure_dvd
#print axioms IsNearIntegralAt.Spectrum.Column.mixed_total
#print axioms IsNearIntegralAt.Spectrum.Column.pure_lower
#print axioms IsNearIntegralAt.Spectrum.Column.pure_one
#print axioms IsNearIntegralAt.Spectrum.Column.pure_lift
#print axioms IsNearIntegralAt.Spectrum.Column.pure_product
#print axioms IsNearIntegralAt.Spectrum.Column.reaches_pure
#print axioms IsNearIntegralAt.Spectrum.Column.pure_gram
#print axioms IsNearIntegralAt.Spectrum.Column.vacuum_bound
#print axioms IsNearIntegralAt.Spectrum.Column.commutative_of_pure_one
#print axioms IsNearIntegralAt.Spectrum.Column.many_lifts
#print axioms IsNearIntegralAt.commutative_of_squarefree_discriminant
#print axioms IsNearIntegralAt.exceptional_lifts_of_squarefree_discriminant

-- Exact pure square sum, its equality case and the exceptional lift count.
#print axioms IsNearIntegralAt.Spectrum.Column.ordinary_squares
#print axioms IsNearIntegralAt.Spectrum.Column.pure_balance
#print axioms IsNearIntegralAt.Spectrum.Column.pure_upper
#print axioms IsNearIntegralAt.Spectrum.Column.pure_upper_iff
#print axioms IsNearIntegralAt.Spectrum.Column.pure_exact
#print axioms IsNearIntegralAt.Spectrum.Column.lift_count
#print axioms IsNearIntegralAt.exceptional_lift_count
#print axioms IsNearIntegralAt.exceptional_lift_count_minimal

-- Signed inverse of multiplication by z and pure intermediate constituents.
#print axioms IsNearIntegralAt.Spectrum.Column.product_row
#print axioms IsNearIntegralAt.Spectrum.Column.inverse_row
#print axioms IsNearIntegralAt.Spectrum.Column.signed_inverse
#print axioms IsNearIntegralAt.Spectrum.Column.path_balance
#print axioms IsNearIntegralAt.Spectrum.Column.pure_path
#print axioms IsNearIntegralAt.Spectrum.Column.square_paths

-- Ordinary lifts detected by fusion with the Galois partner of the unit.
#print axioms IsNearIntegralAt.Spectrum.Column.product_dim
#print axioms IsNearIntegralAt.Spectrum.Column.disjoint
#print axioms IsNearIntegralAt.Spectrum.Column.ordinary_row
#print axioms IsNearIntegralAt.Spectrum.Column.ordinary_product
#print axioms IsNearIntegralAt.Spectrum.Column.product_masses
#print axioms IsNearIntegralAt.Spectrum.Column.mixed_support
#print axioms IsNearIntegralAt.Spectrum.Column.simple_product_iff
#print axioms IsNearIntegralAt.Spectrum.Column.partner_iff

-- Proposition 4.4, twist moments of the quadratic rows.
#print axioms IsNearIntegralAt.Spectrum.Column.twist_permutation
#print axioms IsNearIntegralAt.Spectrum.Column.ordinary_twist
#print axioms IsNearIntegralAt.Spectrum.Column.twist_moments
#print axioms IsNearIntegralAt.Spectrum.Column.twist_first
#print axioms IsNearIntegralAt.Spectrum.Column.twist_second
#print axioms IsNearIntegralAt.Spectrum.Column.twist_weight

-- Conductor bounds on the multiplier and the second indicator.
#print axioms CongruenceProjection.unipotent_moment_bound
#print axioms CongruenceProjection.second_moment_bound
#print axioms QuadraticCharacter.radical_conductor
#print axioms CongruenceProjection.CongruenceMatrices.radical_bounds
#print axioms IsNearIntegralAt.Spectrum.Column.radical_square
#print axioms IsNearIntegralAt.Spectrum.Column.radical_row
#print axioms IsNearIntegralAt.Spectrum.Column.conductor_bounds
#print axioms IsNearIntegralAt.Spectrum.Column.multiplier_one
#print axioms IsNearIntegralAt.kappa_of_squarefree_discriminant

-- The ordinary indicator at odd dimension and the squarefree lift count.
#print axioms IsNearIntegralAt.ordinary_indicator_zero
#print axioms IsNearIntegralAt.ordinary_indicator
#print axioms IsNearIntegralAt.exceptional_sign_bound
#print axioms IsNearIntegralAt.exceptional_indicator_one
#print axioms IsNearIntegralAt.exact_lift_count

-- Twist-order constraints and the ribbon splitting of the center.
#print axioms CongruenceProjection.CongruenceMatrices.radical_estimates
#print axioms ClosedSimpleClasses.transparent_twist_sq
#print axioms ClosedSimpleClasses.nondegenerate_of_twist_sq
#print axioms IsNearIntegralAt.Spectrum.Column.conductor_estimates
#print axioms IsNearIntegralAt.Spectrum.Column.balanced_of_coprime_twist
#print axioms IsNearIntegralAt.Spectrum.Column.lifts_nondegenerate
#print axioms IsNearIntegralAt.Spectrum.Column.lifts_squarefree
#print axioms IsNearIntegralAt.nondegenerate_lifts_of_squarefree
#print axioms IsNearIntegralAt.lift_splitting

-- Proposition 4.4, positivity and a bound on missing pure summands.
#print axioms FusionCenter.fusion_shift_posSemidef
#print axioms FusionCenter.difference_bound
#print axioms IsNearIntegralAt.Spectrum.Column.shifted_positive
#print axioms IsNearIntegralAt.Spectrum.Column.shifted_entry
#print axioms IsNearIntegralAt.Spectrum.Column.square_bound
#print axioms IsNearIntegralAt.Spectrum.Column.pure_ne
#print axioms IsNearIntegralAt.Spectrum.Column.pure_residual
#print axioms IsNearIntegralAt.Spectrum.Column.pure_bound
#print axioms IsNearIntegralAt.Spectrum.Column.pure_equality
#print axioms IsNearIntegralAt.Spectrum.Column.equality_mass
#print axioms IsNearIntegralAt.Spectrum.Column.pure_saturation
#print axioms IsNearIntegralAt.Spectrum.Column.vacuum_defect
#print axioms IsNearIntegralAt.Spectrum.Column.commutative_of_defect

-- Proposition 4.4, simultaneous bounds on repeated constituents.
#print axioms IsNearIntegralAt.Spectrum.Column.repeated_mass
#print axioms IsNearIntegralAt.Spectrum.Column.pure_weight
#print axioms IsNearIntegralAt.Spectrum.Column.remaining
#print axioms IsNearIntegralAt.Spectrum.Column.remaining_eq
#print axioms IsNearIntegralAt.Spectrum.Column.remaining_tail
#print axioms IsNearIntegralAt.Spectrum.Column.tail_bound
#print axioms IsNearIntegralAt.Spectrum.Column.product_restriction
#print axioms IsNearIntegralAt.Spectrum.Column.partner_coeff
#print axioms IsNearIntegralAt.Spectrum.Column.strict_weight
#print axioms IsNearIntegralAt.Spectrum.Column.strict_tail
#print axioms IsNearIntegralAt.Spectrum.Column.commutative_of_tail
#print axioms IsNearIntegralAt.Spectrum.Column.commutative_of_nonlift_mass
#print axioms IsNearIntegralAt.commutative_of_small_pure_tail

-- Proposition 4.4, mass outside the ordinary lifts and the cubic bound.
#print axioms IsNearIntegralAt.Spectrum.Column.product_lower
#print axioms IsNearIntegralAt.Spectrum.Column.outside_ratio
#print axioms IsNearIntegralAt.Spectrum.Column.outside_product
#print axioms IsNearIntegralAt.Spectrum.Column.outside_gap
#print axioms IsNearIntegralAt.Spectrum.Column.outside_exists
#print axioms IsNearIntegralAt.Spectrum.Column.weighted_excess
#print axioms IsNearIntegralAt.Spectrum.Column.single_tail
#print axioms IsNearIntegralAt.Spectrum.Column.repeated_tail
#print axioms IsNearIntegralAt.Spectrum.Column.commutative_of_weighted_tail
#print axioms IsNearIntegralAt.Spectrum.Column.nonliftMass
#print axioms IsNearIntegralAt.Spectrum.Column.row_choice
#print axioms IsNearIntegralAt.Spectrum.Column.nonlift_lower
#print axioms IsNearIntegralAt.Spectrum.Column.cube_test
#print axioms IsNearIntegralAt.Spectrum.Column.nonlift_cube
#print axioms IsNearIntegralAt.commutative_of_pure_cube

-- Proposition 4.4 when the common prime divisors occur only once in N.
#print axioms IsNearIntegralAt.Spectrum.Column.dot
#print axioms IsNearIntegralAt.Spectrum.Column.dual_product
#print axioms IsNearIntegralAt.Spectrum.Column.square_matrix
#print axioms IsNearIntegralAt.Spectrum.Column.row_norm
#print axioms IsNearIntegralAt.Spectrum.Column.row_norm_erase
#print axioms IsNearIntegralAt.Spectrum.Column.norm_z
#print axioms IsNearIntegralAt.Spectrum.Column.scaled_coefficient
#print axioms IsNearIntegralAt.Spectrum.Column.pure_estimate
#print axioms IsNearIntegralAt.Spectrum.Column.pure_distance
#print axioms IsNearIntegralAt.Spectrum.Column.commutative_of_row_bounds
#print axioms IsNearIntegralAt.Spectrum.Column.commutative_of_shared
#print axioms IsNearIntegralAt.commutative_of_shared_primes

-- Proposition 4.4, orthogonality and the involution on corrected fusion rows.
#print axioms IsNearIntegralAt.Spectrum.Column.unit_slot
#print axioms IsNearIntegralAt.Spectrum.Column.reduced_dot
#print axioms IsNearIntegralAt.Spectrum.Column.reduced_norm
#print axioms IsNearIntegralAt.Spectrum.Column.orthogonal
#print axioms IsNearIntegralAt.Spectrum.Column.integral_row
#print axioms IsNearIntegralAt.Spectrum.Column.reduced_dimension
#print axioms IsNearIntegralAt.Spectrum.Column.row_twist
#print axioms IsNearIntegralAt.Spectrum.Column.reduced_twist
#print axioms IsNearIntegralAt.Spectrum.Column.row_partner
#print axioms IsNearIntegralAt.Spectrum.Column.corrected_symm
#print axioms IsNearIntegralAt.Spectrum.Column.partner_mem
#print axioms IsNearIntegralAt.Spectrum.Column.partner_exists
#print axioms IsNearIntegralAt.Spectrum.Column.partner_swap
#print axioms IsNearIntegralAt.Spectrum.Column.row_lower
#print axioms IsNearIntegralAt.Spectrum.Column.row_restrict
#print axioms IsNearIntegralAt.Spectrum.Column.reduced_restrict
#print axioms IsNearIntegralAt.Spectrum.Column.partner_restrict
#print axioms IsNearIntegralAt.Spectrum.Column.row_involution
#print axioms IsNearIntegralAt.Spectrum.Column.exceptional_dvd
#print axioms IsNearIntegralAt.Spectrum.Column.squarefree_involution

-- Proposition 4.4, a nontrivial lift via pure denominators and the two twist moments.
#print axioms IsNearIntegralAt.Spectrum.Column.pure_square_divides
#print axioms IsNearIntegralAt.Spectrum.Column.pure_denominator
#print axioms IsNearIntegralAt.Spectrum.Column.pure_index
#print axioms IsNearIntegralAt.Spectrum.Column.twist_difference
#print axioms IsNearIntegralAt.Spectrum.Column.twist_divisor
#print axioms IsNearIntegralAt.Spectrum.Column.trivial_lift_mass
#print axioms IsNearIntegralAt.Spectrum.Column.trivial_lift_centralizer
#print axioms IsNearIntegralAt.Spectrum.Column.nontrivial_lift
#print axioms IsNearIntegralAt.exists_nontrivial_ordinary_lift

-- Proposition 4.4, the nondegenerate ordinary lift subcategory.
#print axioms FusionCenter.higherGaussSum_mul_conj
#print axioms FusionCenter.secondGaussSum_norm
#print axioms FusionCenter.secondGaussSum_divisibility
#print axioms ClosedSimpleClasses.subcategory_codegree
#print axioms ClosedSimpleClasses.secondGauss_subcategory
#print axioms ClosedSimpleClasses.central_pair_twist
#print axioms ClosedSimpleClasses.muger_weighted_sum
#print axioms ClosedSimpleClasses.muger_square_sum
#print axioms IsNearIntegralAt.Spectrum.Column.denominator_distance
#print axioms IsNearIntegralAt.Spectrum.Column.scaled_denominator
#print axioms IsNearIntegralAt.Spectrum.Column.lift_dimension_sum
#print axioms IsNearIntegralAt.Spectrum.Column.product_dimension
#print axioms IsNearIntegralAt.Spectrum.Column.product_coefficients
#print axioms IsNearIntegralAt.Spectrum.Column.centralizer_dimension
#print axioms IsNearIntegralAt.Spectrum.Column.lift_mass_divides
#print axioms IsNearIntegralAt.Spectrum.Column.centralizer_moment
#print axioms IsNearIntegralAt.Spectrum.Column.pure_factor_codegree
#print axioms IsNearIntegralAt.Spectrum.Column.pure_factor_divides
#print axioms IsNearIntegralAt.Spectrum.Column.pure_factor_index
#print axioms IsNearIntegralAt.Spectrum.Column.index_integral
#print axioms IsNearIntegralAt.Spectrum.Column.index_one
#print axioms IsNearIntegralAt.Spectrum.Column.all_lift_mass
#print axioms IsNearIntegralAt.central_lifts_of_nondegenerate
#print axioms IsNearIntegralAt.commutative_of_nondegenerate_lifts

-- Proposition 4.4, the square part of the ordinary dimension.
#print axioms IsNearIntegralAt.nonunit_ordinary_restriction
#print axioms IsNearIntegralAt.Spectrum.Column.fixed_lift_bound
#print axioms IsNearIntegralAt.Spectrum.Column.nonselfdual_lift
#print axioms IsNearIntegralAt.Spectrum.Column.small_conductor_defect
#print axioms IsNearIntegralAt.central_lifts_of_square_part
#print axioms IsNearIntegralAt.commutative_of_square_part

-- Equations (18)–(19) and Lemmas 4.2–4.3 on the negative character line.
#print axioms InducedUnit.Line.dimension
#print axioms InducedUnit.Line.weak_dimension
#print axioms IsNearIntegralAt.negativeCharacter
#print axioms IsNearIntegralAt.negative_ordinary
#print axioms IsNearIntegralAt.negative_exceptional
#print axioms IsNearIntegralAt.negative_codegree
#print axioms IsNearIntegralAt.weak_kappa_lt
#print axioms IsNearIntegralAt.negative_ratio
#print axioms IsNearIntegralAt.negative_dimension
#print axioms IsNearIntegralAt.weak_negative_dimension
#print axioms IsNearIntegralAt.vacuum_exceptional_bound
#print axioms IsNearIntegralAt.negative_restriction
#print axioms IsNearIntegralAt.weak_negative_summand
#print axioms IsNearIntegralAt.irrational_negative_restriction
#print axioms IsNearIntegralAt.negative_restriction_iff
#print axioms IsNearIntegralAt.weak_iff_kappa_lt
#print axioms IsNearIntegralAt.negative_multiplicity

-- Centralizers of ordinary lifts and the weak integrality criterion
#print axioms ClosedSimpleClasses.mem_centralizer_row_iff
#print axioms ClosedSimpleClasses.mem_iff_centralizes_row
#print axioms ClosedSimpleClasses.centralizer_generated_row
#print axioms IsNearIntegralAt.negative_difference
#print axioms IsNearIntegralAt.negative_generator
#print axioms IsNearIntegralAt.ordinary_generator
#print axioms IsNearIntegralAt.weak_iff_ordinary_centralizer
#print axioms IsNearIntegralAt.weak_iff_tannakian_centralizer

-- Odd exceptional multiplicity, exponent and central lifts
#print axioms Codegree.prime_dvd_dimension_multiple
#print axioms IsNearIntegralAt.Spectrum.Column.dimension_norm
#print axioms IsNearIntegralAt.Spectrum.Column.prime_exponent_divides
#print axioms IsNearIntegralAt.Spectrum.Column.odd_level
#print axioms IsNearIntegralAt.Spectrum.Column.second_eq_first_square
#print axioms IsNearIntegralAt.Spectrum.Column.odd_parameter
#print axioms IsNearIntegralAt.odd_multiplicity
#print axioms IsNearIntegralAt.parameter_one_of_odd_squarefree
#print axioms IsNearIntegralAt.central_lifts_of_odd_squarefree
#print axioms IsNearIntegralAt.commutative_of_odd_squarefree

-- Odd twist level and self-dual central simples
#print axioms FusionCenter.twist_row_convolution
#print axioms FusionCenter.secondIndicator_galois_square
#print axioms FusionCenter.galois_square_multiplicity
#print axioms FusionCenter.odd_level_square
#print axioms IsNearIntegralAt.Spectrum.Column.twist_square_swaps
#print axioms IsNearIntegralAt.Spectrum.Column.twist_square_row
#print axioms IsNearIntegralAt.Spectrum.Column.odd_square
#print axioms IsNearIntegralAt.Spectrum.Column.square_indicator
#print axioms IsNearIntegralAt.Spectrum.Column.square_fixed
#print axioms IsNearIntegralAt.Spectrum.Column.selfdual_count
#print axioms IsNearIntegralAt.Spectrum.Column.half_selfdual
#print axioms IsNearIntegralAt.Spectrum.Column.selfdual_mass
#print axioms IsNearIntegralAt.Spectrum.Column.selfdual_lifts_iff
#print axioms IsNearIntegralAt.Spectrum.Column.selfdual_pure_odd
#print axioms IsNearIntegralAt.Spectrum.Column.pure_simple_iff
#print axioms IsNearIntegralAt.selfdual_lift_test
#print axioms IsNearIntegralAt.commutative_of_selfdual_count
