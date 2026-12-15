module

public import CatLib.FusionCategory.Center.Morita
public import CatLib.FusionRing.FibonacciAction.Braid
public import papers.MoritaClassification.AlgebraX5
public import papers.MoritaClassification.AlgebraX6
public import papers.MoritaClassification.Braiding
public import papers.MoritaClassification.Counting
public import papers.MoritaClassification.DiagramExtension
public import papers.MoritaClassification.DualRings
public import papers.MoritaClassification.Endpoint
public import papers.MoritaClassification.Exceptional
public import papers.MoritaClassification.LargeRanks
public import papers.MoritaClassification.Restriction
public import papers.MoritaClassification.Table
public import papers.MoritaClassification.MixedFour
public import papers.MoritaClassification.MixedTwo
public import papers.MoritaClassification.FourExistence
public import papers.MoritaClassification.Adjacent.Two
public import papers.MoritaClassification.Classification
public import papers.MoritaClassification.Restriction.EightIdentification
public import papers.MoritaClassification.Restriction.RegularColumns
public import papers.MoritaClassification.Theorems
public import papers.MoritaClassification.DiagramInduction
public import papers.MoritaClassification.Adjacent.DiagramSymmetry
public import papers.MoritaClassification.Adjacent.HomSwap
public import papers.MoritaClassification.Adjacent.JointExceptional
public import papers.MoritaClassification.Adjacent.JointTrace
public import papers.MoritaClassification.Adjacent.MixedTrace
public import papers.MoritaClassification.Adjacent.TwistedBlock
public import papers.MoritaClassification.Adjacent.TwistedFixed
public import papers.MoritaClassification.Adjacent.TwistedGram
public import papers.MoritaClassification.Adjacent.TwistedGramObstruction
public import papers.MoritaClassification.Adjacent.TwistedTrace
public import papers.MoritaClassification.Ten.Existence
public import papers.MoritaClassification.Principal
public import papers.MoritaClassification.Adjacent.Recognition
public import papers.MoritaClassification.PrincipalComparison
public import papers.MoritaClassification.PrincipalSpectrum
public import papers.MoritaClassification.Modular.Sign
public import papers.MoritaClassification.Flat.Matrix
public import papers.MoritaClassification.PrincipalBased
public import papers.MoritaClassification.Flat.Project
public import papers.MoritaClassification.Flat.Trees
public import papers.MoritaClassification.Palcoux.Support
public import papers.MoritaClassification.Palcoux.Descent
public import papers.MoritaClassification.Flat.Frame
public import papers.MoritaClassification.Flat.Coordinates
public import papers.MoritaClassification.Palcoux.Center
public import papers.MoritaClassification.Flat.X5.Cells
public import papers.MoritaClassification.Horizontal.Corner
public import papers.MoritaClassification.Horizontal.X6Lift
public import papers.MoritaClassification.Comparison
public import papers.MoritaClassification.MoritaClass
public import papers.MoritaClassification.MinimumAlgebra
public import papers.MoritaClassification.ModuleRanks
public import papers.MoritaClassification.Obstructions
public import papers.MoritaClassification.Parabolic
public import papers.MoritaClassification.RankSix
public import papers.MoritaClassification.RankSixX6
public import papers.MoritaClassification.RankTen
public import papers.MoritaClassification.TraceValues

/-! # The Morita class of the Fibonacci Hecke category of type A₃

Reader for He, Liu and Palcoux. The principal input consists of the
incidence graph, its elementary connection on a linear category, and
pseudo-unitarity. The Hecke input is a positive realization of the
three generator columns. See `papers/MoritaClassification/README.md`
for the statements and the source conventions.
-/

public section
namespace CatLib.MoritaClassification

/-! ## Main theorems -/

#check Classification
#check TableRepresentatives
#check theorem1_1
#check theorem1_2
#check Principal.equivalent
#check Principal.recognize_even
#check Principal.seven_classes
#check Principal.cells5
#check Horizontal.System.x5
#check InducedRepresentative.odd
#check InducedRepresentative.endpoints
#check HeckeCenter.exchangesRows
#check HeckeCenter.table_exchange
#check HeckeCenter.table_representatives
#check Classification.based_iff

/-! ## §§1–2. Ranks, dimensions, and the rank-two algebra -/

#check ranks_of_restriction
#check Row.eq_of_based_iso
#check Row.eq_of_tensor_equivalence
#check AreCategoricallyMoritaEquivalent.equivalentCenters

#check isFixed_of_ST
#check isFixed_iff
#check card_isFixed
#check rank_table
#check dualRank_of_blocks
#check IsFixed.rank_two_iff_noncommutative_seven
#check GoldenRatio.algebra_of_rank_two
#check hecke_rank_two_iff
#check proposition2_1_rank
#check inequivalent_of_odd_generator

/-! ## §§3–5. The exceptional ring and the algebra on 𝟙 ⊞ X₆ -/

#check IsFixed.exceptionalRank_two_iff
#check no_twice_golden_of_profile
#check exists_golden_constituent
#check fibonacci_tensor_square
#check IsFibonacciAction.weights_of_commute
#check IsFibonacciAction.weights_of_braid
#check proposition4_1_algebra
#check proposition4_1_rank
#check RankSixX6.rank_and_span
#check RankSixX6.hecke_rank_eight
#check AlgebraX6.cap_ne_zero
#check AlgebraX6.unit_output
#check AlgebraX6.trivalent_output

/-! ## §6. The ten triples and their symmetries -/

#check Actions.labels_bijective
#check Actions.reduced
#check Actions.hecke_dimensions
#check Actions.Model.quadratic
#check Actions.Model.braids
#check Actions.Model.connected
#check Actions.Model.square_count
#check Actions.Model.minimum_diagonal
#check Actions.Exhaustive.profile
#check Actions.classify_minimum
#check Actions.theorem6_1
#check Actions.Model.diagonal_iff_action
#check Actions.Model.action_of_algebra
#check Actions.Model.eq_of_module_equivalence
#check Actions.Model.same_rank_iff
#check Actions.Model.exchange_iff
#check module_rank_ne_eighteen
#check Actions.Model.hasLift_iff
#check Actions.hasLift_twelve_iff
#check Actions.hasLift_twelve
#check Actions.hasLift_twenty_four
#check Actions.equivalent_of_rank_twelve
#check Actions.rank_twenty_four_iff_regular
#check HeckeRules.actionRow_iff
#check HeckeRules.actionRow_rank
#check HeckeRules.fiber_algebra_iff
#check Actions.Model.algebra_iso_sixteen
#check Actions.Model.equivalent_iff_sixteen
#check Actions.RankTen.root_column
#check HeckeRules.algebra_iso_ten
#check HeckeRules.unique_ten
#check HeckeRules.unique_twelve
#check HeckeRules.unique_sixteen
#check HeckeRules.count_of_algebra
#check HeckeRules.count_regular
#check HeckeRules.count_modules
#check SemisimpleModuleModel.restrictPerm
#check SemisimpleModuleModel.dualClass_restrict
#check SemisimpleModuleModel.range_dualClass
#check SemisimpleModuleModel.finite_moritaClass
#check AreCategoricallyMoritaEquivalent.moritaClass_eq
#check HeckeRules.exchangeFiber
#check HeckeRules.restrict_ne
#check Actions.Model.all_lifts_of_two_four_ten
#check Actions.Model.eight_iff
#check Actions.Model.sixteen_iff
#check HeckeRules.count_large
#check HeckeRules.count_small_of_exchange
#check HeckeRules.dual_sixteen
#check RankTen.Vertices.Cells.equations_iff
#check RankTen.theorem9_1_algebra
#check RankTen.theorem9_1_action
#check RankTen.theorem9_1_exists
#check HeckeCenter.fixed
#check HeckeCenter.rank
#check HeckeCenter.residual
#check HeckeCenter.indicator
#check HeckeCenter.heckeRank_ne_six
#check FusionCenter.PositiveRibbon.sMatrix_map
#check FusionCenter.PositiveRibbon.twist_map
#check MoritaDualEquivalence.overlap
#check FusionCenter.ModuleProjection.mixed_overlap
#check HeckeCenter.exists_transport
#check HeckeCenter.along_rank
#check HeckeCenter.mixed
#check HeckeCenter.no_algebra_six
#check HeckeCenter.ranks
#check HeckeCenter.eq_of_based_iso
#check HeckeCenter.rank_of_based_iso
#check HeckeCenter.rank_of_same_dual
#check HeckeCenter.unique_eight
#check HeckeCenter.count_eight
#check HeckeCenter.count_outside_two_four
#check MixedTwo.Action.dichotomy
#check MixedTwo.Mixed.at_most_two
#check MixedFour.Columns.minimum_iff
#check MixedFour.Columns.opposite
#check DualModuleCategory.reflectModuleEquivalence
#check SemisimpleModuleModel.moritaPreimage
#check Frobenius.Local.regular_square
#check FusionCenter.ActionProjection.action_character
#check FusionCenter.ActionProjection.mixed_character
#check DualModuleCategory.mixed_semisimple
#check DualModuleCategory.mixed_dimension
#check AlgebraX5.Cells.proposition8_1
#check AlgebraX6.Cells.section5_algebra
#check AlgebraX5.rank_six
#check AlgebraX6.rank_six
#check HeckeCenter.exceptional_based
#check HeckeCenter.exceptional_rules
#check HeckeCenter.mixed_exceptional
#check HeckeCenter.mixed_minimum
#check HeckeCenter.two_bound
#check HeckeRules.mixed_four
#check MixedFour.typeI_unique
#check HeckeRules.target_rank_le_six
#check HeckeCenter.proposition8_2
#check InducedUnit.transferBlocks
#check HeckeCenter.commutes_iff_ten
#check HeckeCenter.rank_two_iff_noncommutative_seven
#check HeckeCenter.eight_based
#check HeckeCenter.regular_dims
#check Diagram.ExtensionCenter.no_two
#check Diagram.Involution.coherent
#check Diagram.Crossed.restrict_ne
#check Diagram.Crossed.dual
#check MixedFour.minimum_restrict_iff
#check HeckeCenter.opposite
#check HeckeCenter.theorem8_3
#check HeckeCenter.dual_iff_rank
#check HeckeCenter.eleven
#check HeckeCenter.seven
#check HeckeCenter.table_counts
#check HeckeCenter.dual_bijection
#check HeckeCenter.classification_of_cells
#check HeckeCenter.even_parts
#check ModuleCoinduction.coind
#check ModuleCoinduction.homEquiv
#check ModuleCoinduction.biCoind
#check ModuleCoinduction.biHomEquiv
#check ModuleCoinduction.gramEquiv
#check ModuleCoinduction.gram
#check TwistedHalfBraiding.equivariant_inner
#check SemisimpleModuleModel.Twisted.gram
#check ModuleCoinduction.mixed_gram
#check ModuleCoinduction.left_gram
#check ModuleCoinduction.right_gram
#check HeckeRules.hom_swap_left
#check HeckeRules.hom_swap_right
#check HeckeCenter.joint_exceptional
#check HeckeRules.joint_C_trace
#check HeckeRules.joint_D_trace
#check HeckeRules.joint_mixed_trace
#check TwistedGram.certificate
#check TwistedGram.impossible
#check TwistedGram.obstruction
#check HeckeRules.no_twisted_equivalence
#check HeckeCenter.restrict_ne_joint
#check DualModuleCategory.evaluation_gram
#check DualModuleCategory.paired_ends
#check ModuleInternalHom.regular_of_unit_end
#check DualModuleCategory.of_regular_restriction
#check HeckeCenter.partner_profile
#check HeckeCenter.partner_invertibles
#check HeckeCenter.hecke_rules
#check HeckeRules.equivalence
#check AlgebraX5.transport
#check HeckeCenter.exceptional_two
#check HeckeCenter.theorem3_1_rules
#check HeckeCenter.positive_hecke_of_cells
#check HeckeCenter.comparison_at_two
#check HeckeCenter.theorem3_1
#check HeckeCenter.morita_of_cells
#check HeckeCenter.theorem1_1_of_data
#check HeckeCenter.theorem1_2_of_data
#check AlgebraX5.Columns.contractions
#check AlgebraX5.Transport.cells
#check AlgebraX6.Columns.contractions
#check AlgebraX6.Transport.cells
#check RankTen.Path.cells
#check RankTen.Path.lift
#check Fibonacci.Chart.pentagon
#check Fibonacci.Split.MatrixData.solve
#check Fibonacci.Split.MatrixData.positive
#check Fibonacci.local_of_square
#check Fibonacci.square
#check Fibonacci.Digon.scalar
#check Fibonacci.digon
#check HeckeRules.only_unit
#check HeckeRules.local_of_positive
#check RankTen.Path.Gauge.left_iso
#check RankTen.Path.Gauge.right_iso
#check RankTen.Path.Gauge.mon_compare
#check RankTen.Path.Gauge.normalize
#check RankTen.Path.Gauge.of_local
#check RankTen.Path.Gauge.presentation
#check HeckeRules.presentation
#check HeckeRules.rank_ten_lift
#check HeckeRules.count_large_positive
#check HeckeRules.rank_ten_unique
#check Principal.rank
#check Principal.odd_rank
#check Principal.dual_seven
#check Principal.column
#check Principal.noncommuting
#check Principal.seven
#check Principal.dim
#check Principal.index
#check Principal.largest
#check Principal.fifth
#check Principal.classification
#check Principal.comparison
#check HeckeSpectrum.of_dimensions
#check HeckeSpectrum.entries
#check HeckeSpectrum.toCenter
#check HeckeSpectrum.center_of_pairs
#check Modular.Datum.column1
#check Modular.Datum.column2
#check Modular.Datum.column4
#check HeckeSpectrum.middle
#check Modular.Datum.difference
#check Principal.classification_of_pairs
#check Principal.comparison_of_pairs
#check Connection.Crossing.transport_cap
#check Connection.Crossing.transport_tri
#check Principal.labels_table
#check Principal.based
#check Flat.Network.tri_checked
#check Flat.Network.cap_checked
#check Flat.Network.projected
#check Connection.Regular.atRoot
#check Connection.Regular.evRoot
#check Flat.Layout.frame
#check Flat.Layout.root_vector
#check Flat.Layout.right_pair
#check Palcoux.gram_based
#check Palcoux.Data.column
#check Palcoux.second
#check Palcoux.third
#check Palcoux.center_descent
#check Palcoux.Modal.gamma_support
#check Palcoux.Modal.bottom
#check Palcoux.Modal.paired
#check Palcoux.Modal.assemble
#check Palcoux.Modal.labels
#check Palcoux.data
#check Palcoux.modal
#check Palcoux.spectrum
#check Principal.exceptional_center
#check Horizontal.Corner.system
#check Horizontal.System.x6
#check Flat.X5.transport
#check HeckeCenter.theorem1_1_of_cells
#check HeckeCenter.theorem1_2_of_cells
#check Flat.X6.cells
#check Principal.cells6
#check Principal.hecke_dual
#check Principal.unique_hecke
#check Radix.zero
#check Radix.grid
#check AlgebraX5.Quad.pack_inj
#check Flat.Legs.val_eval
#check Flat.Check.sound
#check Flat.Mat.pair.sound
#check Flat.Mat.equals.sound
#check Flat.Mat.inverse.sound
#check Flat.Mat.triple.sound
#check HeckeRules.reversing
#check GeneratorInterchange.monoidal
#check HeckeRules.equivalence_of_presentations
#check HeckeRules.equivalence_of_positive
#check HeckeRules.reversing_of_positive
#check HeckeRules.trivial_identity
#check HeckeRules.reversing_involution
#check Diagram.ExtensionData.toCenter
#check FusionCenter.Restriction.quotient_transport
#check FusionCenter.Restriction.averageUnit_scale
#check Actions.based_automorphism_iff
#check Actions.tensor_symmetry

/-! ## §§7–9. Uniqueness, the algebra on 𝟙 ⊞ X₅, and rank ten -/

#check TwoSummandAlgebra.Splitting.nonempty_iso_of_separable
#check theorem7_1_of_diagonals
#check Diagram.two_cocycles
#check Diagram.four_rows
#check Diagram.rank_bound
#check AlgebraX5.matrix_rank
#check AlgebraX5.solution_iff
#check AlgebraX5.nonzero_solution
#check RankSix.rank_of_algebra
#check RankSix.hecke_rank_four
#check RankTen.theorem9_1_channels
#check RankTen.normalized_orbit
#check RankTen.separable_of_contraction
#check Actions.RankTen.rank_of_algebra
#check IsFixed.commutative_seven_of_ten

/-! ## §10. The two rank-fifteen exclusions and the seven profiles -/

#check six_pivot_gram
#check eighteen_pivot_gram
#check six_support
#check rankFifteen_excluded_of_pivots
#check EighteenPivots.exists_golden
#check EighteenPivots.even_rank
#check rank_pairs
#check Row.global_dimension
#check Row.sum_injective
#check Row.card_invertibles

/-! ## Appendix A. The two-summand algebra in the center -/

#check Traces.trace_values
#check Traces.rotation
#check propositionA1_commutative
#check propositionA1_rotation
#check propositionA2_equation
#check propositionA2_etale
#check propositionA2_iff
#check Traces.etale_iff

end CatLib.MoritaClassification
