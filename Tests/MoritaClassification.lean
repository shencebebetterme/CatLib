/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 11:54:19 +08:00
-/
import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Main

/-! Regression checks for the He, Liu and Palcoux reader. -/

open CategoryTheory MonoidalCategory CatLib CatLib.MoritaClassification
open scoped goldenRatio TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

-- Nesting of the carriers can fail to give any algebra map.
section
open Actions
example : (∀ i, Model.r16.profile i ≤ Model.r8.profile i) ∧ ¬ Model.r16.CanEmbed .r8 := by
  unfold Model.CanEmbed
  decide +kernel

example {C : Type} [Category.{0} C] [FusionCategory ℂ C] (H : HeckeRules C)
    (h : HeckeCenter C) (A B : Mon C)
    (sa : IsSeparableAlgebraObject A.X) (sb : IsSeparableAlgebraObject B.X)
    (oa : GoldenRatio.HasMultiplicities H.e Model.r16.profile A.X)
    (ob : GoldenRatio.HasMultiplicities H.e Model.r8.profile B.X) : IsEmpty (A ⟶ B) := by
  have no : ¬ Model.r16.CanEmbed .r8 := by unfold Model.CanEmbed; decide
  exact ⟨fun f => no ((h.profile_maps H .r16 .r8 A B sa sb oa ob (by decide)).2.mp ⟨f⟩)⟩

example {C : Type} [Category.{0} C] [FusionCategory ℂ C] (H : HeckeRules C)
    (h : HeckeCenter C) (A B : Mon C)
    (sa : IsSeparableAlgebraObject A.X) (sb : IsSeparableAlgebraObject B.X)
    (oa : GoldenRatio.HasMultiplicities H.e Model.r8'.profile A.X)
    (ob : GoldenRatio.HasMultiplicities H.e Model.r2.profile B.X) : Nat.card (A ⟶ B) = 1 := by
  obtain ⟨sub, iff⟩ := h.profile_maps H .r8' .r2 A B sa sb oa ob (by decide)
  exact Nat.card_eq_one_iff_unique.mpr ⟨sub, iff.mpr (by unfold Model.CanEmbed; decide)⟩

-- A width-six factor has two roots. At width ten none is possible.
example : Model.EightBounds.Allowed 6 2 ∧ ¬ Model.EightBounds.Allowed 10 1 := by
  unfold Model.EightBounds.Allowed
  decide
end

-- The two rank-seven candidates have different representation degrees.
example {v : Fin 29 → ℕ} (h : IsFixed v) (seven : dualRank v = 7) :
    (heckeRank v = 2 ∧ v 2 = 2) ∨ (heckeRank v = 10 ∧ v 2 = 1) := by
  rcases h.dualRank_seven_iff.mp seven with rfl | rfl
  · exact .inr ⟨(rank_table 4).1, rfl⟩
  · exact .inl ⟨(rank_table 0).1, rfl⟩

-- Check both the rank and commutativity of the actual integral ring.
example {D : Type*} [Category* D] [FusionCategory ℂ D]
    {v : Fin 29 → ℕ} (h : IsFixed v) (ten : heckeRank v = 10)
    (blocks : ℂ ⊗[ℤ] GrothendieckRing D ≃ₐ[ℂ] Blocks v) :
    Nat.card (SimpleClass D) = 7 ∧ ∀ a b : GrothendieckRing D, a * b = b * a :=
  h.commutative_seven_of_ten blocks ten

-- Endpoint reversal exchanges, but does not identify, the two rank-eight actions.
example : ¬ Actions.rank8.Isomorphic Actions.rank8.exchange ∧
    Actions.rank8.exchange.Isomorphic Actions.Model.r8'.triple := by
  constructor
  · exact fun h => (by decide : Actions.Model.r8 ≠ .r8')
      ((Actions.Model.r8.isomorphic_iff .r8').mp h)
  · exact Actions.Model.r8.exchange_iso

-- The matrix constraints force the exceptional cap to vanish in the degenerate case.
example {l u : ℂ} : AlgebraX5.Solution l u 0 ↔ l = 0 ∧ u = 0 := by
  simp [AlgebraX5.solution_iff]

-- The table of §9 solves every coordinate of the normalized system.
example : RankTen.Associative (φ : ℂ) (RankTen.solution (φ : ℂ) 1 (Real.sqrt φ)) :=
  (RankTen.theorem9_1_channels _).mpr ⟨_, _, .inl rfl, .inl rfl, rfl⟩

section
open Actions
variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    (e : Fin 24 ≃ SimpleClass C) (unit : e 0 = fusionUnitClass ℂ)
    (sd : ∀ c, ((e (generator c)).rep)ᘁ ≅ (e (generator c)).rep)
    (fusion : ∀ v c j, categoryTable ℂ e v (generator c) j = rank24.N c v j)

include unit sd fusion in
-- The spectral criterion and the Gram classification give the same lift condition.
example : GoldenRatio.HasRankTwoModule C ↔ Model.r2.HasLift e := by
  rw [hecke_rank_two_iff e unit fusion, Model.hasLift_iff e unit sd fusion]

include unit sd fusion in
example (A : Mon C) (sep : IsSeparableAlgebraObject A.X)
    (mult : ∀ i, Module.finrank ℂ ((e i).rep ⟶ A.X) = Model.r10.profile i) :
    Nat.card (SimpleClass (RightModules A.X)) = 10 := by
  have u := eqToIso (congrArg SimpleClass.rep unit) ≪≫ fusionUnitClassRepIso ℂ
  exact Model.rank_of_algebra ℂ e u sd fusion .r10 A sep mult

end

-- The small classes, the two totals and all seven module counts use
-- only the presentations of the source categories.
section
attribute [local instance] endofunctorMonoidalCategory
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8000

example {A : FusionModel.{0,0,0} ℂ} (P : Principal A)
    {B : Type*} [Category* B] [Preadditive B] [Linear ℂ B] [IsIdempotentComplete B]
    {V : Horizontal.Vertex → B} {G : B ⥤ B} [G.Additive] [G.Linear ℂ]
    {g : Connection.Vertical V G Horizontal.edge} {L : A.carrier ⥤ B ⥤ B} [L.LaxMonoidal]
    (J : Horizontal.Corner g (fun i => (P.e i).rep) L)
    (positive : IsPseudoUnitary A.carrier)
    {C : Type} [Category.{0} C] [FusionCategory ℂ C] (H : HeckeRules C) (pu : IsPseudoUnitary C) :
    Nat.card (moritaClass ℂ A.carrier) = 7 ∧
    Nat.card (ModuleClass C) = 11 ∧
    Nat.card (RankFiber C 2) = 2 ∧ Nat.card (RankFiber C 4) = 2 ∧
    Nat.card (RankFiber C 8) = 2 ∧ Nat.card (RankFiber C 10) = 1 ∧
    Nat.card (RankFiber C 12) = 1 ∧ Nat.card (RankFiber C 16) = 2 ∧
    Nat.card (RankFiber C 24) = 1 ∧ HaveEquivalentCenters ℂ A.carrier C := by
  obtain ⟨c,_,seven,_⟩ := theorem1_1 P J positive H pu
  exact ⟨seven,c.eleven,c.counts .r2,c.counts .r4,c.counts .r8,c.counts .r10,c.counts .r12,
    c.counts .r16,c.counts .r24,(theorem1_2 P J positive H pu).2.1⟩

end

#print axioms theorem1_1
#print axioms theorem1_2
#print axioms Principal.equivalent
#print axioms Principal.recognize_even
#print axioms Principal.seven_classes
#print axioms Principal.cells5
#print axioms Horizontal.System.x5
#print axioms InducedRepresentative.odd
#print axioms InducedRepresentative.endpoints
#print axioms HeckeCenter.exchangesRows
#print axioms HeckeCenter.table_exchange
#print axioms HeckeCenter.table_representatives
#print axioms Classification.based_iff
#print axioms HeckeRules.equivalence_of_images
#print axioms Actions.RankTen.categorical_rank
#print axioms Actions.Model.extraction_left
#print axioms Actions.Model.gram_factor
#print axioms IntegralGram.equiv
#print axioms IntegralGram.card

#print axioms GoldenRatio.algebra_of_rank_two
#print axioms GoldenRatio.rank_two_iff
#print axioms hecke_rank_two_iff
#print axioms proposition4_1_algebra
#print axioms inequivalent_of_odd_generator
#print axioms isFixed_of_ST
#print axioms isFixed_iff
#print axioms card_isFixed
#print axioms rank_table
#print axioms dualRank_of_blocks
#print axioms IsFixed.rank_two_iff_noncommutative_seven
#print axioms IsFixed.commutative_seven_of_ten
#print axioms fibonacci_tensor_square
#print axioms IsFibonacciAction.weights_of_braid
#print axioms IsFibonacciAction.weights_of_commute
#print axioms no_twice_golden_of_profile
#print axioms exists_golden_constituent
#print axioms AlgebraX6.unit_output
#print axioms AlgebraX6.trivalent_output
#print axioms AlgebraX6.cap_ne_zero
#print axioms RankSixX6.rank_and_span
#print axioms RankSixX6.hecke_rank_eight
#print axioms Actions.hecke_dimensions
#print axioms Actions.based_automorphism_iff
#print axioms Actions.tensor_symmetry
#print axioms Actions.Exhaustive.profile
#print axioms Actions.theorem6_1
#print axioms Actions.Model.diagonal_iff_action
#print axioms Actions.Model.eq_of_module_equivalence
#print axioms Actions.Model.action_of_algebra
#print axioms Actions.Model.hasLift_iff
#print axioms Actions.hasLift_twelve_iff
#print axioms Actions.hasLift_twelve
#print axioms Actions.hasLift_twenty_four
#print axioms Actions.Model.same_rank_iff
#print axioms Actions.equivalent_of_rank_twelve
#print axioms Actions.rank_twenty_four_iff_regular
#print axioms HeckeRules.actionRow_iff
#print axioms HeckeRules.actionRow_rank
#print axioms HeckeRules.fiber_algebra_iff
#print axioms Actions.Model.algebra_iso_sixteen
#print axioms Actions.Model.equivalent_iff_sixteen
#print axioms Actions.RankTen.root_column
#print axioms HeckeRules.algebra_iso_ten
#print axioms HeckeRules.unique_ten
#print axioms HeckeRules.unique_twelve
#print axioms HeckeRules.unique_sixteen
#print axioms HeckeRules.count_of_algebra
#print axioms HeckeRules.count_regular
#print axioms HeckeRules.count_modules
#print axioms SemisimpleModuleModel.restrictPerm
#print axioms SemisimpleModuleModel.dualClass_restrict
#print axioms SemisimpleModuleModel.range_dualClass
#print axioms SemisimpleModuleModel.finite_moritaClass
#print axioms AreCategoricallyMoritaEquivalent.moritaClass_eq
#print axioms HeckeRules.exchangeFiber
#print axioms HeckeRules.restrict_ne
#print axioms Actions.Model.all_lifts_of_two_four_ten
#print axioms Actions.Model.eight_iff
#print axioms Actions.Model.sixteen_iff
#print axioms HeckeRules.count_large
#print axioms HeckeRules.count_small_of_exchange
#print axioms HeckeRules.dual_sixteen
#print axioms RankTen.Vertices.Cells.equations_iff
#print axioms RankTen.theorem9_1_algebra
#print axioms RankTen.theorem9_1_action
#print axioms RankTen.theorem9_1_exists
#print axioms HeckeCenter.fixed
#print axioms HeckeCenter.rank
#print axioms HeckeCenter.residual
#print axioms HeckeCenter.indicator
#print axioms HeckeCenter.heckeRank_ne_six
#print axioms FusionCenter.PositiveRibbon.sMatrix_map
#print axioms FusionCenter.PositiveRibbon.twist_map
#print axioms MoritaDualEquivalence.overlap
#print axioms FusionCenter.ModuleProjection.mixed_overlap
#print axioms HeckeCenter.exists_transport
#print axioms HeckeCenter.along_rank
#print axioms HeckeCenter.mixed
#print axioms HeckeCenter.no_algebra_six
#print axioms HeckeCenter.ranks
#print axioms HeckeCenter.eq_of_based_iso
#print axioms HeckeCenter.rank_of_based_iso
#print axioms HeckeCenter.rank_of_same_dual
#print axioms HeckeCenter.unique_eight
#print axioms HeckeCenter.count_eight
#print axioms HeckeCenter.count_outside_two_four
#print axioms MixedTwo.Action.dichotomy
#print axioms MixedTwo.Mixed.at_most_two
#print axioms MixedFour.Columns.minimum_iff
#print axioms MixedFour.Columns.opposite
#print axioms DualModuleCategory.reflectModuleEquivalence
#print axioms SemisimpleModuleModel.moritaPreimage
#print axioms Frobenius.Local.regular_square
#print axioms FusionCenter.ActionProjection.action_character
#print axioms FusionCenter.ActionProjection.mixed_character
#print axioms DualModuleCategory.mixed_semisimple
#print axioms DualModuleCategory.mixed_dimension
#print axioms AlgebraX5.Cells.proposition8_1
#print axioms AlgebraX6.Cells.section5_algebra
#print axioms AlgebraX5.rank_six
#print axioms AlgebraX6.rank_six
#print axioms HeckeCenter.exceptional_based
#print axioms HeckeCenter.exceptional_rules
#print axioms HeckeCenter.mixed_exceptional
#print axioms HeckeCenter.mixed_minimum
#print axioms HeckeCenter.two_bound
#print axioms HeckeRules.mixed_four
#print axioms MixedFour.typeI_unique
#print axioms HeckeRules.target_rank_le_six
#print axioms HeckeCenter.proposition8_2
#print axioms InducedUnit.transferBlocks
#print axioms HeckeCenter.commutes_iff_ten
#print axioms HeckeCenter.rank_two_iff_noncommutative_seven
#print axioms HeckeCenter.eight_based
#print axioms HeckeCenter.regular_dims
#print axioms Diagram.ExtensionCenter.no_two
#print axioms Diagram.Involution.coherent
#print axioms Diagram.Crossed.restrict_ne
#print axioms Diagram.Crossed.dual
#print axioms MixedFour.minimum_restrict_iff
#print axioms HeckeCenter.opposite
#print axioms HeckeCenter.theorem8_3
#print axioms HeckeCenter.dual_iff_rank
#print axioms HeckeCenter.eleven
#print axioms HeckeCenter.seven
#print axioms HeckeCenter.table_counts
#print axioms HeckeCenter.dual_bijection
#print axioms HeckeCenter.classification_of_cells
#print axioms HeckeCenter.even_parts
#print axioms ModuleCoinduction.coind
#print axioms ModuleCoinduction.homEquiv
#print axioms ModuleCoinduction.biCoind
#print axioms ModuleCoinduction.biHomEquiv
#print axioms ModuleCoinduction.gramEquiv
#print axioms ModuleCoinduction.gram
#print axioms TwistedHalfBraiding.equivariant_inner
#print axioms SemisimpleModuleModel.Twisted.gram
#print axioms ModuleCoinduction.mixed_gram
#print axioms ModuleCoinduction.left_gram
#print axioms ModuleCoinduction.right_gram
#print axioms HeckeRules.hom_swap_left
#print axioms HeckeRules.hom_swap_right
#print axioms HeckeCenter.joint_exceptional
#print axioms HeckeRules.joint_C_trace
#print axioms HeckeRules.joint_D_trace
#print axioms HeckeRules.joint_mixed_trace
#print axioms TwistedGram.certificate
#print axioms TwistedGram.impossible
#print axioms TwistedGram.obstruction
#print axioms HeckeRules.no_twisted_equivalence
#print axioms HeckeCenter.restrict_ne_joint
#print axioms DualModuleCategory.evaluation_gram
#print axioms DualModuleCategory.paired_ends
#print axioms ModuleInternalHom.regular_of_unit_end
#print axioms DualModuleCategory.of_regular_restriction
#print axioms HeckeCenter.partner_profile
#print axioms HeckeCenter.partner_invertibles
#print axioms HeckeCenter.hecke_rules
#print axioms AlgebraX5.transport
#print axioms HeckeCenter.exceptional_two
#print axioms HeckeCenter.theorem3_1_rules
#print axioms HeckeCenter.positive_hecke_of_cells
#print axioms HeckeCenter.comparison_at_two
#print axioms HeckeCenter.theorem3_1
#print axioms AlgebraX5.Columns.contractions
#print axioms AlgebraX5.Transport.cells
#print axioms AlgebraX6.Columns.contractions
#print axioms AlgebraX6.Transport.cells
#print axioms RankTen.Path.cells
#print axioms RankTen.Path.lift
#print axioms Fibonacci.Chart.pentagon
#print axioms Fibonacci.Split.MatrixData.solve
#print axioms Fibonacci.Split.MatrixData.positive
#print axioms Fibonacci.local_of_square
#print axioms Fibonacci.square
#print axioms Fibonacci.Digon.scalar
#print axioms Fibonacci.digon
#print axioms HeckeRules.only_unit
#print axioms HeckeRules.local_of_positive
#print axioms RankTen.Path.Gauge.left_iso
#print axioms RankTen.Path.Gauge.right_iso
#print axioms RankTen.Path.Gauge.mon_compare
#print axioms RankTen.Path.Gauge.normalize
#print axioms RankTen.Path.Gauge.of_local
#print axioms RankTen.Path.Gauge.presentation
#print axioms HeckeRules.presentation
#print axioms HeckeRules.rank_ten_lift
#print axioms HeckeRules.count_large_positive
#print axioms HeckeRules.rank_ten_unique
#print axioms Principal.rank
#print axioms Principal.odd_rank
#print axioms Principal.dual_seven
#print axioms Principal.column
#print axioms Principal.noncommuting
#print axioms Principal.seven
#print axioms Principal.dim
#print axioms Principal.index
#print axioms Principal.largest
#print axioms Principal.fifth
#print axioms HeckeSpectrum.of_dimensions
#print axioms HeckeSpectrum.entries
#print axioms HeckeSpectrum.toCenter
#print axioms HeckeSpectrum.center_of_pairs
#print axioms Modular.Datum.column1
#print axioms Modular.Datum.column2
#print axioms Modular.Datum.column4
#print axioms HeckeSpectrum.middle
#print axioms Modular.Datum.difference
#print axioms Connection.Crossing.transport_cap
#print axioms Connection.Crossing.transport_tri
#print axioms Principal.labels_table
#print axioms Principal.based
#print axioms Flat.Network.tri_checked
#print axioms Flat.Network.cap_checked
#print axioms Flat.Network.projected
#print axioms Connection.Regular.atRoot
#print axioms Connection.Regular.evRoot
#print axioms Flat.Layout.frame
#print axioms Flat.Layout.root_vector
#print axioms Flat.Layout.right_pair
#print axioms Palcoux.gram_based
#print axioms Palcoux.Data.column
#print axioms Palcoux.second
#print axioms Palcoux.third
#print axioms Palcoux.center_descent
#print axioms Palcoux.Modal.gamma_support
#print axioms Palcoux.Modal.bottom
#print axioms Palcoux.Modal.paired
#print axioms Palcoux.Modal.assemble
#print axioms Palcoux.Modal.labels
#print axioms Palcoux.data
#print axioms Palcoux.modal
#print axioms Palcoux.spectrum
#print axioms Principal.exceptional_center
#print axioms Horizontal.Corner.system
#print axioms Horizontal.System.x6
#print axioms Flat.X5.transport
#print axioms HeckeCenter.theorem1_1_of_cells
#print axioms HeckeCenter.theorem1_2_of_cells
#print axioms Flat.X6.cells
#print axioms Principal.cells6
#print axioms Principal.hecke_dual
#print axioms Principal.unique_hecke
#print axioms Radix.zero
#print axioms Radix.grid
#print axioms AlgebraX5.Quad.pack_inj
#print axioms Flat.Legs.val_eval
#print axioms Flat.Check.sound
#print axioms Flat.Mat.pair.sound
#print axioms Flat.Mat.equals.sound
#print axioms Flat.Mat.inverse.sound
#print axioms Flat.Mat.triple.sound
#print axioms GeneratorInterchange.monoidal
#print axioms HeckeRules.equivalence_of_presentations
#print axioms HeckeRules.equivalence_of_positive
#print axioms HeckeRules.reversing_of_positive
#print axioms HeckeRules.trivial_identity
#print axioms HeckeRules.reversing_involution
#print axioms Diagram.ExtensionData.toCenter
#print axioms FusionCenter.Restriction.quotient_transport
#print axioms FusionCenter.Restriction.averageUnit_scale
#print axioms TwoSummandAlgebra.Splitting.nonempty_iso_of_separable
#print axioms theorem7_1_of_diagonals
#print axioms Diagram.two_cocycles
#print axioms Diagram.rank_bound
#print axioms AlgebraX5.matrix_rank
#print axioms AlgebraX5.solution_iff
#print axioms RankSix.rank_of_algebra
#print axioms RankSix.hecke_rank_four
#print axioms RankTen.theorem9_1_channels
#print axioms RankTen.normalized_orbit
#print axioms RankTen.separable_of_contraction
#print axioms Actions.RankTen.rank_of_algebra
#print axioms six_pivot_gram
#print axioms eighteen_pivot_gram
#print axioms six_support
#print axioms rankFifteen_excluded_of_pivots
#print axioms EighteenPivots.even_rank
#print axioms rank_pairs
#print axioms ranks_of_restriction
#print axioms Row.eq_of_based_iso
#print axioms Row.eq_of_tensor_equivalence
#print axioms Row.card_invertibles
#print axioms propositionA1_commutative
#print axioms propositionA1_rotation
#print axioms propositionA2_iff
#print axioms Traces.trace_coeffs
#print axioms Traces.trace_values
#print axioms Traces.rotation
#print axioms Traces.etale_iff

-- Mixed Grams, maps of algebras and trace classification.
#print axioms Principal.pairingTrace_iff
#print axioms Principal.pairingTrace_values
#print axioms Classification.pairingTrace_iff
#print axioms Classification.pairingTrace_values
#print axioms MixedGram.homActionEquiv
#print axioms MixedGram.hom_columns
#print axioms MixedGram.hom_bound
#print axioms MixedGram.regular_hom_factor
#print axioms MixedGram.regular_iso_factor
#print axioms Actions.Model.unique_iso_large
#print axioms Actions.Model.factor_exists_eight_iff
#print axioms Actions.Model.iso_count_eight
#print axioms Actions.Model.iso_iff_eight
#print axioms HeckeCenter.unique_iso
#print axioms HeckeCenter.profile_maps
#print axioms HeckeCenter.profile_endomorphism
#print axioms IntegralGram.unitColumn_bound
#print axioms IntegralGram.unitColumn_count_of_neighbors
#print axioms IntegralGram.extract_signed
#print axioms IntegralGram.extract_orthonormal
#print axioms IntegralGram.complete_of_residual
#print axioms IntegralGram.equiv_of_divisible
#print axioms IntegralGram.card_of_unit_column
#print axioms MixedGram.mono_of_connected
#print axioms MixedGram.multiplicity_le
#print axioms MixedGram.isoHomEquiv
#print axioms MixedGram.action_eq_of_iso
#print axioms MixedGram.action_columns
#print axioms MixedGram.hom_factor
#print axioms MixedGram.regular_end_iso
#print axioms MixedGram.regular_indexed_hom_factor
#print axioms Actions.Model.pointed_action_of_algebra
#print axioms Actions.Model.EightBounds.classify
#print axioms Actions.Model.root_column_eight_iff
#print axioms Actions.Model.factor_equiv_eight_iff
#print axioms Actions.Model.unique_factor_eight
#print axioms Actions.Model.seven_inequivalent
#print axioms Actions.Model.large_bounds
#print axioms Actions.Model.hom_factor
#print axioms Actions.Model.small_hom_count
#print axioms Actions.Model.two_count
#print axioms Actions.Model.no_ten_four
#print axioms Actions.Model.no_ten_small
#print axioms Actions.Model.width_of_sixteen_eight_root
#print axioms HeckeCenter.width_of_profiles
#print axioms HeckeCenter.eight_width
#print axioms Principal.traceClassification
#print axioms HeckeCenter.trace_dual
#print axioms HeckeCenter.trace_parameters
#print axioms MixedGram.retract_of_multiplicity_le
#print axioms Classification.profile_iff
#print axioms Classification.realize_map_table
#print axioms Classification.summand_without_map
#print axioms Principal.summand_without_map
