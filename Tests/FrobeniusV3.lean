/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:33:39 +08:00
-/
import CatLib.FusionCategory.Frobenius

/-! Type checks for the revised Burciu–Palcoux–Shen statements. -/

open CategoryTheory MonoidalCategory Limits CatLib CatLib.Frobenius
open scoped IndTensor NNReal

example (r : ℕ) (hr : 0 < r) (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] : Nonempty (Hodge.FourForms V r) :=
  Hodge.fourForms_nonempty hr V

example (n : ℕ) : External.OrderedFormsAt 2 ∧ External.OrderedBoundaryAt n 2 :=
  ⟨External.orderedForms_small (by decide) le_rfl,
    External.orderedBoundary_small n (by decide) le_rfl⟩

#print axioms Hodge.fourForms_nonempty
#print axioms Hodge.onEdge_iff
#print axioms Hodge.compatible_iff
#print axioms Hodge.FourForms.edge_pair
#print axioms Hodge.compatible_of_no_fixed_corner
#print axioms Hodge.compatible_iff_simple
#print axioms External.Five.joint
#print axioms Pentagon.realize_between
#print axioms External.Chord.contract
#print axioms External.OrderedFormsAt.five_active
#print axioms External.FiveChamber.joint
#print axioms Hodge.Packets.three_joint
#print axioms Boundary.semisimple_of_joint
#print axioms Hodge.Packets.chart_semisimple
#print axioms External.AffineImage.transfer
#print axioms Hodge.Packets.chart_atom
#print axioms Hodge.Packets.compatible_of_five
#print axioms External.orderedFormsAt_iff_five
#print axioms External.pentagonTests_iff
#print axioms External.boundary_of_pentagons
#print axioms Hodge.edges_of_cuts
#print axioms Hodge.five_of_pentagon
#print axioms Sphere.high_of_pentagon
#print axioms Palcoux.proposition41_of_pentagons
#print axioms External.OrderedFormsAt.rank_two
#print axioms Boundary.single_equation
#print axioms Boundary.strict_family
#print axioms External.Chord.crossing_motion
#print axioms External.Chord.packet_normal
#print axioms External.Chord.packet_detect
#print axioms External.boundary_above_rank
#print axioms External.OrderedFormsAt.rank_three
#print axioms Boundary.chain_rank
#print axioms External.Chord.packet_fixed
#print axioms External.Chord.Extension.long
#print axioms External.Chord.packet_chain
#print axioms External.boundary_chain
#print axioms Boundary.joint_of_simple_subrepresentations
#print axioms External.Chord.relation_support
#print axioms External.Chord.independent_omissions
#print axioms External.Chord.fixed_bound
#print axioms External.boundary_packet_fixed_space
#print axioms External.Chord.packet_covector
#print axioms External.Chord.CyclicFive.transfer
#print axioms External.Chord.CyclicFive.one_way
#print axioms External.Chord.WindowWitness.obstruction
#print axioms External.Chord.largeWindow_of_failure
#print axioms External.Chord.joint_of_thin_window
#print axioms External.Chord.WindowWitness.expand_kernel
#print axioms External.Chord.WindowWitness.fixed_expansion
#print axioms External.Chord.WindowWitness.strict
#print axioms External.boundary_endpoints
#print axioms External.Chord.WindowWitness.kernel_codimension
#print axioms External.Chord.WindowWitness.kernel_sum
#print axioms External.Chord.packet_normal_next
#print axioms External.Chord.packet_detect_next
#print axioms External.Chord.WindowWitness.hit_next
#print axioms External.Chord.WindowWitness.some_four
#print axioms External.Chord.WindowWitness.triple_step
#print axioms External.Chord.WindowWitness.triple_bound
#print axioms External.boundary_triples
#print axioms External.Chord.joint_of_thin_twists
#print axioms External.OrderedFormsAt.rank_four
#print axioms External.Chord.WindowWitness.forced_rank
#print axioms External.Chord.WindowWitness.six_rank
#print axioms External.boundary_below_marks
#print axioms External.Chord.WindowWitness.face_primitive
#print axioms External.Chord.WindowWitness.adjacent_primitive
#print axioms External.Chord.WindowWitness.pair_growth
#print axioms External.Chord.WindowWitness.pair_bound
#print axioms External.boundary_pair_count
#print axioms External.Chord.WindowWitness.grow_by_two
#print axioms External.Chord.WindowWitness.shrink_right
#print axioms External.Chord.WindowWitness.interval_count
#print axioms External.boundary_intervals
#print axioms External.Chord.WindowWitness.opposite_packet
#print axioms External.Chord.WindowWitness.strict_interval_count
#print axioms External.boundary_strict_intervals
#print axioms External.rotate_moving
#print axioms External.Chord.WindowWitness.pull_pattern
#print axioms External.Chord.WindowWitness.six_strict
#print axioms External.boundary_rank_six
#print axioms External.Chord.WindowWitness.short_products
#print axioms External.Chord.insert_packet
#print axioms External.Chord.WindowWitness.band_vector
#print axioms External.Chord.bands_generate
#print axioms External.Chord.WindowWitness.outer_rank
#print axioms External.boundary_bands
#print axioms External.Chord.WindowWitness.front_vector
#print axioms External.Chord.WindowWitness.front_test
#print axioms External.Chord.WindowWitness.front_rank
#print axioms External.Chord.WindowWitness.first_linear
#print axioms External.Chord.WindowWitness.pair_image
#print axioms External.Chord.WindowWitness.double_band
#print axioms External.Chord.WindowWitness.matching
#print axioms External.Chord.WindowWitness.strict_bands
#print axioms External.boundary_double_bands
#print axioms External.Chord.slide_packet
#print axioms External.Chord.WindowWitness.inactive_any
#print axioms External.Chord.WindowWitness.first_distinct
#print axioms External.Chord.WindowWitness.parity_bands
#print axioms External.boundary_parity_bands
#print axioms External.Chord.WindowWitness.short_rank
#print axioms External.Chord.joint_of_short_rank
-- The first odd case beyond the previous bound has seven marks and rank ten.
example {n r : ℕ} {S : Finset ℕ} (hr : 0 < r)
    (ok : S ⊆ Finset.Icc 1 n) (seven : S.card = 7) : External.FaceDetection n r S 10 :=
  External.boundary_parity_bands hr ok (by omega) (by omega)

#print axioms External.Chord.WindowWitness.arc_bound
#print axioms External.Chord.WindowWitness.two_arcs
#print axioms External.Chord.WindowWitness.diagonal_rank
#print axioms External.Chord.joint_of_diagonal
#print axioms External.Chord.WindowWitness.moves_neighbors
#print axioms External.Chord.WindowWitness.products
#print axioms External.Chord.CyclicFive.projected_product
#print axioms External.Chord.joint_of_thin_neighbors
#print axioms External.Chord.WindowWitness.sparse_fans
#print axioms External.Chord.SparseFans.mixed
#print axioms External.Chord.SparseFans.product_rank
#print axioms External.Chord.SparseFans.shared_kernel
#print axioms External.Chord.joint_of_mixed
#print axioms External.OrderedFormsAt.rank_five
#print axioms External.OrderedFormsAt.rank_six
#print axioms External.AffineImage.full_support
#print axioms External.AffineImage.centralizer_trivial
#print axioms External.Chord.detects_packets
#print axioms External.Chord.DetectsPackets.side
#print axioms External.Chord.DetectsPackets.neighbors
#print axioms External.Chord.DetectsPackets.inside
#print axioms External.Chord.neighbors_of_nontrivial
#print axioms External.Chord.boundary_neighbors
#print axioms External.ordered_inputs_iff

example {r : ℕ} (forms : External.OrderedFormsAt r) : External.OrderedBoundaryAt 5 r :=
  forms.boundary_five

example {n r : ℕ} {S : Finset ℕ} (forms : External.OrderedFormsAt r)
    (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card) : External.FaceDetection n r S 2 :=
  forms.rank_two ok size

example {n r : ℕ} {S : Finset ℕ} (forms : External.OrderedFormsAt r)
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card) :
    External.FaceDetection n r S 3 :=
  forms.rank_three hr ok size

example {n r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (hr : 0 < r) (S : Hodge.FourForms V r)
    (ρ : Representation ℂ (Sphere.Ordered r n) V) (p : Hodge.Packets n)
    (ss : Hodge.EdgeSemisimple ρ p) (none : ¬ Hodge.FixedCorner ρ p) :
    Hodge.Compatible S ρ p :=
  Hodge.compatible_of_no_fixed_corner S ρ p hr ss none

#print axioms Sphere.finite_ordered
#print axioms External.orderedForms_iff
#print axioms External.orderedBoundary_iff
#print axioms Boundary.solve_of_small_tests
#print axioms Boundary.joint_of_irreducible
#print axioms External.boundary_small_rank
#print axioms External.orderedBoundaryAt_iff_simple
#print axioms External.boundary_fixed_space
#print axioms External.boundary_of_single_twist
#print axioms External.orderedBoundaryAt_iff_fixed
#print axioms Disk.Intervals.residual_commute
#print axioms External.Chord.commute
#print axioms External.Chord.small_joint
#print axioms External.boundary_rank_le
#print axioms External.boundary_beyond_double
#print axioms External.orderedBoundaryAt_iff_triples

example {n r : ℕ} {S : Finset ℕ} (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n)
    (size : 7 ≤ S.card) : External.FaceDetection n r S 3 :=
  External.boundary_beyond_double hr ok (by omega) size

example {n r : ℕ} {S : Finset ℕ} (ok : S ⊆ Finset.Icc 1 n) (size : 6 ≤ S.card) :
    External.FaceDetection n r S 2 :=
  External.boundary_rank_le ok (by omega) size

example {n r : ℕ} {S : Finset ℕ} (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card) :
    External.FaceDetection n r S 1 := by
  intro B _ d _ b hb
  exact External.boundary_small_rank r ok size B (by omega) b hb

#print axioms External.integralModel_rank_one
#print axioms External.twistData_iff
#print axioms External.esnaultGroechenig_iff
#print axioms External.stableSpan_rank_two
#print axioms Constituent.integral_sandwich
#print axioms Constituent.StableSpan.integral_coordinates
#print axioms External.integralModel_iff_stableSpan
#print axioms External.integralModel_rank_two
#print axioms External.esnaultGroechenig_iff_rank_three
#print axioms Sphere.configuration_iff_rank_three
#print axioms Constituent.translated_character_field
#print axioms Constituent.integralModel_iff_character
#print axioms Constituent.trace_of_connected
#print axioms External.integralModel_iff_interval_traces
#print axioms Sphere.configuration_iff_interval_traces
#print axioms RankOneUpdate.integral
#print axioms RankOneUpdate.integral_update
#print axioms RankOneUpdate.trace_pair_quasi
#print axioms External.integralModel_three_of_reflection_quasi
#print axioms RankOneUpdate.trace_pair
#print axioms External.integralModel_three_of_reflection
#print axioms Sphere.configuration_iff_reduced
#print axioms External.integralModel_rank_three_repeated
#print axioms RankOneUpdate.rigid_triple
#print axioms AffineTriangle.constraint
#print axioms CatLib.Frobenius.Reflection.integral_traces
#print axioms CatLib.Frobenius.Reflection.integral_triangle
#print axioms External.integralModel_three_distinct
#print axioms External.integralModel_three_equal
#print axioms External.integralModel_three_pair
#print axioms External.integralModel_three
#print axioms External.parabolic_iff_traceZero
#print axioms External.integralModel_three_quasi
#print axioms External.rigidIntegrality_three
#print axioms External.esnaultGroechenig_iff_four
#print axioms External.integralModel_rank_three_on_three
#print axioms Sphere.configuration_iff_beyond_triple
#print axioms External.algebraic_character
#print axioms External.configuration_trace_field
#print axioms External.TraceField.finite
#print axioms External.TraceField.outside
#print axioms External.TraceField.integral_of_bounded
#print axioms WordBound.independent
#print axioms WordBound.power_bound
#print axioms WordBound.uniform
#print axioms WordBound.trace_of_short
#print axioms WordBound.trace_of_short_connected
#print axioms RankOneUpdate.rank_one_span
#print axioms RankOneUpdate.trace_cutoff
#print axioms External.integralModel_four_reflections
#print axioms External.Hexagon.auxiliary
#print axioms RankOneUpdate.BadCycle.transverse
#print axioms External.reflection_traces
#print axioms External.integralModel_rank_three_reflections
#print axioms Constituent.normal_degree
#print axioms External.OrderedCover.integral_of_components
#print axioms External.integralModel_of_small_components
#print axioms External.integralModel_of_reducible
#print axioms RankOneUpdate.regular_commute
#print axioms RankOneUpdate.SimpleFive.first
#print axioms External.integralModel_four_nonscalar
#print axioms External.FourStrands.shapes
#print axioms External.Forget.cut_disk
#print axioms External.Forget.factor
#print axioms External.Forget.fixed
#print axioms External.Forget.retract
#print axioms External.Forget.kernel_scalar
#print axioms External.Forget.descend_rigid
#print axioms External.Forget.ascend
#print axioms External.integralModel_four_rank_three
#print axioms RankOneUpdate.Chords.Diagram.not_regular
#print axioms External.reflections_of_nonscalar
#print axioms External.integralModel_rank_three_nonscalar
#print axioms External.finite_image_of_finite_line
#print axioms External.integralModel_of_finite_line
#print axioms External.normal_prime
#print axioms External.Motion.normal
#print axioms External.Motion.adjacent
#print axioms External.Motion.inactive_of_short
#print axioms External.HexagonAction.not_regular
#print axioms External.Motion.diameter
#print axioms External.reflections_of_active
#print axioms External.integralModel_rank_three_active
#print axioms Disk.Mask.cut_disk
#print axioms Disk.Mask.cut_index
#print axioms Disk.Mask.retract
#print axioms External.scalar_projective_center
#print axioms External.Profile.shift
#print axioms External.Profile.factor
#print axioms External.Profile.preserved
#print axioms External.Profile.kernel
#print axioms External.integralModel_active_strands
#print axioms External.integralModel_rank_three
#print axioms External.integralModel_through_three
#print axioms External.rigidIntegrality_through_three
#print axioms External.quasi_finite_determinant
#print axioms External.StrandDescent.Summand.rigid
#print axioms External.Profile.model_of_atoms
#print axioms External.Profile.rigid_atom
#print axioms External.Profile.integralModel_of_active
#print axioms External.integralModel_three_active
#print axioms External.integralModel_four_inactive
#print axioms External.integralModel_four_prime_scalar
#print axioms External.Motion.simpleMotions_of_prime
#print axioms External.Motion.short_chain
#print axioms External.Motion.strand_bound
#print axioms External.Motion.strand_bound_periodic
#print axioms External.Profile.traceCase_of_failure
#print axioms External.Profile.integralModel_of_traceCase
#print axioms RankOneUpdate.cycle_tests
#print axioms RankOneUpdate.PentagonWalk.both
#print axioms External.Hexagon.pentagon_traces
#print axioms External.integralModel_four_diagonals
#print axioms External.integralModel_four_reflections_all
#print axioms External.trace_of_reflection_cycles
#print axioms External.Hexagon.interval_flip
#print axioms External.Hexagon.interval_triples
#print axioms External.trace_three_letters
#print axioms Constituent.integral_of_normal
#print axioms Constituent.stableSpan_of_normal_product
#print axioms External.normal_of_planes
#print axioms External.integralModel_of_motion_tests
#print axioms External.Motion.moving_character
#print axioms External.integralModel_of_fans
#print axioms External.integralModel_of_motions
#print axioms External.integralModel_reflections
#print axioms External.trace_of_fan_reflections
#print axioms External.integralModel_of_fan_tests
#print axioms Constituent.fg_operators
#print axioms Constituent.stableSpan_iff_integralCharacter
#print axioms Constituent.stableSpan_of_product
#print axioms RankOneUpdate.trace_insert
#print axioms RankOneUpdate.trace_of_local_cut
#print axioms RankOneUpdate.trace_of_short_uncut
#print axioms External.Motion.cover_pair
#print axioms External.integralModel_of_remote
#print axioms External.integralModel_one_exception
#print axioms External.moving_character_of_leaves
#print axioms External.integralModel_adjacent_exceptions
#print axioms External.integralModel_two_short
#print axioms External.exceptionalSupport_of_failure
#print axioms External.exceptional_four
#print axioms External.testWords_finite
#print axioms External.integralModel_iff_short
#print axioms External.integralModel_iff_local
#print axioms External.esnaultGroechenig_of_local
#print axioms Sphere.configuration_iff_local

open ColoredBraid External Sphere in
example {I : Type 1} (w : Fin 3 → I)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (stabilizer w) V) (irr : ρ.IsIrreducible)
    (p : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    IntegralModel ρ :=
  integralModel_three_quasi ρ irr p rig

open ColoredBraid External Sphere in
example {I : Type 1} {n : ℕ} (w : Fin n → I)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (stabilizer w) V) (irr : ρ.IsIrreducible)
    (p : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (r : IntervalReflections ρ) (d : Module.finrank ℂ V = 3) : IntegralModel ρ :=
  integralModel_rank_three_reflections ρ irr p r d.le

open ColoredBraid External Sphere in
example {I : Type 1} (w : Fin 4 → I)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (stabilizer w) V) (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ twists (stabilizer w), QuasiUnipotent ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ)))
    (d : Module.finrank ℂ V = 3) : IntegralModel ρ :=
  integralModel_four_rank_three ρ irr q rig d

open ColoredBraid External in
example {I : Type 1} (w : Fin 3 → I) :
    ∃ X : Compactification (stabilizer w), Peripheral w X.neighborhoods ∧ RigidIntegrality X :=
  ⟨twistData w,cyclicTwists_peripheral w,rigidIntegrality_three w⟩

open ColoredBraid External Sphere in
example {I : Type} (w : Fin 3 → I) {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (stabilizer w) V)
    (d : Module.finrank ℂ V = 3) (irr : ρ.IsIrreducible)
    (p : ∀ g ∈ twists (stabilizer w), Periodic ρ g)
    (rig : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    IntegralModel ρ :=
  integralModel_rank_three_on_three ρ d irr p rig

example {G V : Type} [Group G] [Group.FG G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (irr : ρ.IsIrreducible)
    (h : ∀ g, IsIntegral ℤ (LinearMap.trace ℂ V (ρ g))) : External.IntegralModel ρ :=
  (Constituent.integralModel_iff_character ρ irr).mpr h

-- The projective model requires neither rigidity nor a determinant bound here.
example {I : Type 1} {n : ℕ} (w : Fin n → I)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (ColoredBraid.stabilizer w) V) (d : Module.finrank ℂ V = 2)
    (irr : ρ.IsIrreducible)
    (q : ∀ g ∈ Sphere.twists (ColoredBraid.stabilizer w), External.QuasiUnipotent ρ g) :
    External.IntegralModel ρ :=
  External.integralModel_rank_two w ρ d irr q

example {I : Type 1} {n : ℕ} (w : Fin n → I)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (ColoredBraid.stabilizer w) V) (d : Module.finrank ℂ V = 2)
    (p : ∀ g ∈ Sphere.twists (ColoredBraid.stabilizer w), External.Periodic ρ g)
    (g : ColoredBraid.stabilizer w) {x : ℂ} (hx : Module.End.HasEigenvalue (ρ g) x) :
    IsIntegral ℤ x :=
  (External.stableSpan_rank_two w ρ d p).integral g hx

#print axioms Disk.Slots.braid_small
#print axioms Disk.Slots.pure_small_level
#print axioms External.modularThreeBraids_iff
#print axioms Boundary.finite_permutation
#print axioms Boundary.eigen_span
#print axioms Disk.Frame.split
#print axioms Disk.Frame.closed_frame
#print axioms Disk.Slots.splitting_of_pointed_center
#print axioms Disk.Slots.group_theoretical_braid_splitting
#print axioms Disk.Slots.group_theoretical_pure_splitting
#print axioms fpDim_mem_levelField
#print axioms integral_of_quadratic_level
#print axioms global_dvd_level_pow
#print axioms group_theoretical_of_prime_power_level
#print axioms Disk.Slots.pure_integral_prime_power
#print axioms Boundary.of_tensor_square
#print axioms CatLib.ClosedSimpleClasses.nilpotent_of_ambient
#print axioms Disk.Slots.splitting_on_image
#print axioms Disk.Slots.nilpotent_colored_step
#print axioms Disk.Slots.nilpotent_pure_splitting
#print axioms Disk.Slots.nilpotent_braid_splitting
#print axioms Disk.Slots.nilpotent_of_weak_prime_power_level
#print axioms Disk.Slots.pure_weak_prime_power
#print axioms Disk.Slots.pure_weak_odd_prime_power
#print axioms Disk.Slots.pure_through_four
#print axioms External.modularThreeBraids_iff_remaining
#print axioms Disk.Slots.splitting_on_image_arbitrary
#print axioms Disk.Slots.pure_of_center
#print axioms External.pureBraids_iff_modular
#print axioms External.pureBraids_iff_centers
#print axioms Disk.Slots.pure_of_integral_part
#print axioms External.RemainingCenterBraids.integral
#print axioms External.RemainingCenterBraids.weak
#print axioms semisimple_iff_trace_separates
#print axioms ShortSpan.full
#print axioms ShortSpan.semisimple_iff
#print axioms Disk.Slots.triple_words_finite
#print axioms Disk.Slots.three_iff_traces
#print axioms SphericalTriangle.finite_small
#print axioms Disk.Slots.split_small_block
#print axioms Disk.Slots.three_iff_remaining_traces
#print axioms External.pureBraids_iff_remaining_centers
#print axioms External.ModularPureBraids.splitting
#print axioms Palcoux.proposition41_of_modular_pure

-- Only the three-strand case is required. The induction does not use
-- the ordered forms, arithmetic input or modularity.
example (M : Type 1) [Category.{0} M] [BraidedFusionCategory ℂ M]
    [Fintype (SimpleClass M)] (r : RibbonStructure M) (inj : External.NormalizedBoundary)
    (three : Disk.Slots.ThreeSplitting M) : Disk.Slots.PureSplitting M :=
  (Disk.Slots.pure_iff_three M r inj).mpr three

#print axioms Constituent.Detects.fixedLift
#print axioms Disk.Slots.pure_iff_three
#print axioms External.modularPureBraids_iff_three

section
open ColoredBraid.Dilation Hochschild FullFiber BraidCoinvariants BraidCoinvariants.IndAlgebra
attribute [local instance] Abelian.hasFiniteBiproducts tensorLeft_isLeftAdjoint_ind
  tensorRight_isLeftAdjoint_ind
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

-- The bound may depend on n. It works for every class in every such multidegree.
example {I : Type} [Fintype I] {C : Type} [SmallCategory C]
    [FusionCategory ℂ C] [BraidedCategory C] (F : I → C) [HasBiproduct F]
    (p : PivotalStructure C) (nd : IsMugerNondegenerate C) (t : BraidingTwist C)
    (ht : t.θ.hom.app (⨁ F) = 𝟙 (⨁ F)) (hc : FullColors F) (n : ℕ) :
    ∃ b : ℕ, ∀ c : I → ℕ, (∀ i, b ≤ c i) →
      (space (onOrdinaryHomology F p n) c).map (HomologicalComplex.homologyMap
        (Bar.insertion (total (⨁ F)) (indRotation p)) n).hom = space (onHomology F p n) c :=
  proposition31_graded F p nd t ht hc n
end

section
open External ColoredBraid

-- Choose one field and one split form before choosing any of the words.
example (C : Type 1) [Category.{0} C] [BraidedFusionCategory ℂ C]
    (eg : EsnaultGroechenig) (pure : PureBraids) (sec : OrderedForms) (inj : OrderedBoundary) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (M : SplitBraidedForm K C),
      ∀ {I : Type} [Finite I] {n : ℕ} (w : Fin n → I) (A : I → M.B)
        [HasBiproduct A] (S : M.B), FullLattice (multiplicityAction w K A S) := by
  obtain ⟨K,field,M,h,_⟩ := Palcoux.corollary45_of_references.{0} C eg pure sec inj
  exact ⟨K,field,M,h⟩
end

section
open CentralNorm FusionCenter
variable {k : Type} [Field k] [IsAlgClosed k] {D E : Type 1}
    [Category.{0} D] [Category.{0} E] [FusionCategory k D] [FusionCategory k E]
    [BraidedCategory D] {q : PivotalStructure D} {p : PivotalStructure E}
    {w : AbsoluteValue k ℝ≥0} {F : D ⥤ E} [F.Monoidal] [F.Additive] [F.Linear k]
local notation "T" => SourceMark.tags (CentralNorm.dual (k := k) F)

-- Both categories, the valued field and the central functor are parameters.
example (hw : IsNonarchimedean w) (hc : HasSphericalCompleteness w)
    (hr : Function.Surjective w) (hf : PreservesPivot F q p)
    (c : CentralLift (k := k) F) {r : Sizes D} (h : Hypotheses q w r) :
    ∃ s : WordNormBounds ((T).pivot p) (T).Word,
      Estimates (F := F) (p := p) (w := w) r s :=
  proposition61 hw hc hr hf c h
end

#print axioms ColoredBraid.Dilation.proposition31
#print axioms ColoredBraid.Dilation.proposition31_graded
#print axioms TotalDegree.monomialEquiv_mul
#print axioms TotalDegree.invariant_basis
#print axioms Palcoux.proposition42
#print axioms Palcoux.corollary45_of_references

section
variable {M : Type 1} [Category.{0} M] [UnitaryBraidedFusionCategory M]

example : Disk.Slots.PureSplitting M := Disk.Slots.unitary_pure_splitting M

open External in
example (r : RibbonStructure M) (hr : r.IsModular ℂ)
    (eg : EsnaultGroechenig) (sec : OrderedForms) (inj : OrderedBoundary) :
    Palcoux.UniformBraidLattices.{0} M :=
  Palcoux.corollary45_unitary r hr eg sec inj
end

#print axioms Disk.Slots.unitary_pure_splitting
#print axioms Palcoux.proposition41_unitary
#print axioms Palcoux.corollary45_unitary
#print axioms CentralNorm.proposition61
#print axioms CentralNorm.proposition61_of_braided
#print axioms CentralNorm.Estimates.dual_bounds
#print axioms CentralNorm.lemma71
#print axioms CentralNorm.lemma81
#print axioms CentralLift.lemma82
#print axioms RecoupledCenter.lemma82
#print axioms Palcoux.proposition83
#print axioms Palcoux.proposition83_generator
#print axioms LocalBlock.restricted_transport_of_column
#print axioms Palcoux.one_isaacs_of_references

/-! ## Official v3, §§10 and 12 -/

example : VerlindeFundamentals := verlindeFundamentals

example : CyclotomicHouseWellOrdering := cyclotomicHouseWellOrdering

example {s : Set ℝ} (sub : s ⊆ indexValues) :
    s.IsWF ∧ (closure s).Countable ∧ IsNowhereDense (closure s) :=
  corollary12_2 sub

example (n : ℕ) (hn : 3 ≤ n) :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : FusionCategory ℂ C),
      RealizedOverUnit C (4 * Real.cos (Real.pi / n) ^ 2) :=
  theorem12_1_realization n hn

example (n : ℕ) (hn : 3 ≤ n) :
    ∃ (C : Type 1) (_ : Category.{0} C) (_ : FusionCategory ℂ C)
      (_ : Fintype (SimpleClass C)) (X : C), Simple X ∧
        let V := ClosedSimpleClasses.trivial (C := C) ℂ
        Local.fpMass (Local.doubleCoset V V X) / V.fpDim = 4 * Real.cos (Real.pi / n) ^ 2 :=
  Local.corollary10_6_realization n hn

section
variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C]

-- No pivotal, spherical, unitary or geometric hypotheses.
example {A B : C} [MonObj A] [MonObj B] [ComonObj A] [ComonObj B]
    (f : B ⟶ A) [IsMonHom f] [Mono f]
    (a : Module.finrank ℂ (𝟙_ C ⟶ A) = 1) (b : Module.finrank ℂ (𝟙_ C ⟶ B) = 1)
    (ha : IsFrobeniusAlgebraObject A) (hb : IsFrobeniusAlgebraObject B)
    (small : fusionFPDim ℂ A / fusionFPDim ℂ B < 4) :
    ∃ n : ℕ, 3 ≤ n ∧ fusionFPDim ℂ A / fusionFPDim ℂ B = 4 * Real.cos (Real.pi / n) ^ 2 :=
  (theorem12_1 f a b ha hb).resolve_right small.not_ge

variable [Fintype (SimpleClass C)]

example (D E : ClosedSimpleClasses ℂ C) (X : C) [Simple X] :
    IsIntegral ℤ (Local.fpMass (Local.doubleCoset D E X) / E.fpDim) :=
  (Local.corollary10_6_fp D E X E (.inr rfl)).1

example (E : ClosedSimpleClasses ℂ C) (h : 4 < E.fpIndex) (k : E.fpIndex < 5) :
    E.fpIndex = 3 + Real.sqrt 3 := by
  have ne : E ≠ ⊤ := fun e => by linarith [E.fpIndex_eq_one_iff.mpr e]
  exact IndexDivisors.exceptional (Local.fpIndex_sub_one_mem E ne).1 h k (Local.fpIndex_isDNumber E)
end

-- The categorical statement must work for either denominator, without an induction input.
example {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (D E H : ClosedSimpleClasses ℂ C) (h : H = D ∨ H = E) (X : C) [Simple X] :
    IsIntegral ℤ (Local.categoricalMass (Local.doubleCoset D E X) / H.categoricalDim) :=
  (Local.corollary10_6 D E X H h).1

-- Construct the functor from an arbitrary module action and generator.
set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxSize 4096 in
example {C M : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [Category.{0} M] [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M ℂ] [Fintype (SimpleClass M)]
    (E : ClosedSimpleClasses ℂ C)
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (ss : ∀ m : M, IsFiniteSemisimple m) (J : M) [Simple J] :
    ∃ R : Linking.Induction E (TwoCategory.ModCat.of ℂ C M ss) J
        (ModuleInternalHom.fusionObject (C := C) ℂ J J),
      Simple R.G ∧ R.link.tgt.componentMass E J / E.categoricalDim = R.factor ∧
      R.factor ≠ 0 ∧ IsIntegral ℤ R.factor := by
  obtain ⟨R,s,h,nz,int,_⟩ := Local.proposition10_3 E irr ss J
  exact ⟨R,s,h,nz,int⟩

#print axioms Local.proposition10_3
#print axioms Linking.Induction.equation10_6
#print axioms Linking.Induction.equation10_6_integral
#print axioms Linking.Induction.restriction_equivalence
#print axioms Linking.Induction.corollary10_4
#print axioms Local.corollary10_6
#print axioms Local.categoricalContribution_factor
#print axioms Local.categoricalIndex_eq_component_sum
#print axioms Local.corollary10_4
#print axioms Local.corollary10_4_sum
#print axioms Local.component_count_bound
#print axioms Local.fpIndex_eq_count_iff
#print axioms Local.corollary10_6_fp
#print axioms verlindeFundamentals
#print axioms Local.corollary10_6_realization
#print axioms Local.corollary10_7_mass
#print axioms Local.corollary10_7_simple
#print axioms Local.corollary10_7_simple_of_references
#print axioms Local.corollary10_7_intersection
#print axioms Local.corollary10_7_dNumber
#print axioms LocalBlock.small_end
#print axioms Linking.proposition10_8
#print axioms Local.proposition10_8
#print axioms Local.proposition10_8_doubleCoset
#print axioms Local.corollary10_9_categorical
#print axioms Local.corollary10_9_fp
#print axioms Local.corollary10_9_fp_iff
#print axioms RestrictionIndex.spectrum
#print axioms theorem12_1
#print axioms realizedOverUnit_of_simple
#print axioms theorem12_1_realization
#print axioms frobenius_index_mem
#print axioms normalizedMass_sum_mem
#print axioms CyclotomicMean.bounded_length
#print axioms cyclotomicHouseWellOrdering
#print axioms indexValues_isWF
#print axioms corollary12_2
