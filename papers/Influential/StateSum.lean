module

public import CatLib.TwoCategory.StateSum

/-! # Higher traces and four-dimensional state sums

The [proof guide](StateSum.md) links these constructions to paper 87.
The categorical sum takes a fixed finite incidence array. Move invariance
and boundary gauge symmetry are proved for scalar pointed models.
-/

open CategoryTheory CatLib CatLib.TwoCategory

/-! ## 109. Duals and the evaluation of closed diagrams -/

#check StateSum.Ambi.cup
#check StateSum.Ambi.cap
#check StateSum.Ambi.sew
#check StateSum.Ambi.exists_return
#check StateSum.Planar.hasAdjoints
#check StateSum.Planar.cyclic_left
#check StateSum.Planar.cyclic_right
#check StateSum.Planar.radical
#check StateSum.Ambi.Comparison.left
#check StateSum.Ambi.comp_left
#check StateSum.Ambi.map_left
#check StateSum.Compatible.rotate
#check StateSum.bend_isEquivalence
#check StateSum.Planar.front_apply
#check StateSum.Planar.radical_front
#check StateSum.Planar.dimension_ne_zero
#check StateSum.Planar.sphere_ne_zero
#check StateSum.Surface.spherical_iff
#check StateSum.Surface.trace_back
#check StateSum.Surface.radical
#check StateSum.Surface.fourClosures_iff
#check StateSum.Surface.cap_iterated
#check StateSum.Surface.evaluate_target
#check StateSum.Surface.cut
#check StateSum.Surface.dim_comp
#check StateSum.Surface.dim_comp_right
#check StateSum.Surface.dim_additive
#check StateSum.Surface.dim_fusion
#check StateSum.deloop_trace_iff
#check StateSum.Skeleton.fourClosures
#check StateSum.Skeleton.closed_iff_cocycle
#check StateSum.Skeleton.Z_eq_network

/-! ## 110. Dagger and C*-bicategories -/

#check TwoCategory.DaggerBicategory.horizontal_dagger
#check TwoCategory.DaggerBicategory.reverse
#check TwoCategory.DaggerBicategory.adjunctionEquiv
#check TwoCategory.DaggerBicategory.adjoints_iff
#check TwoCategory.DaggerBicategory.endUnitary
#check TwoCategory.CStarBicategory.norm_horizontal_le
#check TwoCategory.CStarBicategory.horizontal_double_norm
#check TwoCategory.DaggerPseudofunctor.comp
#check TwoCategory.UnitaryTransformation.comp
#check TwoCategory.UnitaryTransformation.adjoint
#check TwoCategory.deloop_unitary
#check TwoCategory.endUnitaryFusion
#check TwoCategory.Gray.MonoidStructure.braiding_unitary
#check TwoCategory.Gray.IsFusion.unitaryBraidedOmega
#check TwoCategory.Gray.Braided.unitary_iff
#check TwoCategory.Gray.Braided.unitary_deloop
#check CatLib.CStarCategory.mapEndStar
#check CatLib.CStarCategory.norm_map_le
#check CatLib.CStarCategory.norm_map_eq
#check TwoCategory.Unitary.Line.cstarBicategory
#check TwoCategory.Unitary.Line.double
#check TwoCategory.Unitary.Line.embed_dagger
#check TwoCategory.Unitary.Line.tensor_dagger
#check TwoCategory.Unitary.Line.unitaryEquiv
#check TwoCategory.Unitary.Line.simplex_reverse

/-! ## 111. Spherical 2-categories and the Douglas–Reutter sum (paper 87) -/

#check StateSum.TenJ.Simplex.exchange
#check StateSum.TenJ.Simplex.circuit_eq_refl_iff
#check StateSum.TenJ.Simplex.zPos_apply
#check StateSum.TenJ.Simplex.zNeg_apply
#check StateSum.TenJ.Simplex.zPos_rotate
#check StateSum.TenJ.Simplex.form_pos
#check StateSum.TenJ.Simplex.form_neg
#check StateSum.TenJ.module_circuit
#check StateSum.TenJ.module_zPos
#check StateSum.TenJ.module_zNeg
#check StateSum.TenJ.resolve_cup
#check StateSum.TenJ.resolve_flip_cup
#check StateSum.TenJ.productCup_eq_sum
#check StateSum.TenJ.Network.action_apply
#check StateSum.TenJ.Network.value_eq_sum
#check StateSum.TenJ.Tetra.perfect
#check StateSum.TenJ.Tetra.copairing
#check StateSum.TenJ.Network.frontValue_eq_sum
#check StateSum.TenJ.Simplex.form_back
#check StateSum.TenJ.Network.amplitude_eq_sum
#check StateSum.TenJ.Simplex.double_apply
#check StateSum.TenJ.Edge.of_eq_iff
#check StateSum.TenJ.Edge.count_pos
#check StateSum.TenJ.Edge.weight_ne_zero
#check StateSum.TenJ.Edge.weighted_spheres
#check StateSum.TenJ.colorFintype
#check StateSum.TenJ.Geometry.network
#check StateSum.TenJ.Geometry.weight_ne_zero
#check StateSum.TenJ.Geometry.term_eq_zero_iff
#check StateSum.TenJ.Geometry.partition
#check StateSum.TenJ.Geometry.partition_factor
#check StateSum.TenJ.Geometry.partition_expansion
#check StateSum.TenJ.Edge.component_bijective
#check StateSum.TenJ.Edge.count_one
#check StateSum.TenJ.Edge.weight_rank_one
#check StateSum.TenJ.Geometry.partition_unit_dimensions
#check StateSum.TenJ.partition_empty
#check StateSum.TenJ.Double.partition_eq
#check CatLib.CyclicTrace.perfect
#check CatLib.CyclicTrace.copairing_congr
#check StateSum.Incidence.cardinal
#check StateSum.Incidence.pairing
#check StateSum.Incidence.paired
#check StateSum.Incidence.top
#check StateSum.Incidence.ordered
#check StateSum.Incidence.match_wall
#check StateSum.Incidence.pairing_unique
#check StateSum.Incidence.match_face
#check StateSum.Incidence.geometry
#check StateSum.Incidence.slots_count
#check StateSum.Incidence.sphere_counts
#check StateSum.Incidence.evaluate

/-! ## 112. Four-cocycles, bistellar moves and the boundary Gauss law -/

#check StateSum.triangle
#check StateSum.weight
#check StateSum.amplitude
#check StateSum.Z
#check StateSum.normalization
#check StateSum.untwisted
#check StateSum.Patch.expand
#check StateSum.Patch.transport
#check StateSum.Patch.unchanged
#check StateSum.boundary_weight
#check StateSum.local_move
#check StateSum.Patch.transported
#check StateSum.pachner
#check StateSum.Z_perm
#check StateSum.invariant
#check StateSum.stokes
#check StateSum.differential_holonomy
#check StateSum.gauge_stokes
#check StateSum.Z_gauge
#check StateSum.vertex_stokes
#check StateSum.vertex_closed
#check StateSum.pure_gauge
#check StateSum.Order.boundary_change
#check StateSum.Order.Z_reorder
#check StateSum.Z_rename
#check StateSum.Closed.rename
#check StateSum.closed_double
#check StateSum.closed_iff_flux
#check StateSum.Bistellar.flux_eq
#check StateSum.Bistellar.boundary_perm
#check StateSum.Bistellar.closed_iff
#check StateSum.Bistellar.presentation_eq
#check StateSum.Closed.rename_presentation_eq
#check StateSum.Order.flux_reorder
#check StateSum.Order.closed_reorder
#check StateSum.Order.Adjacent.involutive
#check StateSum.Order.closed_reorder_iff
#check StateSum.Presentation.respect
#check StateSum.Presentation.partition
#check StateSum.Presentation.ofClass
#check StateSum.Presentation.ofClass_apply
#check StateSum.Sphere.fields
#check StateSum.Sphere.count
#check StateSum.Sphere.closed
#check StateSum.Sphere.value
#check StateSum.Sphere.ofClass
#check StateSum.regrade
#check StateSum.Z_biequivalence
#check StateSum.Gauss.charge_read
#check StateSum.Gauss.charge_mul
#check StateSum.Gauss.covariance
#check StateSum.Gauss.selection
#check StateSum.Gauss.idempotent
#check StateSum.Gauss.physical
#check StateSum.Gauss.mem_range
#check StateSum.Z_opposite
#check StateSum.norm_Z_le
#check StateSum.Z_line
#check TwoCategory.Unitary.polar_gauge
#check TwoCategory.Unitary.exists_unitary
#check TwoCategory.Unitary.fourthEquiv
#check TwoCategory.Unitary.pentagon_unitary
#check TwoCategory.Unitary.comparison_unitary
#check TwoCategory.Unitary.reflected_coherence

/-! ## 113. Gapped boundaries, folded interfaces and gluing -/

#check StateSum.subgroup_stokes
#check StateSum.sewing
#check StateSum.gluing
#check StateSum.insertion_move
#check StateSum.wave_sum
#check StateSum.interface_expansion
#check StateSum.transparent
#check StateSum.fixed_boundary
#check StateSum.wall_iff
#check StateSum.inflow
#check StateSum.bulk_match
#check StateSum.counterterm_boundary
#check StateSum.wall_cancellation
#check StateSum.subgroup_cancellation
#check StateSum.kernel_on
#check StateSum.defect
#check StateSum.subgroup
#check StateSum.interface_positive
#check StateSum.Boundary.Fills.closed
#check StateSum.Boundary.sewn_phase
#check StateSum.Boundary.gram
#check StateSum.Boundary.positive_of_fills
#check StateSum.Boundary.rank_eq
#check StateSum.Boundary.rank_le
#check StateSum.Transfer.matrix_append
#check StateSum.Transfer.gauge_append
#check StateSum.Transfer.relative_append
#check StateSum.Transfer.relative_move
#check StateSum.Transfer.relative_empty
