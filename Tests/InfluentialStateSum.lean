/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:28:35 +08:00
-/
import papers.P2012_Barrett_Meusburger_Schaumann_GrayCategoriesWithDuals.Main
import papers.P20210525_ChenEtAl_QSystemCompletion.Main
import papers.P1998_Mackaay_Spherical2Categories.Main
import papers.P2014_Wan_Wang_He_TwistedGaugeTheory.Main
import papers.P2018_WangEtAl_GappedBoundaryTheory.Main
import CatLib.TwoCategory.Pointed.Binary
import Mathlib.GroupTheory.Perm.Finite

/-! Independent calculations with the four-dimensional state sum. -/

noncomputable section
open CategoryTheory CatLib CatLib.TwoCategory
namespace StateSumTests
open StateSum Pointed.Pentagon
open scoped Classical

/-- Double a one-, two- or three-facet ball along its boundary. -/
def doubled (S : Finset (Fin 6)) := cluster id true S ++ cluster id false S

/-- With the first copy held fixed, a single Pachner move on the
second copy gives the boundary of the 5-simplex. -/
theorem complete (S : Finset (Fin 6)) (h : S.Nonempty) (small : S.card ≤ 3) :
    Bistellar (doubled S) sphere := by
  have large : 3 ≤ Sᶜ.card := by rw [Finset.card_compl]; simp; omega
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < Sᶜ.card by omega)
  let D := cluster (id : Fin 6 → Fin 6) true S
  have same : Fits D id (cluster id false S) := by
    rintro x y ⟨c,hc,i,j,rfl,rfl⟩ _ _
    obtain ⟨l,hl,rfl⟩ := mem_cluster.mp hc
    exact ⟨_,facet_mem hl,i,j,rfl,rfl⟩
  have comp : Fits D id (cluster id true Sᶜ) := by
    intro x y _ _ _
    have e : ({x,y} : Finset (Fin 6)).card < Sᶜ.card :=
      lt_of_le_of_lt Finset.card_le_two (by omega)
    obtain ⟨i,hi,u⟩ := Finset.exists_mem_notMem_of_card_lt_card e
    simp at u
    obtain ⟨j,hj⟩ := StateSum.contains (u := id) (p := true) (Ne.symm u.1)
    obtain ⟨l,hl⟩ := StateSum.contains (u := id) (p := true) (Ne.symm u.2)
    exact ⟨_,facet_mem hi,j,l,hj,hl⟩
  let P : Patch D id := ⟨S,false,b,⟨a,ha⟩,Finset.mem_compl.mp hb,same⟩
  let Q : Patch D id := ⟨Sᶜ,true,a,⟨b,hb⟩,by simp [ha],comp⟩
  refine .trans (.move Function.injective_id P Q rfl rfl) (.perm ?_)
  change (S.toList.map (facet id true) ++ Sᶜ.toList.map (facet id true)).Perm _
  rw [← List.map_append]
  apply List.Perm.map
  apply List.perm_of_nodup_nodup_toFinset_eq _ (Finset.nodup_toList _)
  · simp
  · rw [List.nodup_append]
    refine ⟨Finset.nodup_toList _,Finset.nodup_toList _,?_⟩
    intro i hi j hj eq
    subst j
    exact (Finset.mem_compl.mp (Finset.mem_toList.mp hj)) (Finset.mem_toList.mp hi)

variable {G k : Type} [Group G] [Fintype G] [Field k]

theorem double_value (M : Model G kˣ) (S : Finset (Fin 6)) (h : S.Nonempty)
    (e : S.card ≤ 3) : Z M (doubled S) = (Fintype.card G : k)⁻¹ :=
  (invariant M (complete S h e)).trans (Sphere.value M)

theorem three_moves (M : Model G kˣ) :
    Z M (doubled {0}) = Z M (doubled {1,4}) ∧
    Z M (doubled {1,4}) = Z M (doubled {0,2,5}) := by
  rw [double_value M _ (by decide) (by decide),
    double_value M _ (by decide) (by decide),double_value M _ (by decide) (by decide)]
  exact ⟨rfl,rfl⟩

theorem symmetric_group (M : Model (Equiv.Perm (Fin 3)) ℂˣ) :
    Z M (doubled {0,3}) = 1 / 6 := by
  rw [double_value M _ (by decide) (by decide),Fintype.card_perm,Fintype.card_fin]
  norm_num [Nat.factorial]

/-- Twisting by a nonzero class is undetectable on the four-sphere. -/
theorem klein :
    (Pointed.Binary.cocycle ℂ).cohomologyClass ≠ 0 ∧
    Presentation.ofClass Pointed.Klein ℂ (Pointed.Binary.cocycle ℂ).cohomologyClass
      (Quot.mk _ Sphere.presentation) = 1 / 4 := by
  refine ⟨Pointed.Binary.twist_nontrivial ℂ,?_⟩
  rw [Sphere.ofClass]
  norm_num [Pointed.Klein,Pointed.Bit,ZMod.card]

theorem paired_count : Fintype.card (Incidence.Half (doubled {1,4}) true) = 10 := by
  have t := (complete {1,4} (by decide) (by decide)).closed_iff.mpr Sphere.closed
  have h := Incidence.slots_count _ t
  have len : (doubled {1,4}).length = 4 := by simp [doubled,cluster]
  apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
  exact h.symm.trans (congrArg (· * 5) len)

theorem supported_state [CharZero k] {V : Type} [Fintype V]
    {C : Chain V} (d : Gauss.Cut C) (M : Model G kˣ) :
    Gauss.state d M ∈ LinearMap.range (Gauss.projector d M) :=
  ⟨_,Gauss.physical d M⟩

end StateSumTests

#print axioms StateSumTests.complete
#print axioms StateSumTests.double_value
#print axioms StateSumTests.three_moves
#print axioms StateSumTests.symmetric_group
#print axioms StateSumTests.klein
#print axioms StateSumTests.paired_count
#print axioms StateSumTests.supported_state

#print axioms StateSum.Ambi.cup
#print axioms StateSum.Ambi.cap
#print axioms StateSum.Ambi.sew
#print axioms StateSum.Ambi.exists_return
#print axioms StateSum.Planar.hasAdjoints
#print axioms StateSum.Planar.cyclic_left
#print axioms StateSum.Planar.cyclic_right
#print axioms StateSum.Planar.radical
#print axioms StateSum.Ambi.Comparison.left
#print axioms StateSum.Ambi.comp_left
#print axioms StateSum.Ambi.map_left
#print axioms StateSum.Compatible.rotate
#print axioms StateSum.bend_isEquivalence
#print axioms StateSum.Planar.front_apply
#print axioms StateSum.Planar.radical_front
#print axioms StateSum.Planar.dimension_ne_zero
#print axioms StateSum.Planar.sphere_ne_zero
#print axioms StateSum.Surface.spherical_iff
#print axioms StateSum.Surface.trace_back
#print axioms StateSum.Surface.radical
#print axioms StateSum.Surface.fourClosures_iff
#print axioms StateSum.Surface.cap_iterated
#print axioms StateSum.Surface.evaluate_target
#print axioms StateSum.Surface.cut
#print axioms StateSum.Surface.dim_comp
#print axioms StateSum.Surface.dim_comp_right
#print axioms StateSum.Surface.dim_additive
#print axioms StateSum.Surface.dim_fusion
#print axioms StateSum.deloop_trace_iff
#print axioms StateSum.Skeleton.fourClosures
#print axioms StateSum.Skeleton.closed_iff_cocycle
#print axioms StateSum.Skeleton.Z_eq_network
#print axioms TwoCategory.DaggerBicategory.horizontal_dagger
#print axioms TwoCategory.DaggerBicategory.reverse
#print axioms TwoCategory.DaggerBicategory.adjunctionEquiv
#print axioms TwoCategory.DaggerBicategory.adjoints_iff
#print axioms TwoCategory.DaggerBicategory.endUnitary
#print axioms TwoCategory.CStarBicategory.norm_horizontal_le
#print axioms TwoCategory.CStarBicategory.horizontal_double_norm
#print axioms TwoCategory.DaggerPseudofunctor.comp
#print axioms TwoCategory.UnitaryTransformation.comp
#print axioms TwoCategory.UnitaryTransformation.adjoint
#print axioms TwoCategory.deloop_unitary
#print axioms TwoCategory.endUnitaryFusion
#print axioms TwoCategory.Gray.MonoidStructure.braiding_unitary
#print axioms TwoCategory.Gray.IsFusion.unitaryBraidedOmega
#print axioms TwoCategory.Gray.Braided.unitary_iff
#print axioms TwoCategory.Gray.Braided.unitary_deloop
#print axioms CatLib.CStarCategory.mapEndStar
#print axioms CatLib.CStarCategory.norm_map_le
#print axioms CatLib.CStarCategory.norm_map_eq
#print axioms TwoCategory.Unitary.Line.cstarBicategory
#print axioms TwoCategory.Unitary.Line.double
#print axioms TwoCategory.Unitary.Line.embed_dagger
#print axioms TwoCategory.Unitary.Line.tensor_dagger
#print axioms TwoCategory.Unitary.Line.unitaryEquiv
#print axioms TwoCategory.Unitary.Line.simplex_reverse
#print axioms StateSum.TenJ.Simplex.exchange
#print axioms StateSum.TenJ.Simplex.circuit_eq_refl_iff
#print axioms StateSum.TenJ.Simplex.zPos_apply
#print axioms StateSum.TenJ.Simplex.zNeg_apply
#print axioms StateSum.TenJ.Simplex.zPos_rotate
#print axioms StateSum.TenJ.Simplex.form_pos
#print axioms StateSum.TenJ.Simplex.form_neg
#print axioms StateSum.TenJ.module_circuit
#print axioms StateSum.TenJ.module_zPos
#print axioms StateSum.TenJ.module_zNeg
#print axioms StateSum.TenJ.resolve_cup
#print axioms StateSum.TenJ.resolve_flip_cup
#print axioms StateSum.TenJ.productCup_eq_sum
#print axioms StateSum.TenJ.Network.action_apply
#print axioms StateSum.TenJ.Network.value_eq_sum
#print axioms StateSum.TenJ.Tetra.perfect
#print axioms StateSum.TenJ.Tetra.copairing
#print axioms StateSum.TenJ.Network.frontValue_eq_sum
#print axioms StateSum.TenJ.Simplex.form_back
#print axioms StateSum.TenJ.Network.amplitude_eq_sum
#print axioms StateSum.TenJ.Simplex.double_apply
#print axioms StateSum.TenJ.Edge.of_eq_iff
#print axioms StateSum.TenJ.Edge.count_pos
#print axioms StateSum.TenJ.Edge.weight_ne_zero
#print axioms StateSum.TenJ.Edge.weighted_spheres
#print axioms StateSum.TenJ.colorFintype
#print axioms StateSum.TenJ.Geometry.network
#print axioms StateSum.TenJ.Geometry.weight_ne_zero
#print axioms StateSum.TenJ.Geometry.term_eq_zero_iff
#print axioms StateSum.TenJ.Geometry.partition
#print axioms StateSum.TenJ.Geometry.partition_factor
#print axioms StateSum.TenJ.Geometry.partition_expansion
#print axioms StateSum.TenJ.Edge.component_bijective
#print axioms StateSum.TenJ.Edge.count_one
#print axioms StateSum.TenJ.Edge.weight_rank_one
#print axioms StateSum.TenJ.Geometry.partition_unit_dimensions
#print axioms StateSum.TenJ.partition_empty
#print axioms StateSum.TenJ.Double.partition_eq
#print axioms CatLib.CyclicTrace.perfect
#print axioms CatLib.CyclicTrace.copairing_congr
#print axioms StateSum.Incidence.cardinal
#print axioms StateSum.Incidence.pairing
#print axioms StateSum.Incidence.paired
#print axioms StateSum.Incidence.top
#print axioms StateSum.Incidence.ordered
#print axioms StateSum.Incidence.match_wall
#print axioms StateSum.Incidence.pairing_unique
#print axioms StateSum.Incidence.match_face
#print axioms StateSum.Incidence.geometry
#print axioms StateSum.Incidence.slots_count
#print axioms StateSum.Incidence.sphere_counts
#print axioms StateSum.Incidence.evaluate
#print axioms StateSum.triangle
#print axioms StateSum.weight
#print axioms StateSum.amplitude
#print axioms StateSum.Z
#print axioms StateSum.normalization
#print axioms StateSum.untwisted
#print axioms StateSum.Patch.expand
#print axioms StateSum.Patch.transport
#print axioms StateSum.Patch.unchanged
#print axioms StateSum.boundary_weight
#print axioms StateSum.local_move
#print axioms StateSum.Patch.transported
#print axioms StateSum.pachner
#print axioms StateSum.Z_perm
#print axioms StateSum.invariant
#print axioms StateSum.stokes
#print axioms StateSum.differential_holonomy
#print axioms StateSum.gauge_stokes
#print axioms StateSum.Z_gauge
#print axioms StateSum.vertex_stokes
#print axioms StateSum.vertex_closed
#print axioms StateSum.pure_gauge
#print axioms StateSum.Order.boundary_change
#print axioms StateSum.Order.Z_reorder
#print axioms StateSum.Z_rename
#print axioms StateSum.Closed.rename
#print axioms StateSum.closed_double
#print axioms StateSum.closed_iff_flux
#print axioms StateSum.Bistellar.flux_eq
#print axioms StateSum.Bistellar.boundary_perm
#print axioms StateSum.Bistellar.closed_iff
#print axioms StateSum.Bistellar.presentation_eq
#print axioms StateSum.Closed.rename_presentation_eq
#print axioms StateSum.Order.flux_reorder
#print axioms StateSum.Order.closed_reorder
#print axioms StateSum.Order.Adjacent.involutive
#print axioms StateSum.Order.closed_reorder_iff
#print axioms StateSum.Presentation.respect
#print axioms StateSum.Presentation.partition
#print axioms StateSum.Presentation.ofClass
#print axioms StateSum.Presentation.ofClass_apply
#print axioms StateSum.Sphere.fields
#print axioms StateSum.Sphere.count
#print axioms StateSum.Sphere.closed
#print axioms StateSum.Sphere.value
#print axioms StateSum.Sphere.ofClass
#print axioms StateSum.regrade
#print axioms StateSum.Z_biequivalence
#print axioms StateSum.Gauss.charge_read
#print axioms StateSum.Gauss.charge_mul
#print axioms StateSum.Gauss.covariance
#print axioms StateSum.Gauss.selection
#print axioms StateSum.Gauss.idempotent
#print axioms StateSum.Gauss.physical
#print axioms StateSum.Gauss.mem_range
#print axioms StateSum.Z_opposite
#print axioms StateSum.norm_Z_le
#print axioms StateSum.Z_line
#print axioms TwoCategory.Unitary.polar_gauge
#print axioms TwoCategory.Unitary.exists_unitary
#print axioms TwoCategory.Unitary.fourthEquiv
#print axioms TwoCategory.Unitary.pentagon_unitary
#print axioms TwoCategory.Unitary.comparison_unitary
#print axioms TwoCategory.Unitary.reflected_coherence
#print axioms StateSum.subgroup_stokes
#print axioms StateSum.sewing
#print axioms StateSum.gluing
#print axioms StateSum.insertion_move
#print axioms StateSum.wave_sum
#print axioms StateSum.interface_expansion
#print axioms StateSum.transparent
#print axioms StateSum.fixed_boundary
#print axioms StateSum.wall_iff
#print axioms StateSum.inflow
#print axioms StateSum.bulk_match
#print axioms StateSum.counterterm_boundary
#print axioms StateSum.wall_cancellation
#print axioms StateSum.subgroup_cancellation
#print axioms StateSum.kernel_on
#print axioms StateSum.defect
#print axioms StateSum.subgroup
#print axioms StateSum.interface_positive
#print axioms StateSum.Boundary.Fills.closed
#print axioms StateSum.Boundary.sewn_phase
#print axioms StateSum.Boundary.gram
#print axioms StateSum.Boundary.positive_of_fills
#print axioms StateSum.Boundary.rank_eq
#print axioms StateSum.Boundary.rank_le
#print axioms StateSum.Transfer.matrix_append
#print axioms StateSum.Transfer.gauge_append
#print axioms StateSum.Transfer.relative_append
#print axioms StateSum.Transfer.relative_move
#print axioms StateSum.Transfer.relative_empty
