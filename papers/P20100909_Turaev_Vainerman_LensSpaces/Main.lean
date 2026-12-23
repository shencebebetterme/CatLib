/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:44:49 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Lens.Equivalence
public import CatLib.Models.TambaraYamagami.Center.Exhaustion
public import CatLib.Models.TambaraYamagami.Center.SurgeryData
public import CatLib.Models.TambaraYamagami.Lens.Theorems
public import CatLib.Topology.LensSpace.Unknot
public import CatLib.Models.TambaraYamagami.Lens.Zeta
public import CatLib.Models.TambaraYamagami.Lens.Indicator
public import CatLib.Models.TambaraYamagami.Lens.Invariant

/-! # Turaev and Vainerman, The Tambara-Yamagami categories and 3-manifold invariants -/

open CatLib CatLib.Bicharacter CatLib.TambaraYamagami.Lens

-- §1. Center families, twist powers and lens surgery.
#check CenterData
#check CenterData.sum
#check ordinary_eq
#check square
#check CatLib.TambaraYamagami.Lens.spectrum
#check twist_odd
#check twist_even
#check Presentation
#check Presentation.odd_formula
#check Presentation.even_formula

-- §2. Refinements, Gauss sums and the sign.
#check exists_refinement
#check Refines.pow_odd
#check Refines.pow_twice
#check Refines.norm
#check Bicharacter.parameters
#check shift_bijective
#check shift_sum
#check norm_sum
#check Refines.norm_gauss
#check square_unit
#check spectrum_eq
#check spectrum_conj
#check spectrum_norm
#check spectrum_one
#check torsion_mul
#check Agree.card
#check Agree.killed_eq
#check Agree.two
#check Agree.sign_of_odd_torsion
#check Agree.sign_of_odd_divisor
#check Agree.exceptional
#check Agree.sign

-- §3. An alternate proof using the odd-order distribution of diagonal values.
#check mass_eq
#check count_eq
#check value_match
#check norm_moment
#check moment_ne_zero
#check kills_of_diagonal
#check matching_line
#check splitting
#check pairing_split
#check perp_nondegenerate
#check moment_split
#check odd_classification
#check fiber_parity
#check phase_eq
#check scaled_classification
#check torsionSplit
#check component_nondegenerate
#check adapted_refinement
#check CatLib.TambaraYamagami.Lens.extract
#check component
#check Agree.odd_hall
#check mem_primary
#check Agree.odd_primary
#check Agree.odd_order
#check Agree.equivalence

-- Theorem 0.1 and Corollary 0.2 with the two external inputs of §1.
#check Presentation.reconstruction
#check Presentation.odd_order
#check Presentation.equivalence

-- The center in §1.2. Realization and completeness of the three families.
#check FusionMultiplicity.Rules.MonomialCrossing.cross_v
#check FusionMultiplicity.Rules.MonomialCrossing.back_v
#check FusionMultiplicity.Rules.MonomialCrossing.iso
#check FusionMultiplicity.Rules.MonomialCrossing.of_admissible
#check FusionMultiplicity.Rules.MonomialCrossing.hexagon
#check FusionMultiplicity.Rules.MonomialCrossing.central
#check FusionMultiplicity.Rules.MonomialCrossing.intertwine
#check FusionMultiplicity.Rules.MonomialCrossing.fixed_scalar
#check FusionMultiplicity.Rules.MonomialCrossing.support_eq
#check FusionMultiplicity.Rules.MonomialCrossing.simple
#check TambaraYamagami.EvenData.hexagon
#check TambaraYamagami.EvenData.object
#check TambaraYamagami.OddData.hexagon
#check TambaraYamagami.OddData.object
#check TambaraYamagami.Double.simple
#check TambaraYamagami.Double.label_injective
#check TambaraYamagami.Double.fpDim
#check TambaraYamagami.Double.mass
#check TambaraYamagami.Double.label_surjective
#check TambaraYamagami.Double.labels

-- The center in §1.2 and the categorical surgery sum in §1.3.
#check FusionCenter.closure_summand
#check FusionMultiplicity.Rules.MonomialCrossing.resolution
#check FusionMultiplicity.Rules.MonomialCrossing.slice
#check TambaraYamagami.Double.summand
#check TambaraYamagami.Double.closed_sum
#check TambaraYamagami.Double.positive
#check TambaraYamagami.Double.inverse_twist
#check TambaraYamagami.Double.single_twist
#check TambaraYamagami.Double.pair_twist
#check TambaraYamagami.Double.defect_twist
#check TambaraYamagami.Double.delta_sq
#check TambaraYamagami.Double.dimension
#check TambaraYamagami.Double.other_twist
#check TambaraYamagami.Double.surgeryData
#check TambaraYamagami.Double.surgery_sum

-- Theorems 0.1 and 0.3 and Corollary 0.2 from skeletal state sums.
#check LensSpace.inverse_trace
#check LensSpace.induced
#check LensSpace.weighted_rotation
#check LensSpace.resolve
#check LensSpace.link
#check LensSpace.edge_eq
#check LensSpace.disk_surgery
#check LensSpace.product_eq
#check LensSpace.product_surgery
#check LensSpace.sphere_surgery
#check LensSpace.resolution_independent
#check LensSpace.stateSum
#check LensSpace.surgery
#check TambaraYamagami.Lens.positive_pivot
#check TambaraYamagami.Lens.presentationOfPivot
#check TambaraYamagami.Lens.presentation
#check TambaraYamagami.Lens.skeletal_eq
#check TambaraYamagami.Lens.stateSum
#check TambaraYamagami.Lens.stateSum_eq
#check TambaraYamagami.Lens.order_independent
#check TambaraYamagami.Lens.stateSum_odd
#check TambaraYamagami.Lens.stateSum_even
#check TambaraYamagami.Lens.agree_of_stateSum
#check TambaraYamagami.Lens.stateSum_reconstruction
#check TambaraYamagami.Lens.stateSum_odd_order
#check TambaraYamagami.Lens.stateSum_equivalence

-- Surgery on the embedded unknot and the attaching map of the disk.
#check LensSpace.Geometry.tube_core
#check LensSpace.Geometry.unknot_quotient
#check LensSpace.Geometry.seam_sphere
#check LensSpace.Geometry.marking
#check LensSpace.Geometry.slope
#check LensSpace.Geometry.surgery_quotient
#check LensSpace.Geometry.glue
#check LensSpace.Geometry.quotient
#check LensSpace.Geometry.fibers
#check LensSpace.Geometry.zero
#check LensSpace.Geometry.one
#check LensSpace.Geometry.face_quotient
#check LensSpace.Geometry.face_rim
#check LensSpace.Geometry.core_inj
#check LensSpace.Geometry.openBall
#check LensSpace.Geometry.openDisk
#check LensSpace.Geometry.arc_continuous
#check LensSpace.Geometry.lifts
#check LensSpace.Geometry.valence_eq
#check LensSpace.Geometry.monodromy
#check LensSpace.Geometry.complete_cycle
#check LensSpace.Geometry.shift_eq
#check LensSpace.shiftedEdge_one
#check LensSpace.geometricSum
#check LensSpace.geometricSum_eq
#check LensSpace.geometric_surgery

-- Lemmas 2.1 and 2.2 including the eighth-root assertion.
#check Bicharacter.Homogeneous
#check Bicharacter.Refines.diagonal
#check Bicharacter.Refines.homogeneous
#check Bicharacter.homogeneous_refinement
#check Bicharacter.Refines.zero_iff
#check Bicharacter.Four.scale
#check Bicharacter.Four.reversing
#check Bicharacter.Four.real_fourth
#check Bicharacter.Refines.norm_radical
#check Bicharacter.Refines.gamma_vanish
#check Bicharacter.Refines.gamma_unit
#check Bicharacter.Refines.gamma_eight
#check Bicharacter.Refines.gamma_cases
#check Bicharacter.mem_radical
#check Bicharacter.scale_eq
#check Bicharacter.gamma_one
#check Bicharacter.gamma_trivial
#check CatLib.TambaraYamagami.Lens.zeta_formula
#check CatLib.TambaraYamagami.Lens.zeta_eight
#check CatLib.TambaraYamagami.Lens.zeta_one
#check CatLib.TambaraYamagami.Lens.zeta_multiple
#check CatLib.TambaraYamagami.Lens.zeta_zero_iff
#check CatLib.TambaraYamagami.Lens.spectrum_zeta

-- Remark 2.2(iii), tensor rotation and the corrected test for zero.
#check CatLib.TambaraYamagami.Lens.duality_support
#check CatLib.TambaraYamagami.Lens.inverse_trace
#check CatLib.TambaraYamagami.Lens.duality_sum
#check CatLib.TambaraYamagami.Lens.duality_trace
#check CatLib.TambaraYamagami.Lens.duality_odd
#check CatLib.TambaraYamagami.Lens.duality_even
#check CatLib.TambaraYamagami.Lens.sign_sq
#check CatLib.TambaraYamagami.Lens.indicator_zeta
#check CatLib.TambaraYamagami.Lens.indicator_eight
#check CatLib.TambaraYamagami.Lens.indicator_zero_iff
#check CatLib.TambaraYamagami.Lens.printed_failure

-- Recover the framing from connected covers and evaluate on unmarked spaces.
#check LensSpace.Geometry.cover_project
#check LensSpace.Geometry.cover_surjective
#check LensSpace.Geometry.deck_card
#check LensSpace.Geometry.cover_orbit
#check LensSpace.Geometry.quotient_cover
#check LensSpace.Geometry.covering
#check LensSpace.Geometry.cover_card
#check LensSpace.Geometry.sweep_zero
#check LensSpace.Geometry.sweep_one
#check LensSpace.Geometry.lift_descends
#check LensSpace.Geometry.lift_one
#check LensSpace.Geometry.cover_bound
#check LensSpace.Geometry.degree_mem
#check LensSpace.Geometry.max_degree
#check LensSpace.Geometry.unbounded_degree
#check LensSpace.Geometry.framing_eq
#check LensSpace.Geometry.parameter_eq
#check LensSpace.IsLens.framing_of
#check LensSpace.IsLens.at_point
#check LensSpace.IsLens.framing_map
#check LensSpace.invariant_map
#check LensSpace.invariant_eq
#check LensSpace.invariant_surgery
#check CatLib.TambaraYamagami.Lens.onLens_map
#check CatLib.TambaraYamagami.Lens.onLens_eq
#check CatLib.TambaraYamagami.Lens.onLens_odd
#check CatLib.TambaraYamagami.Lens.onLens_even
#check CatLib.TambaraYamagami.Lens.onLens_iff
