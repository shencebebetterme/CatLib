/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:44:49 +08:00
-/
module

import CatLib.Models.TambaraYamagami.Lens.Equivalence
import CatLib.Models.TambaraYamagami.Center.Exhaustion
import CatLib.Models.TambaraYamagami.Center.SurgeryData
import CatLib.Models.TambaraYamagami.Lens.Theorems
import CatLib.Topology.LensSpace.Unknot
import CatLib.Models.TambaraYamagami.Lens.Zeta
import CatLib.Models.TambaraYamagami.Lens.Indicator
import CatLib.Models.TambaraYamagami.Lens.Invariant

/-! # Turaev and Vainerman, The Tambara-Yamagami categories and 3-manifold invariants -/

open CatLib CatLib.Bicharacter CatLib.TambaraYamagami.Lens

-- §1. Center families, twist powers and lens surgery.
#print axioms CenterData
#print axioms CenterData.sum
#print axioms ordinary_eq
#print axioms square
#print axioms CatLib.TambaraYamagami.Lens.spectrum
#print axioms twist_odd
#print axioms twist_even
#print axioms Presentation
#print axioms Presentation.odd_formula
#print axioms Presentation.even_formula

-- §2. Refinements, Gauss sums and the sign.
#print axioms exists_refinement
#print axioms Refines.pow_odd
#print axioms Refines.pow_twice
#print axioms Refines.norm
#print axioms Bicharacter.parameters
#print axioms shift_bijective
#print axioms shift_sum
#print axioms norm_sum
#print axioms Refines.norm_gauss
#print axioms square_unit
#print axioms spectrum_eq
#print axioms spectrum_conj
#print axioms spectrum_norm
#print axioms spectrum_one
#print axioms torsion_mul
#print axioms Agree.card
#print axioms Agree.killed_eq
#print axioms Agree.two
#print axioms Agree.sign_of_odd_torsion
#print axioms Agree.sign_of_odd_divisor
#print axioms Agree.exceptional
#print axioms Agree.sign

-- §3. An alternate proof using the odd-order distribution of diagonal values.
#print axioms mass_eq
#print axioms count_eq
#print axioms value_match
#print axioms norm_moment
#print axioms moment_ne_zero
#print axioms kills_of_diagonal
#print axioms matching_line
#print axioms splitting
#print axioms pairing_split
#print axioms perp_nondegenerate
#print axioms moment_split
#print axioms odd_classification
#print axioms fiber_parity
#print axioms phase_eq
#print axioms scaled_classification
#print axioms torsionSplit
#print axioms component_nondegenerate
#print axioms adapted_refinement
#print axioms CatLib.TambaraYamagami.Lens.extract
#print axioms component
#print axioms Agree.odd_hall
#print axioms mem_primary
#print axioms Agree.odd_primary
#print axioms Agree.odd_order
#print axioms Agree.equivalence

-- Theorem 0.1 and Corollary 0.2 with the two external inputs of §1.
#print axioms Presentation.reconstruction
#print axioms Presentation.odd_order
#print axioms Presentation.equivalence

-- The center in §1.2. Realization and completeness of the three families.
#print axioms FusionMultiplicity.Rules.MonomialCrossing.cross_v
#print axioms FusionMultiplicity.Rules.MonomialCrossing.back_v
#print axioms FusionMultiplicity.Rules.MonomialCrossing.iso
#print axioms FusionMultiplicity.Rules.MonomialCrossing.of_admissible
#print axioms FusionMultiplicity.Rules.MonomialCrossing.hexagon
#print axioms FusionMultiplicity.Rules.MonomialCrossing.central
#print axioms FusionMultiplicity.Rules.MonomialCrossing.intertwine
#print axioms FusionMultiplicity.Rules.MonomialCrossing.fixed_scalar
#print axioms FusionMultiplicity.Rules.MonomialCrossing.support_eq
#print axioms FusionMultiplicity.Rules.MonomialCrossing.simple
#print axioms TambaraYamagami.EvenData.hexagon
#print axioms TambaraYamagami.EvenData.object
#print axioms TambaraYamagami.OddData.hexagon
#print axioms TambaraYamagami.OddData.object
#print axioms TambaraYamagami.Double.simple
#print axioms TambaraYamagami.Double.label_injective
#print axioms TambaraYamagami.Double.fpDim
#print axioms TambaraYamagami.Double.mass
#print axioms TambaraYamagami.Double.label_surjective
#print axioms TambaraYamagami.Double.labels

-- The center in §1.2 and the categorical surgery sum in §1.3.
#print axioms FusionCenter.closure_summand
#print axioms FusionMultiplicity.Rules.MonomialCrossing.resolution
#print axioms FusionMultiplicity.Rules.MonomialCrossing.slice
#print axioms TambaraYamagami.Double.summand
#print axioms TambaraYamagami.Double.closed_sum
#print axioms TambaraYamagami.Double.positive
#print axioms TambaraYamagami.Double.inverse_twist
#print axioms TambaraYamagami.Double.single_twist
#print axioms TambaraYamagami.Double.pair_twist
#print axioms TambaraYamagami.Double.defect_twist
#print axioms TambaraYamagami.Double.delta_sq
#print axioms TambaraYamagami.Double.dimension
#print axioms TambaraYamagami.Double.other_twist
#print axioms TambaraYamagami.Double.surgeryData
#print axioms TambaraYamagami.Double.surgery_sum

-- Theorems 0.1 and 0.3 and Corollary 0.2 from skeletal state sums.
#print axioms LensSpace.inverse_trace
#print axioms LensSpace.induced
#print axioms LensSpace.weighted_rotation
#print axioms LensSpace.resolve
#print axioms LensSpace.link
#print axioms LensSpace.edge_eq
#print axioms LensSpace.disk_surgery
#print axioms LensSpace.product_eq
#print axioms LensSpace.product_surgery
#print axioms LensSpace.sphere_surgery
#print axioms LensSpace.resolution_independent
#print axioms LensSpace.stateSum
#print axioms LensSpace.surgery
#print axioms TambaraYamagami.Lens.positive_pivot
#print axioms TambaraYamagami.Lens.presentationOfPivot
#print axioms TambaraYamagami.Lens.presentation
#print axioms TambaraYamagami.Lens.skeletal_eq
#print axioms TambaraYamagami.Lens.stateSum
#print axioms TambaraYamagami.Lens.stateSum_eq
#print axioms TambaraYamagami.Lens.order_independent
#print axioms TambaraYamagami.Lens.stateSum_odd
#print axioms TambaraYamagami.Lens.stateSum_even
#print axioms TambaraYamagami.Lens.agree_of_stateSum
#print axioms TambaraYamagami.Lens.stateSum_reconstruction
#print axioms TambaraYamagami.Lens.stateSum_odd_order
#print axioms TambaraYamagami.Lens.stateSum_equivalence

-- Surgery on the embedded unknot and the attaching map of the disk.
#print axioms LensSpace.Geometry.tube_core
#print axioms LensSpace.Geometry.unknot_quotient
#print axioms LensSpace.Geometry.seam_sphere
#print axioms LensSpace.Geometry.marking
#print axioms LensSpace.Geometry.slope
#print axioms LensSpace.Geometry.surgery_quotient
#print axioms LensSpace.Geometry.glue
#print axioms LensSpace.Geometry.quotient
#print axioms LensSpace.Geometry.fibers
#print axioms LensSpace.Geometry.zero
#print axioms LensSpace.Geometry.one
#print axioms LensSpace.Geometry.face_quotient
#print axioms LensSpace.Geometry.face_rim
#print axioms LensSpace.Geometry.core_inj
#print axioms LensSpace.Geometry.openBall
#print axioms LensSpace.Geometry.openDisk
#print axioms LensSpace.Geometry.arc_continuous
#print axioms LensSpace.Geometry.lifts
#print axioms LensSpace.Geometry.valence_eq
#print axioms LensSpace.Geometry.monodromy
#print axioms LensSpace.Geometry.complete_cycle
#print axioms LensSpace.Geometry.shift_eq
#print axioms LensSpace.shiftedEdge_one
#print axioms LensSpace.geometricSum
#print axioms LensSpace.geometricSum_eq
#print axioms LensSpace.geometric_surgery

-- Lemmas 2.1 and 2.2 including the eighth-root assertion.
#print axioms Bicharacter.Homogeneous
#print axioms Bicharacter.Refines.diagonal
#print axioms Bicharacter.Refines.homogeneous
#print axioms Bicharacter.homogeneous_refinement
#print axioms Bicharacter.Refines.zero_iff
#print axioms Bicharacter.Four.scale
#print axioms Bicharacter.Four.reversing
#print axioms Bicharacter.Four.real_fourth
#print axioms Bicharacter.Refines.norm_radical
#print axioms Bicharacter.Refines.gamma_vanish
#print axioms Bicharacter.Refines.gamma_unit
#print axioms Bicharacter.Refines.gamma_eight
#print axioms Bicharacter.Refines.gamma_cases
#print axioms Bicharacter.mem_radical
#print axioms Bicharacter.scale_eq
#print axioms Bicharacter.gamma_one
#print axioms Bicharacter.gamma_trivial
#print axioms CatLib.TambaraYamagami.Lens.zeta_formula
#print axioms CatLib.TambaraYamagami.Lens.zeta_eight
#print axioms CatLib.TambaraYamagami.Lens.zeta_one
#print axioms CatLib.TambaraYamagami.Lens.zeta_multiple
#print axioms CatLib.TambaraYamagami.Lens.zeta_zero_iff
#print axioms CatLib.TambaraYamagami.Lens.spectrum_zeta

-- Remark 2.2(iii), tensor rotation and the corrected test for zero.
#print axioms CatLib.TambaraYamagami.Lens.duality_support
#print axioms CatLib.TambaraYamagami.Lens.inverse_trace
#print axioms CatLib.TambaraYamagami.Lens.duality_sum
#print axioms CatLib.TambaraYamagami.Lens.duality_trace
#print axioms CatLib.TambaraYamagami.Lens.duality_odd
#print axioms CatLib.TambaraYamagami.Lens.duality_even
#print axioms CatLib.TambaraYamagami.Lens.sign_sq
#print axioms CatLib.TambaraYamagami.Lens.indicator_zeta
#print axioms CatLib.TambaraYamagami.Lens.indicator_eight
#print axioms CatLib.TambaraYamagami.Lens.indicator_zero_iff
#print axioms CatLib.TambaraYamagami.Lens.printed_failure

-- Recover the framing from connected covers and evaluate on unmarked spaces.
#print axioms LensSpace.Geometry.cover_project
#print axioms LensSpace.Geometry.cover_surjective
#print axioms LensSpace.Geometry.deck_card
#print axioms LensSpace.Geometry.cover_orbit
#print axioms LensSpace.Geometry.quotient_cover
#print axioms LensSpace.Geometry.covering
#print axioms LensSpace.Geometry.cover_card
#print axioms LensSpace.Geometry.sweep_zero
#print axioms LensSpace.Geometry.sweep_one
#print axioms LensSpace.Geometry.lift_descends
#print axioms LensSpace.Geometry.lift_one
#print axioms LensSpace.Geometry.cover_bound
#print axioms LensSpace.Geometry.degree_mem
#print axioms LensSpace.Geometry.max_degree
#print axioms LensSpace.Geometry.unbounded_degree
#print axioms LensSpace.Geometry.framing_eq
#print axioms LensSpace.Geometry.parameter_eq
#print axioms LensSpace.IsLens.framing_of
#print axioms LensSpace.IsLens.at_point
#print axioms LensSpace.IsLens.framing_map
#print axioms LensSpace.invariant_map
#print axioms LensSpace.invariant_eq
#print axioms LensSpace.invariant_surgery
#print axioms CatLib.TambaraYamagami.Lens.onLens_map
#print axioms CatLib.TambaraYamagami.Lens.onLens_eq
#print axioms CatLib.TambaraYamagami.Lens.onLens_odd
#print axioms CatLib.TambaraYamagami.Lens.onLens_even
#print axioms CatLib.TambaraYamagami.Lens.onLens_iff
