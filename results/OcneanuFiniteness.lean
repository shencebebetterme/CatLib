/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:38:35 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.Categorifications
public import CatLib.FusionCategory.Finiteness.MultifusionRealizations
public import CatLib.FusionCategory.Finiteness.OpenGauge
public import CatLib.FusionCategory.Finiteness.GrothendieckMaps
public import CatLib.FusionCategory.Finiteness.Pivotal
public import CatLib.FusionCategory.Finiteness.FiberFunctors
public import CatLib.FusionCategory.Finiteness.ModuleCategories
public import CatLib.FusionCategory.Grothendieck.MarkingTransport
public import CatLib.FusionCategory.Grothendieck.ModularFiber
public import CatLib.FusionCategory.Grothendieck.ModularChoices

/-! # Ocneanu finiteness of tensor categories, functors and module categories -/

open CatLib CatLib.FusionMultiplicity CatLib.FusionMultiplicity.Rules

-- A marking K₀(C) ≃ B fixes the simple labels. Reconstruction uses the
-- full multiplicity spaces, so its vertex groups need not be one-dimensional.
#check Categorification
#check PositiveBasis.recouplingRules
#check Categorification.coeff_eq_multiplicity
#check Categorification.associator
#check Categorification.associatorFusion
#check Categorification.associatorEquivalence
#check Categorification.basedEquivalent_of_mem_orbit

-- Solutions of the matrix pentagon are represented by an affine algebra.
-- A product of general linear groups acts by changes of vertex bases.
#check associatorVariety
#check associatorVarietyEquiv
#check associatorAlgebraEquiv
#check VertexGauge
#check gaugeAlgebraEquiv
#check vertexGaugeAction
#check Recoupling.specialize_comp_orbitMap
#check VertexGauge.equivalence_monoidal

-- Infinitesimal gauges are coboundaries. A rigid orbit is open in the
-- ambient variety, and only finitely many fusion orbits occur.
#check Recoupling.tangentCochain_closed
#check Recoupling.tangentGauge_smul
#check Recoupling.infinitesimallyRigid_of_rigid
#check Recoupling.formal_rigidity
#check Affine.TangentSurjective.formal_lift
#check Affine.OrbitChart.isOpen_orbit
#check fusionLocus
#check isOpen_fusion_orbit_ambient
#check isOpen_fusionLocus
#check finite_fusion_orbits

-- The first quotient respects the chosen marking. The second forgets it.
#check Categorification.finite_family
#check Categorification.finite_based_classes
#check Categorification.realizationSetoid
#check Categorification.finite_categorifications

-- For a fixed fusion table, changing the numbering of simples acts on
-- marked realizations. The stabilizer is the image on labels of the
-- tensor autoequivalence group. See docs/MarkingActions.md.
#check FusionTable.Realization.forgetMarking_eq_iff
#check FusionTable.Realization.labelHom_range
#check FusionTable.Realization.quotientKerEquivStabilizer
#check FusionTable.Realization.card_fiber_eq_labelHom_index
#check FusionTable.Realization.Carries.labelHom_range
#check ClassifiedBy.withMarkings_iff
#check ClassifiedBy.tensor_iff_changeMarking

-- In a commuting square of orbit projections, fixing a point upstairs
-- leaves its stabilizer acting on the lifts. The two prescribed images
-- have a common fiber described by cosets.
#check IsOrbitProjection.Square.fiberProjection
#check IsOrbitProjection.Square.jointFiberEquivCosets
#check IsOrbitProjection.Square.bijective_onFiber_iff
#check FusionTable.Realization.braidingOrbits
#check FusionTable.Realization.ribbonChoiceOrbits
#check FusionTable.BraidedRealization.ribbonChoiceOrbits

-- Over a marked braided class, its actual ribbons form the marked fiber.
-- For a nondegenerate class in characteristic zero every ribbon is modular.
#check FusionTable.BraidedRealization.ribbonFiberEquiv
#check FusionTable.BraidedRealization.ribbonChoice_iff
#check FusionTable.BraidedRealization.modularFiberEquiv
#check FusionTable.BraidedRealization.ribbonClassesOverNondegenerate

-- For invertible S in characteristic zero, compare the permutations
-- coming from braided autoequivalences with those preserving S and T.
-- The two relative indices have opposite directions.
#check FusionTable.RibbonRealization.labelHom_range_eq_inf_data
#check FusionTable.RibbonRealization.index_ribbon_of_modular
#check FusionTable.RibbonRealization.index_autoToData
#check FusionTable.RibbonRealization.label_ranges_eq_iff

-- A positive map on K₀ fixes the underlying functor up to ordinary
-- isomorphism. Counting tensorators then gives monoidal isomorphism classes.
#check GrothendieckRing.finite_preservesEffective
#check GrothendieckRing.finite_fusionMaps
#check GrothendieckRing.fusionMap_eq_iff
#check DavydovYetter.finite_tensorator_classes
#check finite_tensorFunctors_of_finite_underlying
#check finite_tensorFunctors
#check finite_fiberFunctors
#check finite_pivotalStructures
#check card_pivotalStructures_le

-- A bounded action table and a tensor functor into linear endofunctors
-- determine the module category up to module equivalence.
#check Categorification.exists_bounded_module_table
#check LinearAction.modelIso
#check LinearAction.moduleEquivalenceOfModelIso
#check SemisimpleModuleModel.finite_family
#check SemisimpleModuleModel.finite_classes

-- Marked and unmarked versions for arbitrary object and Hom universes.
#check Categorification.exists_basis_bound
#check Categorification.finite_multifusion_classes
#check Categorification.finite_multifusion_categorifications
#check Categorification.finite_based_multifusion_family
#check Categorification.SemisimpleModel.finite_classes
