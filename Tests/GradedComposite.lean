/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:49:15 +08:00
-/
module

import CatLib.FusionCategory.Grading.ComposedWeights

/-! # Functoriality of induced gradings and regular weights -/

open CatLib

#print axioms Subgroup.card_comap_of_surjective
#print axioms QuotientGroup.quotientTowerEquiv_mk
#print axioms TensorRelation.image_comp
#print axioms TensorConstituents.occurs_comp_iff
#print axioms TensorConstituents.image_comp
#print axioms FusionGrading.degreeKernel_comp
#print axioms FusionGrading.map_degreeKernel_comp
#print axioms FusionGrading.card_degreeKernel_comp
#print axioms FusionGrading.degreeQuotientEquiv_mk
#print axioms FusionGrading.induced_degree_comp
#print axioms weightedRegularHom_comp
#print axioms regularHomWeight_comp_of_dominant
#print axioms FusionGrading.homWeight_comp
#print axioms FusionGrading.homWeight_comp_unit
#print axioms FusionGrading.degreeKernel_comp_functor
#print axioms FusionGrading.card_degreeKernel_comp_functor
