/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:18:55 +08:00
-/
module

import CatLib.FusionCategory.Dimension.Dominant
import CatLib.FusionCategory.Dimension.Condensation
import CatLib.FusionCategory.Grading.LiftDegreeProjectors

/-! # Tensor images, quotient gradings and FP indices -/

open CatLib

#print axioms IsFiniteSemisimple.exists_simple_source
#print axioms IsDominant.exists_simple_retract_of_semisimple
#print axioms TensorConstituents.exists_target
#print axioms TensorConstituents.surjective_of_dominant
#print axioms FusionGrading.LiftsDegrees.support
#print axioms FusionGrading.degrees_iff
#print axioms FusionGrading.induced_universal
#print axioms FusionGrading.induced_of_dominant
#print axioms weightedRegularHom_tensor
#print axioms FusionGrading.homWeight_on_lift
#print axioms regularHomWeight_of_dominant
#print axioms regularHomWeight_unit_eq_index
#print axioms IsDominant.fusionFPDim_rightAdjoint
#print axioms IsDominant.fusionGlobalFPDim_div_induced
#print axioms globalFPDim_le_of_dominant
#print axioms isEquivalence_iff_globalFPDim_of_dominant
#print axioms RightModules.fpDim_carrier
#print axioms RightModules.globalFPDim
