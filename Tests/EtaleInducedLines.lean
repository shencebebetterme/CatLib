/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:51:44 +08:00
-/
module

import CatLib.Models.TambaraYamagami.EtaleSupport
import CatLib.FusionCategory.Pointed.EtaleReduction

/-! # Induced lines, duality support and condensation -/

open CatLib

#print axioms isTensorInvertible_iff_map
#print axioms MonadSeparation.free_dominant
#print axioms RightModules.free_dominant
#print axioms FSymbol.Realization.positive_twist_vacuum
#print axioms IsConnectedEtaleAlgebraObject.free_iso_iff_occurs
#print axioms IsConnectedEtaleAlgebraObject.local_invertible_iff
#print axioms IsConnectedEtaleAlgebraObject.mem_range_centralInduction_iff
#print axioms IsConnectedEtaleAlgebraObject.centralInduction_ker
#print axioms IsConnectedEtaleAlgebraObject.centralInduction_q
#print axioms IsConnectedEtaleAlgebraObject.localUnitsReduction_q
#print axioms IsConnectedEtaleAlgebraObject.localReductionEquiv_q
#print axioms TensorConstituents.occurs_unit_iff
#print axioms HasGeneralizedTambaraYamagamiRules.pointed_of_unit_occurs
#print axioms HasGeneralizedTambaraYamagamiRules.odd_support_iff
#print axioms HasGeneralizedTambaraYamagamiRules.odd_mass
#print axioms HasGeneralizedTambaraYamagamiRules.local_dimension_of_odd_support
#print axioms HasGeneralizedTambaraYamagamiRules.local_reduction_of_nonpointed_q
#print axioms HasGeneralizedTambaraYamagamiRules.pointed_support_of_nonintegral
#print axioms CatLib.TambaraYamagami.rules_of_labels
#print axioms CatLib.TambaraYamagami.NormalBasis.positive_duality_twist
#print axioms CatLib.TambaraYamagami.CatalogRow.etale_transparent_iff
#print axioms CatLib.TambaraYamagami.CatalogRow.transparent_of_root_ne
#print axioms CatLib.TambaraYamagami.CatalogRow.duality_multiplicity
#print axioms CatLib.TambaraYamagami.CatalogRow.pointed_of_nontransparent
