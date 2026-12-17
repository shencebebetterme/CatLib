/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:04:43 +08:00
-/
import CatLib.FusionCategory.Pointed.TwistedDoubleModules

/-! # Module categories over the Drinfeld double of a finite group

Viktor Ostrik, [arXiv:math/0202130v2](https://arxiv.org/abs/math/0202130v2).
-/

open CatLib CatLib.SemisimpleModuleModel CatLib.TwistedGradedVec

-- Example 2.1. A subgroup and a trivialization up to twisted conjugacy.
#print axioms SubgroupDatum
#print axioms SubgroupDatum.Matches
#print axioms SubgroupDatum.Conjugate
#print axioms SubgroupDatum.conjugate_of_equivalence
#print axioms SubgroupDatum.translated_cochain
#print axioms SubgroupDatum.equivalent_iff
#print axioms SubgroupDatum.model
#print axioms SubgroupDatum.exists_model
#print axioms SubgroupDatum.classification
#print axioms SubgroupDatum.classification_mk

-- Proposition 2.1 and Corollary 2.2 on nonzero indecomposable modules.
#print axioms SemisimpleModuleModel.exists_partner
#print axioms SemisimpleModuleModel.moritaPreimage
#print axioms Realizes
#print axioms exists_realization
#print axioms equivalent_of_realizes
#print axioms exists_injection
#print axioms card_le_of_morita
#print axioms witness_bijection
#print axioms exists_bijection
#print axioms restrictEquiv
#print axioms ofCenterEquivalence
#print axioms moduleClassesCenter

-- Theorem 3.1. Parameter space of the group-theoretical category.
#print axioms TwistedGradedVec.moduleParameters
#print axioms GroupTheoreticalCategory.moduleParameters

-- Theorem 3.2. The tensor reverse and the associator on the direct square.
#print axioms envelopingCocycle
#print axioms reverseProductCocycle
#print axioms inversionCochain
#print axioms IsAssociatorCocycle.enveloping
#print axioms IsAssociatorCocycle.reverseProduct
#print axioms IsAssociatorCocycle.inversion_gauge
#print axioms PointedFusionCategory.cohomologous_of_vertices
#print axioms PointedFusionCategory.reconstructWithVertices
#print axioms inverseVertex_assoc
#print axioms DeligneTensorProduct.purePairs_map_scalars
#print axioms productVertex_assoc
#print axioms productLabels
#print axioms productRep
#print axioms productUnit
#print axioms enveloping_equivalence

-- Theorem 3.2. Admissible subgroups and the parametrization of twisted-double modules.
#print axioms double_admissible
#print axioms doubleModuleParameters
