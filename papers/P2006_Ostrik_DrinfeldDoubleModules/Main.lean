/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.GroupTheoreticalPresentation
public import CatLib.FusionCategory.Pointed.TwistedDoubleModules
public import CatLib.FusionCategory.Pointed.ModuleCosets
public import CatLib.FusionCategory.Pointed.StabilizerMultiplier
public import CatLib.FusionCategory.Pointed.SubgroupModules

/-! # Module categories over the Drinfeld double of a finite group

Viktor Ostrik (2006). [Source](https://arxiv.org/abs/math/0202130v2)

Classify indecomposable semisimple module categories over twisted graded spaces and their doubles.

[Paper 58 · scope and proofs](../../docs/papers/Symmetry.md#p58)
-/

open CatLib

-- Example 2.1 and §3. A stabilizer and its cochain give the subgroup
-- algebra. The corresponding dual is a category of internal bimodules.
#check TwistedGradedVec.exists_twistedSubgroupModuleEquivalence
#check GradedVec.SubgroupAlgebra.semisimple_indecomposable
#check TwistedGradedVec.cosetSimpleEquiv
#check IsGroupTheoreticalFusion.exists_bimodulePresentation

open CatLib.SemisimpleModuleModel CatLib.TwistedGradedVec

-- Example 2.1. A subgroup and a trivialization up to twisted conjugacy.
#check SubgroupDatum
#check SubgroupDatum.Matches
#check SubgroupDatum.Conjugate
#check SubgroupDatum.conjugate_of_equivalence
#check SubgroupDatum.translated_cochain
#check SubgroupDatum.equivalent_iff
#check SubgroupDatum.model
#check SubgroupDatum.exists_model
#check SubgroupDatum.classification
#check SubgroupDatum.classification_mk

-- Proposition 2.1 and Corollary 2.2 on nonzero indecomposable modules.
#check SemisimpleModuleModel.exists_partner
#check SemisimpleModuleModel.moritaPreimage
#check Realizes
#check exists_realization
#check equivalent_of_realizes
#check exists_injection
#check card_le_of_morita
#check witness_bijection
#check exists_bijection
#check restrictEquiv
#check ofCenterEquivalence
#check moduleClassesCenter

-- Theorem 3.1. Parameter space of the group-theoretical category.
#check TwistedGradedVec.moduleParameters
#check GroupTheoreticalCategory.moduleParameters

-- Theorem 3.2. The tensor reverse and the associator on the direct square.
#check envelopingCocycle
#check reverseProductCocycle
#check inversionCochain
#check IsAssociatorCocycle.enveloping
#check IsAssociatorCocycle.reverseProduct
#check IsAssociatorCocycle.inversion_gauge
#check PointedFusionCategory.cohomologous_of_vertices
#check PointedFusionCategory.reconstructWithVertices
#check inverseVertex_assoc
#check DeligneTensorProduct.purePairs_map_scalars
#check productVertex_assoc
#check productLabels
#check productRep
#check productUnit
#check enveloping_equivalence

-- Theorem 3.2. Admissible subgroups and the parametrization of twisted-double modules.
#check double_admissible
#check doubleModuleParameters
