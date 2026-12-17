/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:23:29 +08:00
-/
import CatLib.FusionCategory.Pointed.MoritaCriterion
import CatLib.FusionCategory.Pointed.ConjugateAlgebra

/-! # Categorical Morita equivalence for group-theoretical categories

Deepak Naidu, [arXiv:math/0605530v2](https://arxiv.org/abs/math/0605530v2).
-/

open CatLib CatLib.TwistedGradedVec CatLib.TwistedGradedVec.SubgroupDatum

-- Theorem 3.4. Count invertibles and test the translated subgroup multiplication.
#print axioms character_count
#print axioms pointed_iff_card_units
#print axioms GroupTheoreticalCategory.card_units
#print axioms GroupTheoreticalCategory.card_units_mul_indices
#print axioms GroupTheoreticalCategory.globalFPDim
#print axioms GroupTheoreticalCategory.pointed_iff
#print axioms SubgroupDatum.translated_cochain
#print axioms Admissible
#print axioms pointed_dual_iff
#print axioms pointed_dual_iff_scalar

-- Corollary 4.3 and Theorem 4.5. Section, crossed product and based ring.
#print axioms normalizerQuotient
#print axioms Admissible.extension
#print axioms ExtensionH2.factor_cocycle
#print axioms ExtensionH2.factor_change
#print axioms Admissible.dualGroup
#print axioms Admissible.dualGroupEquiv
#print axioms Admissible.labels
#print axioms Admissible.degree
#print axioms Admissible.dualCategorification
#print axioms Admissible.dualGrothendieckRing

-- Theorem 4.9. Ratio of the two triple products.
#print axioms Categorification.productBasis
#print axioms Categorification.productScalar
#print axioms Categorification.productScalar_spec
#print axioms Categorification.productScalar_cocycle
#print axioms Categorification.productScalar_equivalence
#print axioms Admissible.dualAssociator
#print axioms Admissible.dualAssociator_cocycle
#print axioms Admissible.dual_equivalence

-- Theorem 5.8 and the criterion for braided equivalence of the centers.
#print axioms morita_iff_dual_group
#print axioms centers_iff_dual_group
