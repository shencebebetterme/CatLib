/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:23:27 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.MoritaCriterion
public import CatLib.FusionCategory.Pointed.ConjugateAlgebra

/-! # Categorical Morita equivalence for group-theoretical categories

Deepak Naidu, [arXiv:math/0605530v2](https://arxiv.org/abs/math/0605530v2).
-/

open CatLib CatLib.TwistedGradedVec CatLib.TwistedGradedVec.SubgroupDatum

-- Theorem 3.4. Count invertibles and test the translated subgroup multiplication.
#check character_count
#check pointed_iff_card_units
#check GroupTheoreticalCategory.card_units
#check GroupTheoreticalCategory.card_units_mul_indices
#check GroupTheoreticalCategory.globalFPDim
#check GroupTheoreticalCategory.pointed_iff
#check SubgroupDatum.translated_cochain
#check Admissible
#check pointed_dual_iff
#check pointed_dual_iff_scalar

-- Corollary 4.3 and Theorem 4.5. Section, crossed product and based ring.
#check normalizerQuotient
#check Admissible.extension
#check ExtensionH2.factor_cocycle
#check ExtensionH2.factor_change
#check Admissible.dualGroup
#check Admissible.dualGroupEquiv
#check Admissible.labels
#check Admissible.degree
#check Admissible.dualCategorification
#check Admissible.dualGrothendieckRing

-- Theorem 4.9. Ratio of the two triple products.
#check Categorification.productBasis
#check Categorification.productScalar
#check Categorification.productScalar_spec
#check Categorification.productScalar_cocycle
#check Categorification.productScalar_equivalence
#check Admissible.dualAssociator
#check Admissible.dualAssociator_cocycle
#check Admissible.dual_equivalence

-- Theorem 5.8 and the criterion for braided equivalence of the centers.
#check morita_iff_dual_group
#check centers_iff_dual_group
