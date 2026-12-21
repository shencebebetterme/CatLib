/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:46:22 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleLagrangianSubcategories
public import CatLib.Models.GradedVec.Twist.DoubleEquivalenceCriterion
public import CatLib.FusionCategory.Pointed.GroupCriterion
public import CatLib.Models.GradedVec.Twist.LagrangianIntersection

/-! # Lagrangian subcategories and braided tensor equivalences of twisted quantum doubles of finite groups

Deepak Naidu and Dmitri Nikshych, [arXiv:0705.0665v2](https://arxiv.org/abs/0705.0665v2).
-/

open CatLib CatLib.TwistedGradedVec CatLib.TwistedGradedVec.SubgroupDatum

-- Pivotal normalization over the ground field.
#check pivotal_of_tensor_simples_over
#check pointed_spherical_over
#check normalizedPivot_simple
#check centerRibbon_modular
#check centerDimension_eq_sum
#check TwistedDouble.quantumDim_eq_finrank
#check TwistedDouble.twistScalar_label

-- Theorems 1.1 and 1.2. The trivial cocycle is included.
#check DoubleTriple.Alternating
#check TwistedDouble.subcategoryClassification
#check TwistedDouble.subcategoryClassification_centralizer
#check DoubleTriple.regular_support
#check twist_on_flux
#check DoubleTriple.lagrangian_iff
#check DoubleTriple.lagrangianClassification
#check TwistedDouble.IsLagrangian
#check TwistedDouble.isLagrangian_iff_dimension
#check TwistedDouble.isLagrangian_iff
#check TwistedDouble.lagrangianClassification

-- Equation (6), then Theorem 1.3. Pass to actual module classes.
#check IsSubgroupAlgebraCochain.boundary_inv
#check IsSubgroupAlgebraCochain.commutator_mul
#check IsSubgroupAlgebraCochain.rescaling_iff_commutator
#check exists_cochain_of_alternating
#check SubgroupDatum.pairing_translate
#check SubgroupDatum.iso_iff_pairing
#check SubgroupDatum.pairing_invariant_iff
#check Admissible.triple
#check Admissible.alternating
#check Admissible.triple_eq_iff
#check exists_admissible
#check SemisimpleModuleModel.HasPointedDual
#check SemisimpleModuleModel.hasPointedDual_iff
#check SubgroupDatum.model_pointed_iff
#check PointedDualClasses.alternatingEquiv
#check TwistedDouble.pointedDualEquiv
#check TwistedDouble.pointedDualEquiv_model

-- Theorem 1.4 and Corollary 1.5.
#check categoricallyMoritaEquivalent_iff_equivalentCenters
#check TwistedDouble.braided_iff_morita
#check pointed_dual_iff_scalar
#check Admissible.dualGroup
#check Admissible.dualAssociator
#check TwistedDouble.braided_iff_dual_group
#check Naidu.Criterion
#check morita_iff_coset
#check doubles_iff_coset

-- Introduction, p. 2. The intersection with the canonical Lagrangian is Rep(G/H).
#check DoubleTriple.fluxTriple_iff
#check DoubleTriple.one_B
#check DoubleTriple.charge_iff
#check DoubleTriple.intersection_iff
#check DoubleTriple.quotientLines_faithful
#check DoubleTriple.hasFlux_iff_map
#check DoubleTriple.quotientLines_neutral
#check DoubleTriple.centralizes_quotient
#check DoubleTriple.quotient_image
#check DoubleTriple.intersection_image
#check TwistedDouble.canonical_isLagrangian
#check TwistedDouble.canonical_intersection
