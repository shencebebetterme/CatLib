/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:46:24 +08:00
-/
import CatLib.Models.GradedVec.Twist.DoubleLagrangianSubcategories
import CatLib.Models.GradedVec.Twist.DoubleEquivalenceCriterion
import CatLib.FusionCategory.Pointed.GroupCriterion
import CatLib.Models.GradedVec.Twist.LagrangianIntersection

/-! # Lagrangian subcategories and braided tensor equivalences of twisted quantum doubles of finite groups

Deepak Naidu and Dmitri Nikshych, [arXiv:0705.0665v2](https://arxiv.org/abs/0705.0665v2).
-/

open CatLib CatLib.TwistedGradedVec CatLib.TwistedGradedVec.SubgroupDatum

-- Pivotal normalization over the ground field.
#print axioms pivotal_of_tensor_simples_over
#print axioms pointed_spherical_over
#print axioms normalizedPivot_simple
#print axioms centerRibbon_modular
#print axioms centerDimension_eq_sum
#print axioms TwistedDouble.quantumDim_eq_finrank
#print axioms TwistedDouble.twistScalar_label

-- Theorems 1.1 and 1.2. The trivial cocycle is included.
#print axioms DoubleTriple.Alternating
#print axioms TwistedDouble.subcategoryClassification
#print axioms TwistedDouble.subcategoryClassification_centralizer
#print axioms DoubleTriple.regular_support
#print axioms twist_on_flux
#print axioms DoubleTriple.lagrangian_iff
#print axioms DoubleTriple.lagrangianClassification
#print axioms TwistedDouble.IsLagrangian
#print axioms TwistedDouble.isLagrangian_iff_dimension
#print axioms TwistedDouble.isLagrangian_iff
#print axioms TwistedDouble.lagrangianClassification

-- Equation (6), then Theorem 1.3. Pass to actual module classes.
#print axioms IsSubgroupAlgebraCochain.boundary_inv
#print axioms IsSubgroupAlgebraCochain.commutator_mul
#print axioms IsSubgroupAlgebraCochain.rescaling_iff_commutator
#print axioms exists_cochain_of_alternating
#print axioms SubgroupDatum.pairing_translate
#print axioms SubgroupDatum.iso_iff_pairing
#print axioms SubgroupDatum.pairing_invariant_iff
#print axioms Admissible.triple
#print axioms Admissible.alternating
#print axioms Admissible.triple_eq_iff
#print axioms exists_admissible
#print axioms SemisimpleModuleModel.HasPointedDual
#print axioms SemisimpleModuleModel.hasPointedDual_iff
#print axioms SubgroupDatum.model_pointed_iff
#print axioms PointedDualClasses.alternatingEquiv
#print axioms TwistedDouble.pointedDualEquiv
#print axioms TwistedDouble.pointedDualEquiv_model

-- Theorem 1.4 and Corollary 1.5.
#print axioms categoricallyMoritaEquivalent_iff_equivalentCenters
#print axioms TwistedDouble.braided_iff_morita
#print axioms pointed_dual_iff_scalar
#print axioms Admissible.dualGroup
#print axioms Admissible.dualAssociator
#print axioms TwistedDouble.braided_iff_dual_group
#print axioms Naidu.Criterion
#print axioms morita_iff_coset
#print axioms doubles_iff_coset

-- Introduction, p. 2. The intersection with the canonical Lagrangian is Rep(G/H).
#print axioms DoubleTriple.fluxTriple_iff
#print axioms DoubleTriple.one_B
#print axioms DoubleTriple.charge_iff
#print axioms DoubleTriple.intersection_iff
#print axioms DoubleTriple.quotientLines_faithful
#print axioms DoubleTriple.hasFlux_iff_map
#print axioms DoubleTriple.quotientLines_neutral
#print axioms DoubleTriple.centralizes_quotient
#print axioms DoubleTriple.quotient_image
#print axioms DoubleTriple.intersection_image
#print axioms TwistedDouble.canonical_isLagrangian
#print axioms TwistedDouble.canonical_intersection

-- The classification uses the given coefficient field throughout.
noncomputable example {k G : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {ω : G → G → G → kˣ} (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω) :
    letI := TwistedDouble.repBraidedFusion h n
    {P : DoubleTriple ω // P.Alternating} ≃
      {S : ClosedSimpleClasses k (TwistedDouble.Rep h n) // TwistedDouble.IsLagrangian h n S} :=
  TwistedDouble.lagrangianClassification h n
