/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:08:32 +08:00
-/
module

public import CatLib.FusionCategory.Center.RepresentationInduction

/-! # Categorical Lagrangian Grassmannians and Brauer-Picard groups of pointed fusion categories

Dmitri Nikshych and Brianna Riepel, [arXiv:1309.5026v2](https://arxiv.org/abs/1309.5026v2).
-/

open CatLib CatLib.TwistedGradedVec CatLib.FusionCenter

-- Remark 7.5. Detect the associator and remember the representation image.
#check module_count_lt_of_twist
#check morita_untwisted_iff
#check equivalent_of_morita_untwisted
#check CentralCondensation.exists_pointedCenter_with_multiplicities
#check HasIndependentAction.exists_marked_center
#check Deequivariantization.functions_faithful
#check Deequivariantization.simple_image_iff_functions
#check Deequivariantization.marked_presentation
#check marked_untwisted_center

-- Equations (25)–(26), Proposition 7.6 and equation (31).
#check BraidedAutEquivClass.finite
#check BraidedAutEquivClass.smul_eq_iff
#check BraidedAutEquivClass.smul_eq_iff_simple
#check ClosedSimpleClasses.IsRibbonLagrangian.smul
#check centerRibbon_positive
#check grassmannian
#check RepCopy
#check canonicalCopy
#check RepCopy.presentation
#check RepCopy.lagrangian
#check RepCopy.marked
#check RepCopy.smul
#check RepCopy.transitive
#check RepCopy.orbit
#check representationOrbit
#check representationOrbit_le
#check representationOrbit_pretransitive
#check RepCopy.stabilizer_index
#check RepCopy.order

-- The canonical algebra and the geometric part of Corollary 7.8.
#check fullSupport_bot_of_unitMultiplicity
#check regularLagrangian_unique
#check canonicalMultiplicity
#check canonicalCopy_multiplicity
#check canonicalCopy_algebra
#check canonicalCopy_support
#check mem_stabilizer_iff
#check grassmannian_subsingleton
#check stabilizer_eq_top

-- Induction, Remark 6.6 and Lemma 6.10.
#check freeInduction_monoidal
#check descend_of_algebra
#check monoidallyIsomorphic_of_forget
#check isInduced_iff
#check canonicalIso
#check induction_image
#check induce_eq_iff
#check induce_comp
#check induce_eq_one_iff
#check induce_id
#check induce_injective
#check mem_stabilizer_iff_induced
