/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:08:35 +08:00
-/
import CatLib.FusionCategory.Center.RepresentationInduction

/-! # The action on Lagrangian subcategories of the untwisted center -/

open CatLib CatLib.TwistedGradedVec CatLib.FusionCenter

#print axioms CentralCondensation.exists_pointedCenter_with_multiplicities
#print axioms HasIndependentAction.exists_marked_center
#print axioms Deequivariantization.functions_faithful
#print axioms Deequivariantization.simple_image_iff_functions
#print axioms Deequivariantization.marked_presentation
#print axioms marked_untwisted_center

-- Equations (25)–(26), Proposition 7.6 and equation (31).
#print axioms BraidedAutEquivClass.finite
#print axioms BraidedAutEquivClass.smul_eq_iff
#print axioms BraidedAutEquivClass.smul_eq_iff_simple
#print axioms ClosedSimpleClasses.IsRibbonLagrangian.smul
#print axioms centerRibbon_positive
#print axioms grassmannian
#print axioms RepCopy
#print axioms canonicalCopy
#print axioms RepCopy.presentation
#print axioms RepCopy.lagrangian
#print axioms RepCopy.marked
#print axioms RepCopy.smul
#print axioms RepCopy.transitive
#print axioms RepCopy.orbit
#print axioms representationOrbit
#print axioms representationOrbit_le
#print axioms representationOrbit_pretransitive
#print axioms RepCopy.stabilizer_index
#print axioms RepCopy.order

-- The canonical algebra and the geometric part of Corollary 7.8.
#print axioms fullSupport_bot_of_unitMultiplicity
#print axioms regularLagrangian_unique
#print axioms canonicalMultiplicity
#print axioms canonicalCopy_multiplicity
#print axioms canonicalCopy_algebra
#print axioms canonicalCopy_support
#print axioms mem_stabilizer_iff
#print axioms grassmannian_subsingleton
#print axioms stabilizer_eq_top

-- Induction, Remark 6.6 and Lemma 6.10.
#print axioms freeInduction_monoidal
#print axioms descend_of_algebra
#print axioms monoidallyIsomorphic_of_forget
#print axioms isInduced_iff
#print axioms canonicalIso
#print axioms induction_image
#print axioms induce_eq_iff
#print axioms induce_comp
#print axioms induce_eq_one_iff
#print axioms induce_id
#print axioms induce_injective
#print axioms mem_stabilizer_iff_induced
