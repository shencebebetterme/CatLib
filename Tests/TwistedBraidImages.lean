/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:01:55 +08:00
-/
module

import CatLib.FusionCategory.Pointed.BraidImage
import CatLib.Models.GradedVec.Twist.Braid.Trivial

/-! # Etingof, Rowell and Witherspoon, Braid group representations from twisted quantum doubles of finite groups -/

open CatLib CatLib.ArtinBraid CatLib.TwistedBraid

-- §2. The braid actions and their transport.
#print axioms GroupOn
#print axioms endpointPerm
#print axioms rep
#print axioms pureRep
#print axioms PropertyF
#print axioms map_rep
#print axioms map_kernel
#print axioms PropertyF.of_faithful
#print axioms range_quotient

-- §3. The twisted double in its center realization.
#print axioms TwistedGradedVec.centralTransport_pure
#print axioms TwistedGradedVec.centralTransport_comp
#print axioms strand_surjective
#print axioms send_braid
#print axioms send_last
#print axioms pack_induction
#print axioms pack_ext

-- §4. The monomial model and the degree-three case of Lemma 4.3.
#print axioms TwistedBraid.monomial
#print axioms word_card
#print axioms prime_to_char
#print axioms TwistedBraid.step
#print axioms run_fst
#print axioms ends_eq_one
#print axioms send_generator
#print axioms IsAssociatorCocycle.exists_torsion_representative
#print axioms phase_torsion
#print axioms TwistedBraid.compute
#print axioms TwistedBraid.kernel
#print axioms TwistedBraid.reduction

-- Theorem 4.2, including the endpoint issue for the stronger assertion.
#print axioms TwistedBraid.propertyF
#print axioms TwistedBraid.bound
#print axioms monomial_bound
#print axioms swap_ne_id
#print axioms two_strands
#print axioms singleton_monomial
#print axioms trivial_counterexample

-- Corollary 4.4.
#print axioms IsGroupTheoreticalFusion.center_propertyF
#print axioms IsGroupTheoreticalFusion.propertyF

-- Theorem 4.5 via successive central quotients.
#print axioms run_project
#print axioms run_rebase
#print axioms run_iterate
#print axioms central_period
#print axioms pure_period
#print axioms model_period
#print axioms model_pure_period
#print axioms pure_iff
#print axioms pure_pGroup

-- Neither the Hom universe nor the object universe is tied to that of k.
example {k C : Type*} [Field k] [IsAlgClosed k] [CategoryTheory.Category C]
    [FusionCategory k C] [CategoryTheory.BraidedCategory C] (h : IsGroupTheoreticalFusion k C) :
    ArtinBraid.PropertyF C := h.propertyF
