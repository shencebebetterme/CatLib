/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:01:54 +08:00
-/
module

public import CatLib.FusionCategory.Pointed.BraidImage
public import CatLib.Models.GradedVec.Twist.Braid.Trivial

/-! # Etingof, Rowell and Witherspoon, Braid group representations from twisted quantum doubles of finite groups -/

open CatLib CatLib.ArtinBraid CatLib.TwistedBraid

-- §2. The braid actions and their transport.
#check GroupOn
#check endpointPerm
#check rep
#check pureRep
#check PropertyF
#check map_rep
#check map_kernel
#check PropertyF.of_faithful
#check range_quotient

-- §3. The twisted double in its center realization.
#check TwistedGradedVec.centralTransport_pure
#check TwistedGradedVec.centralTransport_comp
#check strand_surjective
#check send_braid
#check send_last
#check pack_induction
#check pack_ext

-- §4. The monomial model and the degree-three case of Lemma 4.3.
#check TwistedBraid.monomial
#check word_card
#check prime_to_char
#check TwistedBraid.step
#check run_fst
#check ends_eq_one
#check send_generator
#check IsAssociatorCocycle.exists_torsion_representative
#check phase_torsion
#check TwistedBraid.compute
#check TwistedBraid.kernel
#check TwistedBraid.reduction

-- Theorem 4.2, including the endpoint issue for the stronger assertion.
#check TwistedBraid.propertyF
#check TwistedBraid.bound
#check monomial_bound
#check swap_ne_id
#check two_strands
#check singleton_monomial
#check trivial_counterexample

-- Corollary 4.4.
#check IsGroupTheoreticalFusion.center_propertyF
#check IsGroupTheoreticalFusion.propertyF

-- Theorem 4.5 via successive central quotients.
#check run_project
#check run_rebase
#check run_iterate
#check central_period
#check pure_period
#check model_period
#check model_pure_period
#check pure_iff
#check pure_pGroup
