/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:23:31 +08:00
-/
module

public import CatLib.BraidGroup.LawrenceKrammer.WeightTwo.Integral
public import CatLib.BraidGroup.LawrenceKrammer.WeightTwo.Restriction

public import CatLib.BraidGroup.LawrenceKrammer.Homology.Comparison

public import CatLib.BraidGroup.LawrenceKrammer.Homology.Leray.FreeRank

public import CatLib.BraidGroup.Configuration.StrandHomotopy
public import CatLib.BraidGroup.Configuration.ClassifyingSpace

public import CatLib.BraidGroup.Configuration.Presentation
public import CatLib.BraidGroup.Configuration.Strands

public import CatLib.BraidGroup

/-! # Braid groups

The classical and dual positive monoids give normal forms on the same Artin
group. Its order can also be used to decide equality directly on words.
-/

open CatLib

-- Actions, torsion and order
#check ArtinBraid.artinRepresentation_faithful
#check ArtinBraid.GroupOn.pow_ne_one
#check ArtinBraid.GroupOn.dehornoy_word_problem
#check ArtinBraid.GroupOn.dehornoy_not_right_invariant
#check ArtinBraid.primrecPred_word_isConj
#check ArtinBraid.Pure.combing_magnus_biOrdering
#check ArtinBraid.Pure.positive_pure_wellOrdered
#check ArtinBraid.Pure.exists_lieEquiv_lowerCentralGraded
#check ArtinBraid.vassiliev_invariants_separate_braids

-- Positive monoids and normal forms
#check ArtinBraid.existsUnique_greedy_normal_form
#check ArtinBraid.existsUnique_left_canonical_form
#check ArtinBraid.squareHom_injective

-- Linear representations and traces
#check LawrenceKrammer.braidGroup_linear
#check Burau.exists_ne_one_rowReducedBurau_eq_one
#check Burau.reducedMat_quadratic
#check HeckeAlgebra.existsUnique_isMarkovTrace

-- Universal finite-type invariants
#check CatLib.ArtinBraid.magnus_universal_vassiliev
#check CatLib.ArtinBraid.magnus_injective
#check CatLib.ArtinBraid.exists_magnus_mul_ne

-- Diagram quotients, their generic simple objects and the Markov moves
#check CatLib.generic_semisimple_classification_bmw_hecke_temperleyLieb
#check CatLib.LawrenceKrammer.isIrreducible_and_summand_bmw
#check CatLib.BMW.exists_isMarkovFamily_complex
#check CatLib.YangBaxter.EnhancedYangBaxterOperator.invariant_eq_of_markovEquiv

-- Traces on the BMW and Hecke towers
#check CatLib.BMWAlgebra.existsUnique_markovTrace
#check CatLib.BMWAlgebra.IsMarkovFamily.invariant_eq_of_markovEquiv
#check CatLib.Homfly.SkeinAlgebra.exists_positive_markovTrace
#check CatLib.HeckeAlgebra.ocneanuInvariant_eq_of_markovEquiv
#check CatLib.HeckeAlgebra.ocneanuInvariant_skein

-- Positivity, simple modules and branching at roots of unity
#check CatLib.HeckeAlgebra.markovTrace_positive_of_root
#check CatLib.HeckeAlgebra.Wenzl.reducedTrace_faithful
#check CatLib.HeckeAlgebra.Wenzl.existsUnique_simple
#check CatLib.HeckeAlgebra.Wenzl.exists_restriction

-- Automatic structures and a RAM algorithm for the word problem
#check CatLib.ArtinBraid.isBiautomatic_braidGroup
#check CatLib.ArtinBraid.word_problem_quadratic_time

-- The second highest-weight space of the tensor power of a Verma module
#check CatLib.LawrenceKrammer.WeightTwo.pairEquiv_intertwines
#check CatLib.LawrenceKrammer.WeightTwo.faithful_tensor_action

-- Configuration spaces and geometric braids
#check CatLib.PlaneConfiguration.artinEquiv
#check CatLib.PlaneConfiguration.artinEquiv_generator
#check CatLib.PlaneConfiguration.halfTwists_generate
#check CatLib.PlaneConfiguration.noncommutative
#check CatLib.PlaneConfiguration.strandMulEquiv
#check CatLib.PlaneConfiguration.exists_graph

-- Geometric deformation, asphericity and pure braid combing
#check CatLib.PlaneConfiguration.mkClass_eq_iff_deforms
#check CatLib.PlaneConfiguration.ordered_classifies_pure
#check CatLib.PlaneConfiguration.unordered_classifies_artin
#check CatLib.PlaneConfiguration.exists_semidirect
#check CatLib.PlaneConfiguration.existsUnique_strand_factors

-- Lawrence homology of the cover over standard punctures
#check CatLib.DiscBraid.coverHomologyRep
#check CatLib.DiscBraid.Leray.free_rank_coverHomology_standardPunctures

-- Lawrence–Krammer matrices on the geometric homology representation
#check CatLib.DiscBraid.coverHomologyRep_halfTwist
#check CatLib.DiscBraid.coverHomologyRep_toMatrix
#check CatLib.DiscBraid.coverHomologyRep_injective
#check CatLib.DiscBraid.artinEquivDisc
#check CatLib.DiscBraid.artinEquivDisc_generator

-- Comparison with the second highest-weight space of Verma tensor powers
#check CatLib.LawrenceKrammer.WeightTwo.lkb_equiv_highestWeight
#check CatLib.LawrenceKrammer.WeightTwo.quantumEmbedding_comp
