/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:52:30 +08:00
-/
module

public import CatLib.GroupTheory.SymmetricPicard
public import papers.P20120201_Davydov_Nikshych_PicardCrossedModule.Cokernel

/-! # The Picard crossed module of a braided tensor category

Alexei Davydov and Dmitri Nikshych, [arXiv:1202.0061](https://arxiv.org/abs/1202.0061).
-/

open CatLib PointedPicard

-- Definition 3.8 and general consequences of the two identities.
#check CrossedModule
#check CrossedModule.ker_central
#check CrossedModule.range_normal

-- Equations (69)–(71), Proposition 5.11 and the multiplication in Proposition 5.12.
#check PointedPicard.double
#check PointedPicard.pairing
#check PointedPicard.negative
#check PointedPicard.double_negative
#check PointedPicard.fixed
#check PointedPicard.coordinates
#check PointedPicard.admissible
#check PointedPicard.Admissible.polarize
#check PointedPicard.Admissible.bijective
#check PointedPicard.parameters
#check PointedPicard.shift_mul

-- Remarks 5.13, 5.15 and Example 5.16(i).
#check PointedPicard.shift_inv
#check PointedPicard.Pair.formula
#check PointedPicard.pairEquiv
#check PointedPicard.boundary_bijective

-- Example 5.16(ii) and the corrected alternatives in (iii).
#check ScalarCocycle.alternatingEquiv
#check exists_sign_lift
#check sign_lift_at
#check CharacteristicPairing.kernelEquiv
#check CharacteristicPairing.trivial_of_square
#check CharacteristicPairing.split_iff
#check parity_direct_factor
#check CharacteristicPairing.extraEquiv
#check PointedPicard.symmetricEquiv
#check PointedPicard.symmetric_square
#check PointedPicard.symmetric_nonsquare
#check PointedPicard.symmetric_iff

-- §5.4. Equations (85)–(87) and the crossed module identities.
#check PointedPicard.on_negative
#check PointedPicard.boundary_apply
#check PointedPicard.lift_double
#check PointedPicard.shift_action
#check PointedPicard.equivariant
#check PointedPicard.peiffer
#check PointedPicard.crossedModule

-- Proposition 5.17.
#check PointedPicard.fixes_radical
#check PointedPicard.ker_iff
#check PointedPicard.shift_radical
#check PointedPicard.shift_induce
#check PointedPicard.induce_injective
#check PointedPicard.mem_induce_iff
#check PointedPicard.radical_range
#check PointedPicard.radicalEquiv

-- The pointed cokernel and a counterexample to Proposition 5.18.
#check PointedPicard.onRadical
#check PointedPicard.cokernelAction
#check PointedPicard.lift_section
#check PointedPicard.shear
#check PointedPicard.split_image
#check PointedPicard.cokernelAction_injective
#check DavydovNikshych.nondegenerate
#check DavydovNikshych.radical_eq
#check DavydovNikshych.tannakian
#check DavydovNikshych.nontrivial_hom
#check DavydovNikshych.faithful
#check DavydovNikshych.no_isomorphism
#check DavydovNikshych.counterexample
