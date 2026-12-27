/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Modular.AlgebraicGaussSums
public import CatLib.ModularFunctor.GradedBlowup
public import CatLib.ModularFunctor.SpinIsometry
public import CatLib.ModularFunctor.SurfaceInvariants
public import CatLib.ModularFunctor.TorusSurgery
public import CatLib.ModularFunctor.CyclicSurgery

/-! # Invariants of 3-manifolds via link polynomials and quantum groups

N. Reshetikhin and V. G. Turaev (1991). [Source](https://doi.org/10.1007/BF01239527)

Show that the surgery normalization cancels the factors for either sign of a framed unknot insertion.

[Paper 70 · scope and proofs](../../docs/papers/Topology.md#p70)
-/

open CatLib CatLib.FusionCenter CatLib.ModularFunctor

-- First Kirby move at the level of the surgery normalization.
#check positive_mul_negativeGaussSum
#check surgeryScalar_split
#check surgeryScalar_blowup

-- Application to the cyclic pointed model of Murakami, Ohtsuki and Okada.
-- These statements concern linking matrices and their categorical colour sums.
#check linkingGaussSum_reorient
#check linkingGaussSum_slide
#check linkingGaussSum_eq_of_stable_congr
#check CyclicSurgery.modular_of_labels
#check CyclicSurgery.pointedColourSum_eq
#check CyclicSurgery.linkingGaussSum_eq_pointedColourSum

-- Graded variants of the scalar calculation. Arbitrary modular categories
-- give the blow-up factors. The full matrix sum uses dimension-one data.
#check GradedSurgery.gaussSector_support
#check GradedSurgery.graded_blowup
#check GradedSurgery.pointed_decomposition
#check GradedSurgery.cohomological_decomposition
#check GradedSurgery.sign_decomposition

-- Integral presentations with isometric torsion pairings and equal free
-- ranks admit a matching of characteristic degrees preserving the scalar.
#check Matrix.PresentsLinkingPairing.stable_congruence
#check GradedSurgery.surgerySector_congruence
#check GradedSurgery.surgerySector_stabilization
#check GradedSurgery.match_of_pointed_isometry
#check GradedSurgery.match_spin_of_isometry
