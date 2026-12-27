/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module
public import CatLib.Modular.PrimePowerLift
public import CatLib.Modular.ReductionLevel

public import CatLib.FusionCategory.Center.ProjectiveGalois
public import CatLib.FusionCategory.Center.WindingOne
public import CatLib.Modular.LinearGalois

/-! # Congruence Property In Conformal Field Theory

Chongying Dong, Xingjun Lin and Siu-Hung Ng (2012). [Source](https://arxiv.org/abs/1201.6644v7)

Compute the exact congruence level of every linear lift, its field of
definition, and the bound by twelve times the projective level. Prove
squared Galois symmetry for centers and normalized twists over ℂ.

[Paper 12 · scope and proofs](../../docs/papers/Modular.md#p12)
-/

open CatLib CatLib.FusionCenter

-- Theorem II(i–ii), using inverse twists for translation.
#check card_ribbon_linearLifts
#check ribbon_linearLift_level_dvd
#check ribbon_linearLift_order_dvd
#check ribbon_linearLift_gamma_le_ker_iff
#check ribbon_linearLift_range
#check ribbon_linearLift_mem_adjoin
#check ribbon_linearLift_model

-- Lemma 4.2 and Theorem II(iii). The same
-- permutation on Hopf characters controls `σ²(t i / t j)`.
#check centerSquaredTwistSymmetry
#check ribbon_galois_twist_ratios
#check ribbon_galois_normalized_twists
#check squaredGaloisSymmetry

-- Consequences for the integral model at this exact level.
#check ribbon_linearLift_integral_model
#check ribbon_linearLift_mem_integralAway
#check ribbon_linearLift_hermitian_model
#check ribbon_linearLift_free_of_prime_power
#check ribbon_linearLift_reduction_level
