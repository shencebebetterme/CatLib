/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Center.ProjectiveGalois
public import CatLib.FusionCategory.Center.WindingOne
public import CatLib.Modular.LinearGalois

/-! # Congruence Property In Conformal Field Theory

Chongying Dong, Xingjun Lin and Siu-Hung Ng (2012). [Source](https://arxiv.org/abs/1201.6644v7)

Prove squared Galois symmetry for centers and for normalized twists of general complex modular categories.

[Paper 12 · scope and proofs](../../docs/papers/Modular.md#p12)
-/

open CatLib CatLib.FusionCenter

-- Lemma 4.2 and Theorem II(iii). The same
-- permutation on Hopf characters controls `σ²(t i / t j)`.
#check centerSquaredTwistSymmetry
#check ribbon_galois_twist_ratios
#check ribbon_galois_normalized_twists
#check squaredGaloisSymmetry
