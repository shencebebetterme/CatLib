module

public import CatLib.FusionCategory.Center.ProjectiveGalois
public import CatLib.FusionCategory.Center.WindingOne

/-! # Congruence Property In Conformal Field Theory

Chongying Dong, Xingjun Lin and Siu-Hung Ng (2012). [Source](https://arxiv.org/abs/1201.6644v7)

Prove squared Galois symmetry for centers and for ratios of twists in the general modular case.

[Paper 12 · scope and proofs](../../docs/papers/Modular.md#p12)
-/

open CatLib CatLib.FusionCenter

-- Lemma 4.2 and the projective part of Theorem II(iii). The same
-- permutation on Hopf characters controls `σ²(t i / t j)`.
#check centerSquaredTwistSymmetry
#check ribbon_galois_twist_ratios
