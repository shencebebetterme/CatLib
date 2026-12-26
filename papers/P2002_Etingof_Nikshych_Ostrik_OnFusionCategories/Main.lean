/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.Categorifications
public import CatLib.FusionCategory.Finiteness.MultifusionRealizations
public import CatLib.FusionCategory.Finiteness.MultifusionTargets
public import CatLib.FusionCategory.Rigidity.SecondVanishing
public import CatLib.FusionCategory.Rigidity.ThirdVanishing

/-! # On fusion categories

Pavel Etingof, Dmitri Nikshych and Viktor Ostrik (2002). [Source](https://arxiv.org/abs/math/0203060v11)

Prove formal rigidity and finiteness of categorifications and tensor functors up to equivalence.

[Paper 27 · scope and proofs](../../docs/papers/Fusion.md#p27)
-/

open CatLib CatLib.DavydovYetter

-- Theorems 2.28, 2.30 and 2.31. The first maps give formal rigidity
-- in the fusion case. The finiteness statements permit nonsimple units.
#check FormalAssociator.rigidity
#check tensor_formal_rigidity
#check Categorification.finite_categorifications
#check Categorification.finite_multifusion_categorifications
#check Categorification.finite_based_multifusion_family
#check Categorification.SemisimpleModel.finite_classes
#check finite_tensorFunctors_to_multifusion
