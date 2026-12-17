/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.EtaleClassification
public import CatLib.Models.GradedVec.Twist.EtaleFullCenter
public import CatLib.Models.GradedVec.Twist.EtaleLocalCenter

/-! # On Lagrangian algebras in group-theoretical braided fusion categories

Alexei Davydov and Darren Simmons (2016). [Source](https://arxiv.org/abs/1603.04650v1)

Describe connected étale and Lagrangian algebras in twisted pointed centers over ℂ.

[Paper 25 · scope and proofs](../../docs/papers/Morita.md#p25)
-/

open CatLib

-- Theorem 2.19, Corollary 2.21 and Theorem 3.2. A full support datum
-- gives a Lagrangian algebra and identifies it with a subgroup full center.
#check TwistedGradedVec.connectedEtale_iff_datum
#check TwistedGradedVec.lagrangian_iff_fullSupport
#check TwistedEtaleDatum.fullSupportIsoFullCenter
#check TwistedGradedVec.connectedEtale_condensation
