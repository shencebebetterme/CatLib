/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.ModularGauging
public import CatLib.TensorCategory.Equivariantization.Dimension

/-! # On Gauging Symmetry of Modular Categories

Shawn X. Cui, César Galindo, Julia Yael Plavnik and Zhenghan Wang (2016). [Source](https://arxiv.org/abs/1510.03475v3)

Gauging a faithful extension multiplies global FP dimension by the square of the group order and preserves and reflects weak integrality.

[Paper 64 · scope and proofs](../../docs/papers/Symmetry.md#p64)
-/

open CatLib

-- Theorem 2(2)–(3). For a faithful grading, `FPdim(Cᴳ) = |G|² FPdim(C₁)`.
-- Both sides are weakly integral simultaneously.
#check EquivariantObject.globalFPDim
#check FusionGrading.faithful_iff_equivariant_globalFPDim
#check FusionGrading.equivariant_weaklyIntegral_iff
