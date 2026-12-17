/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Centralizer
public import CatLib.TensorCategory.Crossed.Gauging
public import CatLib.TensorCategory.Crossed.ModularGauging
public import CatLib.TensorCategory.Equivariantization.Adjunction

/-! # On G-equivariant modular categories

Alexander Kirillov Jr. (2004). [Source](https://arxiv.org/abs/math/0401119v1)

Construct the gauged braiding and test modularity for supplied ribbons using faithfulness and neutral modularity.

[Paper 63 · scope and proofs](../../docs/papers/Symmetry.md#p63)
-/

open CatLib

-- Theorems 3.9 and 3.11. The crossed braiding followed by equivariance
-- gives the orbifold braiding. Orbit induction is both adjoints to restriction.
#check CrossedBraiding.gaugedFusion
#check CrossedBraiding.gauging_hom
#check EquivariantObject.inductionAdjunction
#check EquivariantObject.coinductionAdjunction
-- Modular test for the ordinary categories of §10 with supplied ribbons.
#check CrossedBraiding.gauging_modular_iff
