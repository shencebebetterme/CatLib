/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Center.FactorizableCriterion
public import CatLib.Modular.MugerCriterion
public import CatLib.TensorCategory.Center.TransparentObjects

/-! # Non-degeneracy conditions for braided finite tensor categories

Kenichi Shimizu (2016). [Source](https://arxiv.org/abs/1602.06534v2)

Derive a trivial Müger center from factorization without semisimplicity. The converse here is for fusion categories.

[Paper 04 · scope and proofs](../../docs/papers/Modular.md#p04)
-/

open CatLib CatLib.FusionCenter

-- Theorem 1.1, (2) ⇒ (4) even without semisimplicity.
#check DeligneTensorProduct.jointlyEpic_of_swap
#check DeligneTensorProduct.sum_of_swap
#check trivialMuger_of_fullyFaithful
#check trivialMuger_of_factorizable
-- Theorem 4.2, (2) ↔ (4) in the fusion case. The canonical functor
-- `C ⊠ Cʳᵉᵛ ⥤ Z(C)` is an equivalence exactly for trivial Müger center.
#check isFactorizable_iff_muger
#check RibbonStructure.isModular_iff_isMugerNondegenerate_over
