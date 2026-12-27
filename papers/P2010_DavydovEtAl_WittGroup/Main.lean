/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Center.FullCenterClassification
public import CatLib.FusionCategory.Center.MugerNondegenerate
public import CatLib.FusionCategory.Witt.Anisotropic
public import CatLib.FusionCategory.Witt.Cancellation
public import CatLib.FusionCategory.Witt.Condensation
public import CatLib.FusionCategory.Witt.DeligneProduct

/-! # The Witt group of non-degenerate braided fusion categories

Alexei Davydov, Michael Müger, Dmitri Nikshych and Victor Ostrik (2010). [Source](https://arxiv.org/pdf/1009.2117#page=23)

Classify module categories by Lagrangian algebras and prove existence
and uniqueness of the completely anisotropic representative of a Witt class.

[Paper 20 · scope and proofs](../../docs/papers/Morita.md#p20)
-/

open CatLib

-- Proposition 4.8. Lagrangian algebras in Z(C) classify nonzero
-- indecomposable semisimple C-module categories.
#check FusionCenter.isMugerNondegenerate_center
#check FusionCenter.globalFPDim_center
#check ActionEnd.isFullCenter_algebra
#check ActionEnd.isFullCenter_iff
#check ActionEnd.IsFullCenter.lagrangian
#check SemisimpleModuleModel.fullCenter_iso_iff
#check SemisimpleModuleModel.exists_fullCenter
#check SemisimpleModuleModel.fullCenterEquiv

-- The class of any braided Deligne product is the sum of the two classes.
#check Witt.Product.ofDeligne
#check Witt.Product.add

-- Theorem 5.13. A Witt class has a completely anisotropic representative,
-- unique up to linear braided equivalence.
#check Witt.condensation
#check Witt.exists_anisotropic_reduction
#check Witt.exists_unique_anisotropic
#check Witt.class_eq_iff_stablyEquivalent
