/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TwoCategory.Morita.Actions
public import CatLib.TwoCategory.Morita.Density
public import CatLib.TwoCategory.Morita.Evaluation
public import CatLib.TwoCategory.Morita.IntertwinerEvaluation
public import CatLib.TwoCategory.Morita.Ordered.Balanced
public import CatLib.TwoCategory.Morita.Ordered.Centralizer
public import CatLib.TwoCategory.Morita.Ordered.Comparison
public import CatLib.TwoCategory.Morita.Ordered.External
public import CatLib.TwoCategory.Morita.Ordered.Watts
public import CatLib.TwoCategory.TwoVect.Bimodule.Product
public import CatLib.TwoCategory.TwoVect.Bimodule.Regular
public import CatLib.TwoCategory.TwoVect.Bimodule.Relative
public import CatLib.TwoCategory.TwoVect.Module.Bicategory
public import CatLib.TwoCategory.TwoVect.Module.Lineator

/-! # The Morita Theory of Fusion 2-Categories

Thibault D. Décoppet (2022). [Source](https://arxiv.org/abs/2208.08722)

Identify modifications with bimodule transformations and prove Morita biequivalence for reflective ordered modules.

[Paper 93 · scope and proofs](../../docs/papers/HigherAlgebra.md#p93)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check TwoVect.Algebra.moduleBiequivalence
#check TwoVect.InternalModule.lineator_unique
#check TwoVect.Algebra.regularBimodule
#check TwoVect.RelativeProduct.homEquivalence
#check TwoVect.RelativeProduct.existsUnique_cell
#check TwoVect.InternalBimodule.productRegular
#check Morita.modificationEquiv
#check Morita.evaluationFullyFaithful
#check Morita.Actions.bimodule
#check Morita.tensorEquivalence
#check Morita.generates
#check Morita.bimoduleEvaluationFullyFaithful
#check Morita.bimoduleModificationEquiv
#check Gray.Ordered.relativeIsColimit
#check Gray.Ordered.evaluate_comp
#check Gray.Ordered.wattsBiequivalence
#check Gray.Ordered.wattsEquivariant
#check Gray.Ordered.wattsPseudonat
#check Gray.Ordered.RightAction.modificationUnique
#check Gray.Ordered.morita
#check Gray.Ordered.morita_iff
#check Gray.Ordered.RightAction.doubleCentralizer
