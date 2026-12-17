/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TwoCategory.Local.Evaluation
public import CatLib.TwoCategory.Local.Loops
public import CatLib.TwoCategory.Local.Modularity
public import CatLib.TwoCategory.Local.Rank
public import CatLib.TwoCategory.Local.TwoVect.Basic
public import CatLib.TwoCategory.Local.TwoVect.Bicategory
public import CatLib.TwoCategory.Local.TwoVect.Classes
public import CatLib.TwoCategory.Local.TwoVect.Comparison
public import CatLib.TwoCategory.Local.TwoVect.Regular
public import CatLib.TwoCategory.Local.TwoVect.Transport

/-! # Braided Picard groups and graded extensions of braided tensor categories

Alexei Davydov and Dmitri Nikshych (2020). [Source](https://arxiv.org/abs/2006.08022)

Construct braided module categories and identify regular local endomorphisms with the Müger center.

[Paper 99 · scope and proofs](../../docs/papers/HigherCondensation.md#p99)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check TwoVect.rightPresentation
#check TwoVect.ActionIso.induced_left
#check TwoVect.ActionIso.laws_iff
#check TwoVect.actionBraidingEquiv
#check TwoVect.BraidedModCat.bicategory
#check TwoVect.BraidedModCat.forgetFullyFaithful
#check TwoVect.BraidedModCat.regularBraiding
#check TwoVect.BraidedModCat.regular_σ
#check TwoVect.ActionIso.laws_of_jointly_faithful
#check TwoVect.ActionIso.pullback_laws
#check TwoVect.BraidedModCat.liftEquivalence
#check TwoVect.BraidedModCat.orbitEquiv
#check TwoVect.BraidedModCat.orbitEquiv_eq
#check TwoVect.BraidedModCat.regularHom
#check TwoVect.BraidedModCat.regularLoops
#check TwoVect.BraidedModCat.simpleLoops
#check TwoVect.BraidedModCat.symmetricLabels
