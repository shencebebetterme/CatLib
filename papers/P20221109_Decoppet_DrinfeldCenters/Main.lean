/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TwoCategory.Center.Action
public import CatLib.TwoCategory.Center.Balanced
public import CatLib.TwoCategory.Center.Bitorsor
public import CatLib.TwoCategory.Center.Comparison
public import CatLib.TwoCategory.Center.Composition
public import CatLib.TwoCategory.Center.Extension
public import CatLib.TwoCategory.Center.Invariance
public import CatLib.TwoCategory.Center.Prism
public import CatLib.TwoCategory.Morita.Ordered.Center.Drinfeld
public import CatLib.TwoCategory.Morita.Ordered.Center.Gray
public import CatLib.TwoCategory.Morita.Ordered.Center.Invariance

/-! # Drinfeld Centers and Morita Equivalence Classes of Fusion 2-Categories

Thibault D. Décoppet (2022). [Source](https://arxiv.org/abs/2211.04917)

Recover the scalar center from bimodule endofunctors and transport braided centers by bitorsors and ordered Morita equivalences. See also [connectedness and Witt equivalence](../../docs/papers/Structural.md#p106).

[Paper 97 · scope and proofs](../../docs/papers/HigherCenters.md#p97)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check HigherCenter.moduleCoordinates
#check HigherCenter.mapCoordinates
#check HigherCenter.modification_iff
#check HigherCenter.prism
#check HigherCenter.modificationEquiv
#check HigherCenter.relativeComparison
#check HigherCenter.centerComparison
#check HigherCenter.endRoundTrip
#check HigherCenter.centerRoundTrip
#check HigherCenter.centerToEnd
#check HigherCenter.toEnd_unit
#check HigherCenter.toEnd_tensor
#check HigherCenter.restrict
#check HigherCenter.Bitorsor.iso
#check HigherCenter.Bitorsor.leftBalanced
#check HigherCenter.Bitorsor.rightBalanced
#check HigherCenter.Bitorsor.centers_opposite
#check HigherCenter.Bitorsor.move
#check HigherCenter.transport_inverse
#check HigherCenter.transport_slide_heq
#check HigherCenter.transport_R
#check HigherCenter.transport_S
#check HigherCenter.Bitorsor.braidedCenters
#check HigherCenter.transport_transparent
#check Gray.Ordered.Alg.regularCenter_braided
#check Gray.Ordered.Alg.centerEquivalence_obj_eq_iff
#check Gray.Ordered.Alg.centerOfModuleEquivalence_braided
#check Gray.Ordered.Alg.braidedCenterEquivalence
#check Gray.Ordered.Alg.centerBiequivalence_inverse
