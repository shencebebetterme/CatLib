/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Classification
public import CatLib.TwoCategory.Structural.Rigidity.Choices
public import CatLib.TwoCategory.Structural.Rigidity.Formal
public import CatLib.TwoCategory.Structural.Rigidity.Lifting
public import CatLib.TwoCategory.Structural.Rigidity.Rank
public import CatLib.TwoCategory.Structural.Rigidity.Torsion
public import CatLib.TwoCategory.Structural.Symmetry

/-! # The Classification of Fusion 2-Categories

Thibault D. Décoppet, Peter Huston, Theo Johnson-Freyd, Dmitri Nikshych, David Penneys, Julia Plavnik, David Reutter and Matthew Yu (2024). [Source](https://arxiv.org/abs/2411.05907)

Identify the marked classifying space with Delphic squares and specialize to fusion centres.
Prove bounded-rank finiteness and formal rigidity of scalar pointed models and specialize their symmetry groups.

[Paper 108 · scope and proofs](../../docs/papers/Structural.md#p108)
-/

open CategoryTheory CatLib CatLib.TwoCategory

/-! ## Marked multifusion and fusion 2-categories -/

#check Gray.IsMultifusion.transparent_iff_retract
#check Gray.IsMultifusion.centerEval_faithful
#check Gray.IsMultifusion.centerEval_dominant
#check Gray.IsMultifusion.exists_marking
#check Gray.IsMultifusion.Marking.square
#check Gray.IsMultifusion.Marking.restriction
#check Gray.WittModel.classification
#check Gray.IsMultifusion.classification
#check Gray.IsFusion.fusion_centers
#check Gray.IsFusion.classification

#check IsFourCocycle.pow_card
#check Structural.Rigidity.Presentation.rank_eq
#check Structural.Rigidity.Presentation.rank_invariant
#check Structural.Rigidity.exists_root_representative
#check Structural.Rigidity.exists_code
#check Structural.Rigidity.classify_surjective
#check Structural.Rigidity.finite_bounded_rank
#check Structural.Rigidity.lift_model
#check Structural.Rigidity.gauge_same_reduction
#check Structural.Rigidity.lift_gauge
#check Structural.Rigidity.lift_change
#check Structural.Rigidity.reductionEquiv
#check Structural.Rigidity.fourthEquiv
#check Structural.Rigidity.finite_maps
#check Structural.Rigidity.henselianFourth
#check Structural.Rigidity.formal_rigidity
#check Structural.Rigidity.formal_map_rigidity
#check Structural.Rigidity.seriesFourth
#check CatLib.finite_four_cohomology
#check Structural.Symmetry.reduction
#check Structural.Symmetry.formal
#check Structural.Symmetry.formal_degree
