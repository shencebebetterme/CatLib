module

public import CatLib.FusionCategory.Grading.NeutralDescentDimension
public import CatLib.FusionCategory.Grading.NeutralDescentEquivalence

/-! # Centers of graded fusion categories

Shlomo Gelaki, Deepak Naidu and Dmitri Nikshych (2009). [Source](https://arxiv.org/abs/0905.3117v1)

Recover the center of the neutral component by de-equivariantizing a centralizer.

[Paper 23 · scope and proofs](../../docs/papers/Morita.md#p23)
-/

open CatLib

-- Corollary 3.7. For a faithful grading, de-equivariantize the centralizer
-- of `Rep(G)` in `Z(C)` to recover the center of the neutral component.
#check FusionGrading.neutralCarriers_essImage_iff_centralizes
#check FusionGrading.neutralCenterEquivalence
