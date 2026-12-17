# Classifying braidings on fusion categories

Dmitri Nikshych, [arXiv:1801.06125v2](https://arxiv.org/abs/1801.06125v2). [Lean reader](Main.lean) · [Axiom checks](../../Tests/ClassifyingBraidings.lean)

## Theorem 2.2

[Goursat's lemma](../../CatLib/FusionCategory/Deligne/Goursat.lean) is checked for CatLib's Deligne tensor product over an algebraically closed field. Given a fusion subcategory, the labels in its two projections carry faithful gradings by the same finite group. The subcategory consists of the pairs with matching degrees. Two choices give the same subcategory exactly when a group isomorphism identifies both gradings.

The proof starts with a [closed support of pairs](../../CatLib/FusionRing/Grading/PairSupport.lean) in two unital based rings. Reciprocity forces the fourth corner of every rectangle containing three occupied corners. Consequently two nonempty rows coincide or are disjoint. The [group of rows](../../CatLib/FusionRing/Grading/BlockGroup.lean) uses any constituent of the product to multiply two rows. [Existence](../../CatLib/FusionRing/Grading/FiberProduct.lean) and [uniqueness](../../CatLib/FusionRing/Grading/FiberProductUnique.lean) work without finite rank. [Simple pairs](../../CatLib/FusionCategory/Deligne/PairLabels.lean) transfer this description to fusion categories.

## Theorem 3.2

Over an algebraically closed field of characteristic zero, [the equivalence](../../CatLib/FusionCategory/Center/BraidingEquiv.lean) assigns to each braiding on C its full image in the Drinfeld center. Its target consists of fusion subcategories S of Z(C) transverse to the induced unit and satisfying FPdim(S) = FPdim(C). The source records actual braidings on the fixed monoidal category.

* [Transversality](../../CatLib/FusionCategory/Center/Transversality.lean) is the equality of Hom multiplicities into the induced unit and into the tensor unit. It is equivalent to fullness of the restricted forgetful functor by adjunction and rigidity. The [simple test](../../CatLib/FusionCategory/Center/TransverseSimples.lean) requires vanishing on all nonunit simples of S.
* Full faithfulness and the dimension equality give essential surjectivity. [A full tensor section](../../CatLib/FusionCategory/Center/BraidingSection.lean) gives a unique crossing on each object. Its two hexagons come from the individual half-braidings and tensor closure. The two inverse identities are part of the equivalence.

The nondegenerate specialization in Section 4 remains open.
