# Classifying braidings on fusion categories

Dmitri Nikshych, [arXiv:1801.06125v2](https://arxiv.org/abs/1801.06125v2). [Lean reader](Main.lean) · [Axiom checks](../../Tests/ClassifyingBraidings.lean)

## Theorem 3.2

Over an algebraically closed field of characteristic zero, [the equivalence](../../CatLib/FusionCategory/Center/BraidingEquiv.lean) assigns to each braiding on C its full image in the Drinfeld center. Its target consists of fusion subcategories S of Z(C) transverse to the induced unit and satisfying FPdim(S) = FPdim(C). The source records actual braidings on the fixed monoidal category.

* [Transversality](../../CatLib/FusionCategory/Center/Transversality.lean) is the equality of Hom multiplicities into the induced unit and into the tensor unit. It is equivalent to fullness of the restricted forgetful functor by adjunction and rigidity. The [simple test](../../CatLib/FusionCategory/Center/TransverseSimples.lean) requires vanishing on all nonunit simples of S.
* Full faithfulness and the dimension equality give essential surjectivity. [A full tensor section](../../CatLib/FusionCategory/Center/BraidingSection.lean) gives a unique crossing on each object. Its two hexagons come from the individual half-braidings and tensor closure. The two inverse identities are part of the equivalence.

The Goursat description in Section 2 and the nondegenerate specialization in Section 4 remain open.
