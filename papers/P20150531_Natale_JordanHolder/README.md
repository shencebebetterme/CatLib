# A Jordan–Hölder theorem for weakly group-theoretical fusion categories

Sonia Natale · [arXiv:1506.00250v2](https://arxiv.org/abs/1506.00250v2) · [Main.lean](Main.lean) · [axiom checks](../../Tests/NataleJordanHolder.lean)

## Theorem 4.4

[Composition.unique](../../CatLib/FusionCategory/Composition/JordanHolder.lean) proves that the factor lists of any two composition series of the same fusion category are permutations. A [factor](../../CatLib/FusionCategory/Composition/Step.lean) is the isomorphism class of a finite simple group. The order of a list here runs from the given category down to Vec. Reversing the order of both lists preserves the conclusion.

The field is algebraically closed of characteristic zero. Fields, groups and Hom types live in the same universe, with object types one universe higher. Each intermediate term is a fusion category. A step in its center removes a copy of Rep(G) by taking local modules over the regular function algebra. The [centralizer comparison](../../CatLib/FusionCategory/Composition/Centralizer.lean) accepts the paper's formulation using the de-equivariantization of the full Müger centralizer. The terminal condition is global FP dimension one for the center, equivalently FP dimension one for the category by the center dimension formula.

## Proof

* [Existence](../../CatLib/FusionCategory/Composition/JordanHolder.lean) passes to a nilpotent Morita partner. Each nontrivial universal grading admits a [simple quotient](../../CatLib/FusionCategory/Composition/Extension.lean). Its neutral component has smaller rank.
* The two Tannakian images are [atoms](../../CatLib/FusionCategory/Composition/SimpleImage.lean). Equal images give the same group and isomorphic [regular algebras](../../CatLib/FusionCategory/Composition/Regular.lean).
* For distinct images that fail to centralize each other, the groups have the same [prime order](../../CatLib/FusionCategory/Composition/Pair.lean). Both reductions are braided equivalent to the [centralizer of the join](../../CatLib/FusionCategory/Composition/Complement.lean).
* For distinct commuting images, [successive condensation](../../CatLib/FusionCategory/Composition/Interchange.lean) in either order gives a connected étale algebra of full dimension in the join. Uniqueness of this algebra identifies the two results.
* These cases give a [comparison of first steps](../../CatLib/FusionCategory/Composition/Diamond.lean). The [path lemma](../../CatLib/FusionCategory/Composition/Strip.lean) supplies a continuation below any chosen first step by induction on one terminating series. This proves uniqueness even for finite maximal chains of reductions starting at a nondegenerate braided category with no specified center presentation.

## Further results

[Factors and length](../../CatLib/FusionCategory/Composition/Factors.lean) are Morita invariants. For a simple group G, extension or equivariantization adds exactly one copy of its isomorphism class. The general finite-group refinement in Corollary 5.1 and the Hopf algebra and group-theoretical applications in §§5.2–5.3 are outside this reader.
