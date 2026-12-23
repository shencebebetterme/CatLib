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

[Factors and length](../../CatLib/FusionCategory/Composition/Factors.lean) are Morita invariants. [Corollary 5.1](../../CatLib/FusionCategory/Composition/Refinement.lean) holds for any finite group G and any weakly group-theoretical base. An extension and an equivariantization each add the composition factors of G with multiplicity, so the lengths add.

A [group composition series](../../CatLib/FusionCategory/Composition/GroupSeries.lean) records epimorphisms onto simple groups, proceeding recursively in the kernel until the trivial group. Every finite group has such a series. Coarsening a faithful grading by an epimorphism gives a step for the simple quotient. The [kernel grading](../../CatLib/FusionCategory/Composition/Kernel.lean) on the new neutral component is faithful, and taking its neutral component recovers the original one by a linear tensor equivalence. This lifts any specified group series. The equivariantization case follows by passing to the graded Morita partner.

[Corollary 5.3](../../CatLib/FusionCategory/Composition/Representations.lean) applies to every associator cocycle on G. The line grading of Vec_G^ω is faithful, and the global dimension is the group order, so the neutral component has dimension one. The same factors pass to any fusion category with equivalent braided center. For Rep(G), trivializing its canonical central copy on a Morita partner produces a grading by G of the required dimension. Thus any two groups with Morita equivalent representation categories have the same factors with multiplicities and the same length. Applying categorical uniqueness to Rep(G) also proves independence of the chosen group composition series.

The Hopf composition series in §5.2 and the bicrossed product application following Corollary 5.3 remain open.
