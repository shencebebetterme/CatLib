# Classifying braidings on fusion categories

Dmitri Nikshych, [arXiv:1801.06125v2](https://arxiv.org/abs/1801.06125v2). [Lean reader](Main.lean) · [Axiom checks](../../Tests/ClassifyingBraidings.lean)

## Theorem 2.2

[Goursat's lemma](../../CatLib/FusionCategory/Deligne/Goursat.lean) is checked for CatLib's Deligne tensor product over an algebraically closed field. Given a fusion subcategory, the labels in its two projections carry faithful gradings by the same finite group. The subcategory consists of the pairs with matching degrees. Two choices give the same subcategory exactly when a group isomorphism identifies both gradings.

The proof starts with a [closed support of pairs](../../CatLib/FusionRing/Grading/PairSupport.lean) in two unital based rings. Reciprocity forces the fourth corner of every rectangle containing three occupied corners. Consequently two nonempty rows coincide or are disjoint. The [group of rows](../../CatLib/FusionRing/Grading/BlockGroup.lean) uses any constituent of the product to multiply two rows. [Existence](../../CatLib/FusionRing/Grading/FiberProduct.lean) and [uniqueness](../../CatLib/FusionRing/Grading/FiberProductUnique.lean) work without finite rank. [Simple pairs](../../CatLib/FusionCategory/Deligne/PairLabels.lean) transfer this description to fusion categories.

## Theorem 3.2

Over an algebraically closed field of characteristic zero, [the equivalence](../../CatLib/FusionCategory/Center/BraidingEquiv.lean) assigns to each braiding on C its full image in the Drinfeld center. Its target consists of fusion subcategories S of Z(C) transverse to the induced unit and satisfying FPdim(S) = FPdim(C). The source records actual braidings on the fixed monoidal category.

* [Transversality](../../CatLib/FusionCategory/Center/Transversality.lean) is the equality of Hom multiplicities into the induced unit and into the tensor unit. It is equivalent to fullness of the restricted forgetful functor by adjunction and rigidity. The [simple test](../../CatLib/FusionCategory/Center/TransverseSimples.lean) requires vanishing on all nonunit simples of S.
* Full faithfulness and the dimension equality give essential surjectivity. [A full tensor section](../../CatLib/FusionCategory/Center/BraidingSection.lean) gives a unique crossing on each object. Its two hexagons come from the individual half-braidings and tensor closure. The two inverse identities are part of the equivalence.

## Theorem 4.1

For a fixed nondegenerate braiding, [the classification](../../CatLib/FusionCategory/Center/ClassifyingBraidings.lean) identifies all braidings with pairs of graded subcategories which generate C, have pointed intersection and induce an isomorphism from the simples of their intersection to the grading group. Each parameter is recorded by its support of pairs. Theorem 2.2 supplies the canonical grading data and accounts for relabelling.

The [combined degree](../../CatLib/FusionRing/Grading/Diagonal.lean) multiplies the two degrees. Lean checks bijectivity and multiplicativity on every constituent. Injectivity gives pointedness and is equivalent to [transversality on simple pairs](../../CatLib/FusionCategory/Center/NondegenerateLabels.lean). Given generation, surjectivity lets us [match degrees](../../CatLib/FusionRing/Grading/MatchedProducts.lean) by inserting a simple and its dual into a tensor product. This gives the required dimension by [full faithfulness and coverage](../../CatLib/FusionCategory/Center/TransverseCover.lean).

For Remark 4.2, `matched_braiding` computes the crossing of a matched pair against any object of C, with the reverse crossing on the second factor.

## Lemma 5.1 and Theorem 5.2

[The final equivalence](../../CatLib/FusionCategory/Pointed/ModuleBraidings.lean) is `GroupTheoreticalCategory.nikshych`. It takes a finite group G, a subgroup H and a cocycle μ on H over an algebraically closed field of characteristic zero. The source uses actual module endofunctors of right modules over the twisted subgroup algebra. Eilenberg–Watts reverses the tensor order, so [the comparison of braidings](../../CatLib/CategoryTheory/Monoidal/BraidingEquivalence.lean) reverses the two inputs of each crossing. No quotient by autoequivalences is taken.

In the untwisted `DoubleTriple`, the fields `K` and `H` are the paper's L and M. The triple includes their normality, elementwise commutation and the invariant bicharacter B, extended by 1 outside L × M. The predicate `IsParameter` requires LH = MH = G and trivial radicals on both sides for B / Alt(μ) restricted to (L ∩ H) × (M ∩ H).

The reader uses the subgroup cocycle on H throughout. Section 5.1 prints H²(G,kˣ) when introducing the pairs. For the scalar convention, the algebra product is uₐuₓ = μ(a,x)uₐₓ. [Right transport](../../CatLib/FusionCategory/Pointed/UnitFamilies.lean) on a commuting pair is μ(a,x)/μ(x,a). The paper's left character in (20) uses the inverse. `leftTriples` implements this conversion on the whole parameter space. In particular the argument order in the fixed-fibre test is flux a followed by acting element x.

* [Morita transport](../../CatLib/FusionCategory/Pointed/TripleMorita.lean) identifies the unit multiplicity with the dimension of the space of subgroup intertwiners. The maps inherited from the center's unit are exactly the families supported at the identity and invariant there under G.
* [Averaging](../../CatLib/FusionCategory/Pointed/TripleIntertwiners.lean) the evaluation functional on the regular object detects failure of MH = G or a nontrivial left radical. The converse follows degree by degree. For H = G this is Lemma 5.1, with no dimension assumption.
* [Equation (19)](../../CatLib/Models/GradedVec/Twist/TripleDimension.lean) follows by intersecting the subcategory and its centralizer with the charge subcategory. Thus the dimension condition is |L| = |M|. [Character sums](../../CatLib/GroupTheory/PerfectBicharacter.lean) and [the restricted pairing](../../CatLib/FusionCategory/Pointed/TriplePairing.lean) give the other product condition and triviality of the right radical.
* [The bimodule classification](../../CatLib/FusionCategory/Pointed/DualBraidings.lean) also works with a normalized 3-cocycle and a trivialization of its restriction. It includes the obstruction in Example 5.3. The remaining illustrative examples in Sections 4 and 5 are outside this reader.
