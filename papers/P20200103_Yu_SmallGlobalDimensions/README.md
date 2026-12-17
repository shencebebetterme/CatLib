# Pre-modular fusion categories of small global dimensions

Zhiqiang Yu, [arXiv:2001.00785v2](https://arxiv.org/abs/2001.00785v2), first submitted 3 January 2020. [Lean reader](Main.lean) · [Independent client](../../Tests/GlobalLagrange.lean)

## Theorems 1.1 and 3.1

For a fusion subcategory $D$ of a complex fusion category $C$, the quotient $\dim(C)/\dim(D)$ is an algebraic integer. Both dimensions are sums of intrinsic squared norms. No braiding, pivotal structure or pseudo-unitarity hypothesis is needed.

The proof in CatLib uses a restricted character projector.

1. [Restrict the transfer sum](../../CatLib/FusionCategory/Center/SubcategoryProjector.lean) on the induced tensor unit to simple labels in $D$. Fusion reciprocity makes its square a multiple of itself. Only the tensor unit contributes to the trace.
2. In the spherical case take the pivotal character. The scalar is $\dim(D)$. The trace of the resulting idempotent equals the pivotal dimension of its image, hence is integral over $\mathbb Z$.
3. [Pass to the spherical cover](../../CatLib/FusionCategory/Dimension/GlobalLagrange.lean). Both dimensions double when taking the full preimage of $D$, leaving their quotient unchanged. The result also applies to the image of a fully faithful linear tensor functor.

## Corollary 3.3

For a dominant linear tensor functor $C \to D$ between complex fusion categories with a common morphism universe, the same quotient is integral. [Dualization](../../CatLib/FusionCategory/Dimension/DominantGlobalIndex.lean) gives a fully faithful functor in the reverse direction between categories with equivalent centers to the original ones. Center equivalence preserves global dimension.

This reader covers the general divisibility results. It omits the small-dimension classifications and applications in Section 4.

## Check

```sh
lake build papers.P20200103_Yu_SmallGlobalDimensions.Main
lake env lean -DautoImplicit=false Tests/GlobalLagrange.lean
```
