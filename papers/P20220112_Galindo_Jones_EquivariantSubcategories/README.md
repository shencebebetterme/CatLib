# Equivariant fusion subcategories

César Galindo and Corey Jones, [arXiv:2111.09116v2](https://arxiv.org/abs/2111.09116v2). [Lean reader](Main.lean) · [Axiom checks](../../Tests/EquivariantSubcategories.lean)

## Recovery in Theorem 4.8

Let P be a fusion subcategory of the equivariantization of a fusion category C by a finite group G acting by tensor autoequivalences. We use characteristic zero. The [carrier kernel](../../CatLib/TensorCategory/Equivariantization/CarrierKernel.lean) H is the normal subgroup fixing all underlying arrows between objects of P under conjugation by their equivariance maps.

The [restricted embedding criterion](../../CatLib/FusionCategory/Equivariant/Saturation.lean) says that X belongs to P exactly when it embeds into the underlying object of some Y in P by an H-intertwiner. The proof uses matrix coefficients.

* Rigidity turns any arrow moved by g outside H into a [vector moved by g](../../CatLib/FusionCategory/Equivariant/Separation.lean). Splitting the difference from its translate produces a coefficient that separates g from H.
* For a simple X outside P, every average of an arrow from X to an object of P vanishes. [Tensoring with the separating vectors](../../CatLib/FusionCategory/Equivariant/WeightedSum.lean) preserves vanishing while removing one term at a time. Only H remains. On an H-intertwiner this restricted sum multiplies the arrow by the order of H.
* Testing on simple constituents gives the result for general X.

## Parametrization and inclusion

[Theorem 4.8](../../CatLib/FusionCategory/Equivariant/Classification.lean) is an equivalence of types over an algebraically closed field of characteristic zero. A [triple](../../CatLib/FusionCategory/Equivariant/Triple.lean) consists of a G-invariant fusion subcategory E of C, a normal subgroup H and a G-equivariant monoidal trivialization of the H-action on E. The associated subcategory contains exactly the equivariant objects with carrier in E and the prescribed equivariance maps on H.

1. Take the [direct summands of the carriers](../../CatLib/FusionCategory/Equivariant/CarrierImage.lean) for E. [Descent](../../CatLib/FusionCategory/Equivariant/Descent.lean) to these summands yields an invertible natural family. The construction proves compatibility with multiplication, tensor products and conjugation. The restricted embedding criterion recovers P.
2. Starting from a triple, the [compatible objects](../../CatLib/FusionCategory/Equivariant/Compatible.lean) form a fusion subcategory. [Comparing the two H-actions](../../CatLib/FusionCategory/Equivariant/Difference.lean) gives an equivariant sum of endomorphisms. On [induction](../../CatLib/FusionCategory/Equivariant/RestrictedInduction.lean), its image is compatible and the identity block is the identity.
3. This [recovers E and H](../../CatLib/FusionCategory/Equivariant/Recovery.lean). Every object of E occurs as a summand. For the induced unit, the block from g to the identity vanishes off H. This detects all elements outside H. Naturality on summands then recovers the trivialization.

[Corollary 4.9(2)](../../CatLib/FusionCategory/Equivariant/Classification.lean) compares two triples by inclusion of their subcategories, reverse inclusion of their subgroups, and equality of the trivializations on the common domain.

## Dimension

[Corollary 4.9(1)](../../CatLib/FusionCategory/Equivariant/Dimension.lean) gives FPdim(P) = [G : H] FPdim(E). On induction of an object A of E, the compatible part has [dimension](../../CatLib/FusionCategory/Equivariant/InductionMultiplicity.lean) [G : H] FPdim(A). To see this, compute the trace of the sum on Hom(B, Ind A) in two ways. Cyclicity through the image gives the order of H times the compatible multiplicity. In the orbit sum every nonidentity element has vanishing [diagonal blocks](../../CatLib/CategoryTheory/Linear/HomTrace.lean). Summing against the FP dimensions of simples and applying the induction adjunction gives the formula.

The specializations to pointed categories and Hopf algebras in later sections are outside the general classification proved here.
