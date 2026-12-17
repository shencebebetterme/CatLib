# Equivariant fusion subcategories

César Galindo and Corey Jones, [arXiv:2111.09116v2](https://arxiv.org/abs/2111.09116v2). [Lean reader](Main.lean) · [Axiom checks](../../Tests/EquivariantSubcategories.lean)

## Recovery in Theorem 4.8

Let P be a fusion subcategory of the equivariantization of a fusion category C by a finite group G acting by tensor autoequivalences. We use characteristic zero. The [carrier kernel](../../CatLib/TensorCategory/Equivariantization/CarrierKernel.lean) H is the normal subgroup fixing all underlying arrows between objects of P under conjugation by their equivariance maps.

The [restricted embedding criterion](../../CatLib/FusionCategory/Equivariant/Saturation.lean) says that X belongs to P exactly when it embeds into the underlying object of some Y in P by an H-intertwiner. The proof uses matrix coefficients.

* Rigidity turns any arrow moved by g outside H into a [vector moved by g](../../CatLib/FusionCategory/Equivariant/Separation.lean). Splitting the difference from its translate produces a coefficient that separates g from H.
* For a simple X outside P, every average of an arrow from X to an object of P vanishes. [Tensoring with the separating vectors](../../CatLib/FusionCategory/Equivariant/WeightedSum.lean) preserves vanishing while removing one term at a time. Only H remains. On an H-intertwiner this restricted sum multiplies the arrow by the order of H.
* Testing on simple constituents gives the result for general X.

The parametrization by triples and Corollary 4.9 remain open.
