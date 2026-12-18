# Uniqueness of unitary structure for unitarizable fusion categories

David Reutter · [arXiv v2](https://arxiv.org/abs/1906.09710v2) · [Paper](https://arxiv.org/pdf/1906.09710v2) · [Lean reader](Main.lean) · [Axiom audit](../../Tests/ReutterUnitarity.lean)

## Results

| Statement | Lean result | Scope |
| --- | --- | --- |
| Proposition 2.3 | [`dagger_model`](../../CatLib/FusionCategory/Unitarity/Functors.lean) | A complex linear additive functor from a semisimple category has an isomorphic dagger model on the same objects. The categories are locally finite abelian C*-categories. |
| Theorem 1 | [`unitary_model` and `equivalence`](../../CatLib/FusionCategory/Unitarity/Equivalences.lean) | A fully faithful linear tensor functor between unitary fusion categories admits a unitary model. For an equivalence the conclusion includes the new equivalence and a monoidal natural isomorphism. |
| Theorem 2 | [`unitary_comparison`](../../CatLib/FusionCategory/Unitarity/Transformations.lean) | Every monoidal natural isomorphism between unitary tensor functors is pointwise unitary. The proof only needs linearity of the source functor and works without an equivalence hypothesis. |
| Theorem 5 | [`braided_equivalence`](../../CatLib/FusionCategory/Unitarity/Equivalences.lean) | The new model preserves the braiding. |
| Theorem 8 | [`Modules.equivalence`](../../CatLib/FusionCategory/Unitarity/ModuleEquivalences.lean) | An equivalence of finite semisimple unitary module categories for one unitary fusion category has a unitary model and an isomorphism in the category of module functors. The acting category and both modules share a morphism universe. Decomposable modules are allowed. |

## Finite proof

Write `v = μ μ†` in ordinary operator order, acting on `F(X ⊗ Y)`. Once the underlying functor preserves adjoints, [iterating the square](../../CatLib/FusionCategory/Unitarity/Tensorators.lean) gives tensorators `vⁿ μ`. Finiteness of tensorator classes implies that two iterates are isomorphic. [Cancel their common power](../../CatLib/FusionCategory/Unitarity/Iteration.lean) to obtain `vᵈ = ∂a` for a single natural automorphism of the identity.

Take a [natural root](../../CatLib/FusionCategory/Unitarity/Gauge.lean) of `a⁻¹` of order `2d` by choosing scalar roots on simples. Its coboundary is normal and commutes with `v`. The [corrected comparison](../../CatLib/FusionCategory/Unitarity/Normalization.lean) has positive square of finite order. [Functional calculus](../../CatLib/CategoryTheory/Dagger/Torsion.lean) makes this square the identity. The proof of Theorem 2 applies the same observation directly to a comparison and its adjoint.

For modules the [finiteness argument](../../CatLib/FusionCategory/Unitarity/FiniteLineators.lean) bounds the multiplicity of a simple module functor by the dimension of ordinary natural transformations to the fixed functor. [Iteration](../../CatLib/FusionCategory/Unitarity/ModuleIteration.lean) then gives one correction for all acting objects and all module objects.

The uniqueness claims here compare two given structures via a given underlying equivalence. The reader does not package the forgetful 2-functors of Corollaries 3 and 7 or formalize the general infinite W*-category polar decomposition.
