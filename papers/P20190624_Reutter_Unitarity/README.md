# Uniqueness of unitary structure for unitarizable fusion categories

David Reutter · [arXiv v2](https://arxiv.org/abs/1906.09710v2) · [Paper](https://arxiv.org/pdf/1906.09710v2) · [Lean reader](Main.lean) · [Axiom audit](../../Tests/ReutterUnitarity.lean)

## Results

| Statement | Lean result | Scope |
| --- | --- | --- |
| Propositions 1.1–1.2, Corollary 1.3 | [Natural polar decomposition](../../CatLib/CategoryTheory/Dagger/Polar/Natural.lean) | Arbitrary C*-categories, with no uniform norm bound on the given transformation. |
| Theorem 2.2 | [`categorified_polar`](../../CatLib/FusionCategory/Unitarity/Polar/Factorization.lean) | Starting with a monoidal equivalence and a dagger model of the underlying functor, construct the unitary equivalence and a positive tensor structure on the identity of the target. |
| Proposition 2.3 | [`SemisimpleDagger.model`](../../CatLib/CategoryTheory/Dagger/Polar/Model.lean) and [`dagger_equivalence`](../../CatLib/CategoryTheory/Dagger/Polar/Equivalence.lean) | A complex linear additive functor has an isomorphic dagger model on the same objects, unique up to unitary natural isomorphism. A dagger equivalence admits a dagger quasi-inverse with unitary unit and counit. |
| Corollary 2.4 | [`semisimple_polar` and `semisimple_equivalence`](../../CatLib/FusionCategory/Unitarity/Polar/Semisimple.lean) | Arbitrarily many simple classes. Only the source must be semisimple. |
| Remark 2.5 | [`lattice_obstruction`](../../CatLib/FusionCategory/Unitarity/Lifting/LatticeExample.lean) | The lattice twist admits a polar decomposition but no monoidal isomorphism to a unitary functor. |
| Theorem 1 | [`unitary_model` and `equivalence`](../../CatLib/FusionCategory/Unitarity/Equivalences.lean) | A fully faithful linear tensor functor between unitary fusion categories admits a unitary model. For an equivalence the conclusion includes the new equivalence and a monoidal natural isomorphism. |
| Theorem 2 | [`unitary_comparison`](../../CatLib/FusionCategory/Unitarity/Transformations.lean) | Every monoidal natural isomorphism between unitary tensor functors is pointwise unitary. The proof only needs linearity of the source functor and works without an equivalence hypothesis. |
| Corollaries 3 and 7 | [`biequivalence`](../../CatLib/FusionCategory/Unitarity/EquivalenceGroupoid/Forget.lean) | The strict forgetful pseudofunctor is a biequivalence in both the ordinary and braided cases. |
| Corollary 6 | [`Obj.unitary_braid`](../../CatLib/FusionCategory/Unitarity/EquivalenceGroupoid/Objects.lean) and `replace` | Every choice of unitary structure makes the given braiding unitary. Any two choices are related by a unitary braided equivalence. |
| Theorem 5 | [`braided_equivalence`](../../CatLib/FusionCategory/Unitarity/Equivalences.lean) | The new model preserves the braiding. |
| Theorem 8 | [`Modules.replace_equivalence` and `Modules.equivalence`](../../CatLib/FusionCategory/Unitarity/ModuleEquivalences.lean) | An equivalence of finite semisimple unitary module categories for one unitary fusion category has a unitary model and an isomorphism in the category of module functors. The acting category and the two modules may have different morphism universes. Decomposable modules are allowed. |

## Polar decomposition

The [square-root argument](../../CatLib/CategoryTheory/Dagger/Polar/Intertwining.lean) proves naturality across different objects by solving the homogeneous Sylvester equation for two positive operators. In the semisimple case each object is a finite direct sum of objects with scalar endomorphisms. [Orthogonalizing these sums](../../CatLib/CategoryTheory/Dagger/Polar/DirectSum.lean) uses the positive square root of the Gram operator. No abelian, rigidity or simple-unit assumption is needed.

The [unitary part](../../CatLib/FusionCategory/Unitarity/Polar/Tensorator.lean) satisfies all monoidal coherence laws by fullness. The [comparison of two structures on an equivalence](../../CatLib/CategoryTheory/Monoidal/StructureQuotient.lean) then yields the positive autoequivalence. Both orientations of its binary comparison are positive. The original functor is monoidally isomorphic to the composite. The [unitary factor](../../CatLib/FusionCategory/Unitarity/Polar/Semisimple.lean) reaches every target object up to unitary isomorphism.

For an abelian grading group, a [diagonal tensorator](../../CatLib/Models/GradedVec/Scalar/PositiveTwist.lean) with scalar `ψ(a,b)` admits a unitary replacement exactly when `|ψ(a,b)| = |ψ(b,a)|` for all degrees. A [positive change of basis](../../CatLib/GroupTheory/UnitaryMultiplierGauge.lean) then replaces each scalar by its phase. The lattice twist `exp(a₁ b₂)` violates this symmetry on the two standard basis vectors of ℤ².

## Automatic unitarity of braidings

The input to Corollary 6 is a unitary fusion category equipped with any braiding. The [proof of Galindo’s Theorem 3.2](../../CatLib/FusionCategory/Unitarity/Braiding/Inverse.lean) uses a direct estimate. For a half-braiding on a simple object, the squared norm [attains its maximum](../../CatLib/FusionCategory/Unitarity/Braiding/Maximum.lean) on a simple argument. Closing the last strand of the hexagon with a cup and its adjoint bounds the squared length of the bent crossing by that of the cup. Apply the same bound to the adjoint of the inverse crossing. Their mixed product is the squared length of the cup, so their difference has zero norm. Rigidity recovers equality of the original arrows. Semisimplicity then gives `automatic_braiding`. This avoids assuming equality of the two centers, a distinction discussed in [Galindo’s revision](https://arxiv.org/pdf/1209.2022v3#page=4).

## Finite proof

Write `v = μ μ†` in ordinary operator order, acting on `F(X ⊗ Y)`. Once the underlying functor preserves adjoints, [iterating the square](../../CatLib/FusionCategory/Unitarity/Tensorators.lean) gives tensorators `vⁿ μ`. Finiteness of tensorator classes implies that two iterates are isomorphic. [Cancel their common power](../../CatLib/FusionCategory/Unitarity/Iteration.lean) to obtain `vᵈ = ∂a` for a single natural automorphism of the identity.

Take a [natural root](../../CatLib/FusionCategory/Unitarity/Gauge.lean) of `a⁻¹` of order `2d` by choosing scalar roots on simples. Its coboundary is normal and commutes with `v`. The [corrected comparison](../../CatLib/FusionCategory/Unitarity/Normalization.lean) has positive square of finite order. [Functional calculus](../../CatLib/CategoryTheory/Dagger/Torsion.lean) makes this square the identity. The proof of Theorem 2 applies the same observation directly to a comparison and its adjoint.

For modules the [finiteness argument](../../CatLib/FusionCategory/Unitarity/FiniteLineators.lean) bounds the multiplicity of a simple module functor by the dimension of ordinary natural transformations to the fixed functor. [Iteration](../../CatLib/FusionCategory/Unitarity/ModuleIteration.lean) then gives one correction for all acting objects and all module objects. With independent morphism universes, the [averaging proof](../../CatLib/FusionCategory/Unitarity/Lifting/ActionEquivalence.lean) instead solves for the logarithm of a positive correction. Both [lineator conventions](../../CatLib/TensorCategory/Module/Transformation.lean) give the same comparison of module functors.

The [2-groupoids](../../CatLib/FusionCategory/Unitarity/EquivalenceGroupoid/Inverse.lean) use two flags. The first asks for a braiding. The second distinguishes chosen unitary structures from mere existence. The forgetful functor drops the choice. Every monoidal comparison between unitary arrows is unitary by Theorem 2, giving full faithfulness on comparisons. For any pair of lifts, `replace` lifts each underlying arrow up to monoidal isomorphism. Applying this to the identity compares two choices of unitary structure. Applying it to a quasi-inverse and lifting the unit and counit proves that every arrow is an equivalence.
