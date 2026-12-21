# Integrals for finite tensor categories

Kenichi Shimizu · [arXiv:1702.02425v1](https://arxiv.org/abs/1702.02425v1) · [Lean reader](Main.lean) · [Axiom checks](../../Tests/CategoricalIntegrals.lean)

Let `a` be an adjunction between the forgetful functor from the center and a right adjoint `I`. The paper's α is represented by CatLib's distinguished object `D`. The central comonad has underlying functor `I ⋙ Center.forget C`. The statements use a finite tensor category over an algebraically closed field of arbitrary characteristic. The dimension and normalization results use a category in the next object universe with homs in the field universe.

## Integrals and the modular object

* [ModularObject](../../CatLib/FusionCategory/Integrals/ModularObject.lean) proves Lemma 4.1 and translates the comonad equation into a morphism in the center. A nonzero cointegral represents the required functor.
* [Actions](../../CatLib/FusionCategory/Integrals/Actions.lean) and [Spaces](../../CatLib/FusionCategory/Integrals/Spaces.lean) prove Theorem 4.8 and the universal property in Lemma 4.11. Given a nonzero cointegral, either integral can be normalized uniquely. The proof works with arbitrary parameter objects and uses perfect pairings.
* [ModularLaws](../../CatLib/FusionCategory/Integrals/ModularLaws.lean) proves both equations of Theorem 4.9 and Corollary 4.10. In the end description, the two actions test the source and target of the transformation. The image for a left integral is a sum of copies of D. For a right integral the source quotient is trivial, and transposition introduces the inverse object. Thus equality of the two lines is equivalent to unimodularity.
* [Maschke](../../CatLib/FusionCategory/Integrals/Maschke.lean) proves Theorem 4.12 for a nonzero integral of either handedness, without assuming unimodularity.

## Integration and indicators

[Integration](../../CatLib/FusionCategory/Integrals/Integration.lean) constructs the functor in Definition 5.1. [TrivialImage](../../CatLib/FusionCategory/Integrals/TrivialImage.lean) and [Projective](../../CatLib/FusionCategory/Integrals/Projective.lean) prove Lemma 5.2 and Theorem 5.5. A morphism V → W factors through a projective precisely when its rigid transpose factors through the integration subobject of W ⊗ V*. A nonzero integrated vector in a projective supplies the monomorphism needed for the extension argument.

[ProjectiveCenter](../../CatLib/FusionCategory/Integrals/ProjectiveCenter.lean) proves Theorem 5.7. Under the linear correspondence (5.11), integration picks out precisely the endomorphisms of the identity that factor through a projective in the category of right exact linear endofunctors. The proof uses the [action adjunction](../../CatLib/TensorCategory/Module/ActionEnd/Projection.lean), which preserves projectives in both directions for the regular module.

[Sweedler](../../CatLib/FusionCategory/Integrals/Sweedler.lean) closes a block of n strands to obtain the power of degree n + 1 in Definition 6.1. [Indicator](../../CatLib/FusionCategory/Integrals/Indicator.lean) proves that the scalar in Definition 6.2 is independent of the normalized pair. The public indicator is indexed by positive naturals.

For a finite-dimensional Hopf algebra H, [Coordinates](../../CatLib/HopfAlgebra/Indicators/Coordinates.lean) identifies the underlying space of induction of a line with H. [IntegralPair](../../CatLib/HopfAlgebra/Indicators/IntegralPair.lean) identifies the normalized pair with left integrals of H and its convolution dual. [Sweedler](../../CatLib/HopfAlgebra/Indicators/Sweedler.lean) computes the effect of adding one strand by a partial trace. [Comparison](../../CatLib/HopfAlgebra/Indicators/Comparison.lean) proves Theorem 6.3 for every positive degree, including degree one. The comparison uses the actual representation category and the trace of the antipode composed with the preceding convolution power.

[Gauge](../../CatLib/HopfAlgebra/Indicators/Gauge.lean) proves Corollary 6.4 for a linear tensor equivalence between finite module categories over any field. The trace parameter n is degree n+1. Reconstruction supplies the twist and a bialgebra isomorphism. Compatibility with the forgetful functors is derived.

The proof of [Kashina–Montgomery–Ng, Theorem 2.2](https://arxiv.org/pdf/0910.1628#page=5) here uses convolution and cyclicity of ordinary trace. Write J = ∑ d ⊗ e and J⁻¹ = ∑ f ⊗ g, with coproduct J⁻¹Δ(−)J. For positive n, [mixed_power](../../CatLib/HopfAlgebra/Indicators/MixedPower.lean) recovers the ordinary power Pₙ(x) as ∑ d Pₙᴶ(f x e) g. The induction uses the twist cocycle and the [interleaving identity](../../CatLib/HopfAlgebra/Indicators/Interleave.lean) obtained by factoring (AB)ⁿ⁺¹ as A(BA)ⁿB in a convolution algebra. [Cyclicity](../../CatLib/HopfAlgebra/Indicators/Twist.lean) moves the two outer factors of the twisted antipode into precisely this contraction. The zeroth power follows separately from the counit.

## Counterexample to Theorem 5.8 in arXiv v1

[The printed equality](https://arxiv.org/pdf/1702.02425v1#page=27) fails for the category of finite-dimensional representations of [Sweedler's four-dimensional Hopf algebra](../../CatLib/HopfAlgebra/Sweedler/Hopf.lean) over any algebraically closed field of characteristic zero. The basis is 1, g, x, xg with g² = 1, x² = 0 and gx = −xg. The [algebra calculation](../../CatLib/HopfAlgebra/Sweedler/Algebra.lean) gives a scalar center and xax = 0 for every a.

* [The left side is zero](../../CatLib/HopfAlgebra/Sweedler/CartanCounterexample.lean). An endomorphism of the identity functor is determined by its value at the unit because the regular module identifies it with a central element. A nonzero integrated central element factors through a projective by Theorem 5.5. Its nonzero action on the simple unit would make the unit a retract of that projective. Semisimplicity would follow, contradicting the absence of a generalized inverse for x.
* [The right side is positive](../../CatLib/FusionCategory/Integrals/CartanObstruction.lean). Each diagonal entry counts endomorphisms of a projective cover, including the identity. The matrix uses the paper's row convention and is reduced in the ground field.
* `Sweedler.cartan_gap` proves both claims for every normalization and family of projective covers. `Sweedler.cartan_counterexample` supplies the adjunction, distinguished object, normalization and covers. Theorem 5.7 remains valid.

The proof in v1 identifies two operators on a Frobenius algebra. [Lorenz and FitzGerald Tokoly, §2.4.1](https://arxiv.org/pdf/1008.4056#page=7) distinguish the Higman trace, whose rank computes Cartan rank, from the central Casimir operator. The comparison involves the Nakayama automorphism. A symmetric Frobenius form removes this difference. This observation concerns the proof in v1 and makes no claim about the journal version.

## A sufficient correction to Theorem 5.8

[ProjectiveTrace.SymmetricForm](../../CatLib/CategoryTheory/Abelian/ProjectiveTrace.lean) asks for cyclic traces on the projective covers Pᵢ making composition a perfect pairing between Hom(X,Pᵢ) and Hom(Pᵢ,X) for every X. Under this additional hypothesis [cartan_rank_of_symmetric](../../CatLib/FusionCategory/Integrals/CartanRank.lean) proves the equality over any algebraically closed field, with rank taken in that field.

The pairing produces a natural coevaluation into Hom(Pᵢ,−) ⊗ Pᵢ. [Evaluating after coevaluation](../../CatLib/CategoryTheory/Abelian/ProbeEvaluation.lean) and taking the traces on the covers gives row i of the paper's Cartan matrix. Arbitrary maps into that same functor give scalar multiples of this row by [indecomposability and cyclicity](../../CatLib/CategoryTheory/Abelian/CartanTrace.lean). A [projective presentation of the identity](../../CatLib/CategoryTheory/Abelian/ProbeCover.lean) proves these maps span the projective center and that the traces detect its elements. Theorem 5.7 then identifies the integrated center with the row space.
