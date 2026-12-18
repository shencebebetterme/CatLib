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

The Cartan rank formula of Theorem 5.8 and the gauge invariance statement of Corollary 6.4 are outside this reader. The construction uses CatLib's chosen duals.
