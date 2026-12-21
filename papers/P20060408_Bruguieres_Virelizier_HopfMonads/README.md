# Hopf monads

Alain Bruguières and Alexis Virelizier, [arXiv:math/0604180v2](https://arxiv.org/abs/math/0604180v2). [Lean reader](Main.lean) · [axiom audit](../../Tests/HopfMonads.lean).

The [bimonad library](../../CatLib/CategoryTheory/Monoidal/Bimonad/) uses Mathlib’s Eilenberg–Moore algebras. A bimonad is a monad with an opmonoidal functor structure and compatible unit and multiplication. The forgetful functor is strict monoidal. The paper calls the dual with evaluation D(X) ⊗ X → 𝟙 a left dual. Mathlib calls it a right dual. The names `LeftAntipode` and `RightAntipode` follow the paper.

## Antipodes and rigidity

* [Theorem 3.8(a)](../../CatLib/CategoryTheory/Monoidal/Bimonad/LeftAntipode.lean) and [3.8(b)](../../CatLib/CategoryTheory/Monoidal/Bimonad/RightAntipode.lean) start with precisely equations (20)–(23). Each antipode gives the action on the chosen dual of every module. Each is unique. Conversely it suffices to have the corresponding dual for each free module.
* The proof uses both triangle identities to show [uniqueness of a compatible action](../../CatLib/CategoryTheory/Monoidal/Bimonad/DualAction.lean) for an arbitrary opmonoidal endofunctor. Applying uniqueness to the identity and the square of the functor gives the two algebra laws. This gives a direct proof of the preferred-dual lemma and makes Theorem 3.7 a consequence of the construction.
* Theorem 3.7 includes [multiplication and unit](../../CatLib/CategoryTheory/Monoidal/Bimonad/AntiMultiplicative.lean) and [tensor and counit](../../CatLib/CategoryTheory/Monoidal/Bimonad/AntiComultiplicative.lean) for both antipodes. The canonical dual comparison isomorphisms remain explicit.

## Hopf modules and Maschke

[Right Hopf modules](../../CatLib/CategoryTheory/Monoidal/Bimonad/HopfModule.lean) are right comodules over the free algebra on the unit inside the algebra category. Their morphisms preserve both structures.

[Theorem 4.5](../../CatLib/CategoryTheory/Monoidal/Bimonad/Decomposition.lean) assumes a single coinvariant equalizer and its preservation. For inclusion i and algebra action r, the map r ∘ T(i) goes **from** the free module on coinvariants **to** the given module. The displayed arrow in [v2, p. 23](https://arxiv.org/pdf/math/0604180v2#page=23) runs in the reverse direction. Both directions are available from the isomorphism.

[Theorem 4.6](../../CatLib/CategoryTheory/Monoidal/Bimonad/HopfEquivalence.lean) assumes these equalizers for all right Hopf modules. The free Hopf module functor is an equivalence exactly when the monad reflects isomorphisms. The proof also gives essential surjectivity without conservativity.

[Propositions 6.1 and 6.3](../../CatLib/CategoryTheory/MonadSections.lean) compare three descriptions each of semisimplicity and separability for arbitrary monads. [Theorem 6.5](../../CatLib/CategoryTheory/Monoidal/Bimonad/Maschke.lean) gives equivalence with existence of a normalized cointegral for a right Hopf monad. The natural section is obtained by tensoring with the cointegral and inverting the right Hopf operator at the unit. This projection formula alone suffices for the decomposition and Maschke arguments.

## R-matrices, twists and the ribbon condition

[Theorem 8.5](../../CatLib/CategoryTheory/Monoidal/Bimonad/RMatrix/Classification.lean) is an equivalence of types between R-matrices and braidings on the algebra category. Restricting an exchange to free algebras and precomposing with the monad units recovers R. Evaluating R followed by the two algebra actions recovers the exchange. Convolution invertibility gives isomorphisms, (55) gives linearity and (56)–(57) give the two hexagons. All four implications are reversible. Corollary 8.8 follows by transporting duals through this braiding.

[Theorem 8.13](../../CatLib/CategoryTheory/Monoidal/Bimonad/RMatrix/Twist.lean) identifies twists with CatLib’s `BraidingTwist` on algebras. The proof evaluates the convolution products of (59) on free algebras and uses the [monad element correspondence](../../CatLib/CategoryTheory/MonadElements.lean). For the explicit choices of duals from the antipodes, [equation (60)](../../CatLib/CategoryTheory/Monoidal/Bimonad/RMatrix/Ribbon.lean) is equivalent to `BraidingTwist.IsRibbon`.

## Adjunctions

[Theorem 9.1](../../CatLib/CategoryTheory/Monoidal/Bimonad/Hopf.lean) constructs a Hopf monad from an adjunction between rigid categories with strong monoidal right adjoint. The [comparison functor](../../CatLib/CategoryTheory/Monoidal/Bimonad/Adjunction.lean) is strong monoidal. Its [comparison identities](../../CatLib/CategoryTheory/Monoidal/Bimonad/Free.lean) cover the tensor and unit maps for both composites. The one-sided statements only need the chosen duals of the objects in the image of the left adjoint, as in Remark 9.3.

## Bimodule reconstruction

[Theorem 9.4](../../CatLib/CategoryTheory/Monoidal/Bimonad/Fibre/Reconstruction/Projective.lean) starts with the exact linear strong monoidal functor into finite bimodules as in the theorem statement. The field and Hom spaces share a universe. The algebra is nonzero and finite-dimensional, hence Noetherian. [Faithfulness](../../CatLib/CategoryTheory/Monoidal/Bimonad/Fibre/Reconstruction/Exact.lean) follows from simplicity of the source unit and nonvanishing of the target unit. Representability gives the left adjoint and Beck gives the linear strong monoidal comparison equivalence. Both fusion maps are already invertible on the whole finite bimodule category by the argument of paper 23.

Here projective means finitely generated projective **separately on the left and right**. This is the interpretation of the paper's observation that duality implies projectivity. For example, projectivity of the tensor unit as an enveloping-algebra module would require separability of the base algebra.

* [Both triangle identities](../../CatLib/CategoryTheory/Abelian/FiniteWattsTriangles.lean) give [finite dual bases](../../CatLib/CategoryTheory/Abelian/FiniteWattsProjective.lean) by expanding coevaluation at 1. Every module over the monad comes from the comparison up to isomorphism, so [every underlying bimodule](../../CatLib/CategoryTheory/Monoidal/Bimonad/Fibre/Reconstruction/Bimodules.lean) is projective on each side.
* [Closure under tensor product](../../CatLib/CategoryTheory/Abelian/FiniteWattsClosure.lean) uses the usual balanced product. To descend a right-linear functional on the first factor, [restriction to vector spaces](../../CatLib/CategoryTheory/Abelian/FiniteWattsVector.lean) preserves its universal property by representability.
* [Restriction](../../CatLib/CategoryTheory/Monoidal/Bimonad/Fibre/Reconstruction/Restriction.lean) to any full monoidal subcategory containing the underlying objects of all algebras gives a bimonad with the same fusion maps. The two comparison functors are strict inverses. [The inclusion is linear and strong monoidal](../../CatLib/CategoryTheory/Monoidal/Bimonad/Fibre/Reconstruction/Monoidal.lean).

[Corollary 9.5](../../CatLib/CategoryTheory/Monoidal/Bimonad/Fibre/Reconstruction/Split.lean) uses the algebra of functions on any finite numbering of the simple classes. The [product-module equivalence](../../CatLib/CategoryTheory/Semisimple/ProductEquivalence.lean) recovers each homogeneous component as the image of a coordinate idempotent. Composing with the multiplicity equivalence gives the specified algebra presentation, to which the regular-action reconstruction of paper 23 applies. Splitness is explicit and the field is arbitrary.

## Universal integrals

* [Transposition](../../CatLib/CategoryTheory/Monoidal/Bimonad/Integral/Slide.lean) moves a coaction across a coevaluation. [Colinearity](../../CatLib/CategoryTheory/Monoidal/Bimonad/Integral/Colinear.lean) of a morphism is equivalent to colinearity of the dual. The construction gives both functors and both natural isomorphisms of the [Hopf-module duality in Lemma 4.4](../../CatLib/CategoryTheory/Monoidal/Bimonad/Integral/DualModules.lean).
* [Equations (43) and (44)](../../CatLib/CategoryTheory/Monoidal/Bimonad/Integral/Equations.lean) say exactly that the dual component equalizes the coaction and the trivial coaction. [Proposition 5.2](../../CatLib/CategoryTheory/Monoidal/Bimonad/Integral/Existence.lean) uses only those equalizers at duals of the free coactions, separately on each side. Each result includes unique factorization of natural transformations and the equalizer property for the dual of the integral.
* [Theorem 5.3](../../CatLib/CategoryTheory/Monoidal/Bimonad/Integral/Theorem.lean) assumes a conservative Hopf monad with preserved coinvariants for left and right Hopf modules. [The contravariant equivalence](../../CatLib/CategoryTheory/Monoidal/Bimonad/Integral/Autoequivalence.lean) takes a free right Hopf module, dualizes it and takes left coinvariants. Composing with the inverse of base duality gives the right integral’s value functor. Its opposite inverse gives the corresponding construction on the left. [The inverse formulas](../../CatLib/CategoryTheory/Monoidal/Bimonad/Integral/Values.lean) use the two dual conjugations of §3.1.

## Sovereign elements

* [Proposition 7.3](../../CatLib/CategoryTheory/Monoidal/Bimonad/Sovereign/Comonoidal.lean) uses the double dual of algebras and the pivotal structure of the base to construct a bimonad automorphism. Evaluating on free algebras gives [equation (48)](../../CatLib/CategoryTheory/Monoidal/Bimonad/Sovereign/Square.lean) and [the inverse formula](../../CatLib/CategoryTheory/Monoidal/Bimonad/Sovereign/Inverse.lean). The two composites of opposite duals are kept as explicit comparison isomorphisms.
* [The antipode on elements](../../CatLib/CategoryTheory/Monoidal/Bimonad/Sovereign/Antiaction.lean) takes the mate of the component at the dual algebra. The cup and cap identities give both inverse equations for grouplike elements. [Remark 7.4](../../CatLib/CategoryTheory/Monoidal/Bimonad/Sovereign/Adjoint.lean) identifies its square with postcomposition by the bimonad automorphism.
* [Lemma 7.5](../../CatLib/CategoryTheory/Monoidal/Bimonad/Sovereign/Lift.lean) identifies linearity on every algebra with the regular-action equation. For invertible elements [this is exactly conjugation](../../CatLib/CategoryTheory/Monoidal/Bimonad/Sovereign/Adjoint.lean). [Proposition 7.6](../../CatLib/CategoryTheory/Monoidal/Bimonad/Sovereign/Pivots.lean) gives mutually inverse constructions of sovereign elements and pivotal structures for the preferred duals. [Proposition 7.7](../../CatLib/CategoryTheory/Monoidal/Bimonad/Sovereign/Involutory.lean) proves all four criteria, interpreting (ii) as sovereignty of the unit element of the monad.

## Drinfeld elements

The [Drinfeld element](../../CatLib/CategoryTheory/Monoidal/Bimonad/Sovereign/Drinfeld.lean) is recovered from the Drinfeld isomorphism of the braided module category by Lemma 8.10. [Equation (58)](../../CatLib/CategoryTheory/Monoidal/Bimonad/Sovereign/Formula.lean) identifies its component on each object with the printed R-matrix contraction. Proposition 8.11 gives the [coproduct and counit](../../CatLib/CategoryTheory/Monoidal/Bimonad/Sovereign/Coproduct.lean), [inverse formula](../../CatLib/CategoryTheory/Monoidal/Bimonad/Sovereign/InverseCrossing.lean) and conjugation relation via `drinfeld_inner` and `adjoint_iff`. Here `bend` inserts a coevaluation and `unbend` contracts with an evaluation.

[Theorem 8.14](../../CatLib/CategoryTheory/Monoidal/Bimonad/Sovereign/Ribbon.lean) sends a twist θ to the sovereign element G = u ∗ θ and tests self-duality by S(u) = G⁻¹ ∗ u ∗ G⁻¹. Both equalities of Corollary 8.15 hold for every convolution inverse of θ. Corollary 8.16 constructs a twist inverse to u in the involutory case.

## Transport of integrals

[Proposition 5.6](../../CatLib/CategoryTheory/Monoidal/Bimonad/Integral/Bijection.lean) uses just the right antipode for part (a) and just the left antipode for part (b). The [one-sided proof](../../CatLib/CategoryTheory/Monoidal/Bimonad/Integral/Apply.lean) extends a coinvariant generator to a map of Hopf modules and composes with the dual of the free unit. The two [transport formulas](../../CatLib/CategoryTheory/Monoidal/Bimonad/Integral/Transport.lean) use explicit comparisons between opposite duals. With J left adjoint to the prefix dual of K, the [two triangular identities](../../CatLib/CategoryTheory/Monoidal/Bimonad/Integral/Counit.lean) and [double transposition](../../CatLib/CategoryTheory/Monoidal/Bimonad/Integral/Turn.lean) make these transports inverse.

[Proposition 5.7](../../CatLib/CategoryTheory/Monoidal/Bimonad/Integral/Preservation.lean) preserves and reflects universality for every such adjunction under the assumptions of Theorem 5.3. [Comparison of value functors](../../CatLib/CategoryTheory/Monoidal/Bimonad/Integral/Identify.lean) produces universal integrals with the specified values. The [transport of a value endomorphism](../../CatLib/CategoryTheory/Monoidal/Bimonad/Integral/Scalar.lean) acts through an endomorphism of the identity functor, so naturality makes the comparison splitting two-sided.
