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

## Adjunctions

[Theorem 9.1](../../CatLib/CategoryTheory/Monoidal/Bimonad/Hopf.lean) constructs a Hopf monad from an adjunction between rigid categories with strong monoidal right adjoint. The [comparison functor](../../CatLib/CategoryTheory/Monoidal/Bimonad/Adjunction.lean) is strong monoidal. Its [comparison identities](../../CatLib/CategoryTheory/Monoidal/Bimonad/Free.lean) cover the tensor and unit maps for both composites. The one-sided statements only need the chosen duals of the objects in the image of the left adjoint, as in Remark 9.3.

Universal integrals, sovereign structures, R-matrices, twists and the bimodule reconstruction application are outside the current reader.
