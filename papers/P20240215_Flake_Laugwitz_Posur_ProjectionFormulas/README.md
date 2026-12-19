# Projection formulas and induced functors on centers of monoidal categories

Johannes Flake, Robert Laugwitz, Sebastian Posur · [arXiv:2402.10094v1](https://arxiv.org/abs/2402.10094v1) · [Lean](Main.lean) · [Axiom checks](../../Tests/ProjectionFormulas.lean)

## Theorems A and B

Let `F : C ⥤ D` be strong monoidal with right adjoint `R`. The [projection morphisms](../../CatLib/TensorCategory/ExactSequence/Central/Projection.lean) are the transposes of the counit tensored on the left and on the right by identities. Their invertibility is the only extra hypothesis in Theorem 4.10. It follows from rigidity of C in Corollaries 3.19 and 4.11.

[The induced functor](../../CatLib/TensorCategory/ExactSequence/Central/Braided.lean) first restricts the half-braiding to the objects F(X). The right adjoint of pushforward to the relative center then gives an object in Z(C). On an object V of Z(D), the crossing is

```text
R(V) ⊗ X → R(V ⊗ F(X)) → R(F(X) ⊗ V) → X ⊗ R(V).
```

The outside arrows are the right projection and the inverse left projection. The middle arrow applies R to the original crossing. Transposition along the adjunction proves that the unit and tensor maps agree with those of R and that the resulting lax monoidal functor is braided.

## Section 5

[Theorem 5.6](../../CatLib/CategoryTheory/Monoidal/Strength/CentralMonad.lean) starts with any commutative central monoid M. For the monad X ↦ X ⊗ M, reassociation gives the left strength and the central crossing gives the [right strength](../../CatLib/CategoryTheory/Monoidal/Strength/Central.lean). [Commutativity](../../CatLib/CategoryTheory/Monoidal/Strength/Multiplication.lean) makes the two orders of applying the strengths and multiplying agree. A [general construction](../../CatLib/CategoryTheory/Monoidal/Strength/Monoidal.lean) for monads with commuting strengths gives the monoidal monad. Its tensorator moves the first copy of M past the second input and multiplies.

[Theorem 5.9](../../CatLib/CategoryTheory/Monoidal/KleisliAdjunction.lean) starts with an arbitrary monoidal monad T. [Tensoring two Kleisli arrows](../../CatLib/CategoryTheory/Monoidal/KleisliTensor.lean) uses the tensorator of T after the ordinary tensor product of the arrows. The free functor is strong monoidal with identity constraints. The induced lax monoidal structure on the forgetful functor recovers the original unit and tensor maps of T.

For any monoidal adjunction presenting T, the [comparison](../../CatLib/CategoryTheory/Monoidal/KleisliUniversal.lean) is strong monoidal for this tensor product. Both triangles are monoidal. [Uniqueness](../../CatLib/TensorCategory/ExactSequence/Central/MonoidalKleisli.lean) follows by factoring each Kleisli arrow as a free arrow followed by a counit. A monoidal identification on the free objects respecting that counit extends to a unique monoidal identification on all arrows. The same file proves both projection formulas in Theorem C.

For the monad of a given adjunction, [the comparison](../../CatLib/CategoryTheory/Monoidal/KleisliComparison.lean) identifies the Kleisli category with the full image of F. Choosing the tensor of free objects to be free on their tensor makes the free functor and comparison strong monoidal. [The two comparison isomorphisms](../../CatLib/TensorCategory/ExactSequence/Central/Kleisli.lean) are monoidal and transposition is preserved. Lemma 5.11 follows by computing both projection maps. Under essential surjectivity the comparison is an equivalence and induces a braided equivalence of centers (Theorem 5.15). The equivalence argument itself needs no projection hypothesis.

## Section 6

Suppose C admits reflexive coequalizers and T preserves them. The [forgetful functor](../../CatLib/CategoryTheory/Monoidal/EilenbergMoore/ReflexiveAlgebras.lean) creates these coequalizers. For a monoidal monad the [tensor product](../../CatLib/CategoryTheory/Monoidal/EilenbergMoore/Product.lean) of algebras A and B is presented by two arrows from the free algebra on T(A) ⊗ T(B) to the free algebra on A ⊗ B. One arrow comes from the actions, the other from the tensorator. The quotient represents bilinear maps.

Assume tensoring on both sides preserves reflexive coequalizers in C. [Descent](../../CatLib/CategoryTheory/Monoidal/EilenbergMoore/Descent.lean) of bilinear maps through two presentations proves [exactness in each variable](../../CatLib/CategoryTheory/Monoidal/EilenbergMoore/Exact.lean) and gives a [reassociation isomorphism](../../CatLib/CategoryTheory/Monoidal/EilenbergMoore/Associator.lean) when the tensorators of T are split epimorphisms. The [free product isomorphism and both projection maps](../../CatLib/CategoryTheory/Monoidal/EilenbergMoore/Projection.lean) use the canonical presentation by free algebras to extend the projection formulas from free objects to all algebras. Invertibility on free objects already implies the splitting used for reassociation.

[The triangle and pentagon](../../CatLib/CategoryTheory/Monoidal/EilenbergMoore/Coherence.lean) descend from the coherence laws in C. This gives the [monoidal category and lax forgetful functor](../../CatLib/CategoryTheory/Monoidal/EilenbergMoore/Monoidal.lean) of Lemma 6.8. The [strong monoidal free functor](../../CatLib/CategoryTheory/Monoidal/EilenbergMoore/Free.lean) makes the free–forgetful adjunction monoidal (Proposition 6.11). The lax tensorator of the forgetful functor is precisely the universal bilinear map.

[Projection formulas](../../CatLib/TensorCategory/ExactSequence/Central/MonoidalAlgebras.lean) for a presenting adjunction imply invertibility of the two strengths of T. The left strength at the unit identifies the endofunctor with tensoring on the right by T(𝟙), so preservation by T follows from preservation by tensoring. Both projection formulas then hold for the algebra adjunction (Lemma 6.13).

The [comparison](../../CatLib/TensorCategory/ExactSequence/Central/AlgebraComparison.lean) to algebras over the adjunction monad has a unique lax monoidal structure compatible with the forgetful triangle (Theorem 6.15). The free triangle is also monoidal and the comparison respects transposition. This completes the three claims of Theorem E.

For [crude monoidal monadicity](../../CatLib/TensorCategory/ExactSequence/Central/MonoidalMonadicity.lean), assume also that D admits reflexive coequalizers preserved by tensoring and R preserves them. The comparison preserves them as well. Its tensorator on free objects is invertible, and [descent in both variables](../../CatLib/CategoryTheory/Monoidal/EilenbergMoore/Generation.lean) suffices whenever every object of D admits a reflexive presentation by objects in the image of F. If R reflects isomorphisms, the counit gives precisely such presentations. Beck's theorem and this strong monoidal structure give a [monoidal equivalence](../../CatLib/TensorCategory/ExactSequence/Central/ComparisonEquivalence.lean) compatible with both triangles (Theorem F, 6.22). As in Mathlib's reflexive monadicity theorem the two categories share a morphism universe.

## Identification with central modules

The projection formulas alone make M = R(𝟙) a [commutative central algebra](../../CatLib/TensorCategory/ExactSequence/Central/Algebra.lean). The left projection at the unit is an [isomorphism of monads](../../CatLib/TensorCategory/ExactSequence/Central/CentralMonad.lean) from right tensoring by M to the adjunction monad. It carries the comparison action on R(V) to the map obtained by applying the tensorator of R and then R of the right unitor.

We [transport the monoidal structure](../../CatLib/CategoryTheory/Monoidal/EilenbergMoore/Transport.lean) across this isomorphism. The [two strengths](../../CatLib/TensorCategory/ExactSequence/Central/CentralStrength.lean) determine the [explicit tensorator](../../CatLib/TensorCategory/ExactSequence/Central/CentralProduct.lean) in Lemma 5.13. On (X ⊗ M) ⊗ (Y ⊗ M) it moves the first M past Y using the central crossing, then multiplies the two copies of M. The universal bilinear quotient is the coequalizer of the right action and the left action obtained from the crossing. In particular the [monoidal equivalence with right modules](../../CatLib/TensorCategory/ExactSequence/Central/CentralEquivalence.lean) in Theorem F uses the relative tensor product.

## Local modules and Corollary G

For M as above the [crossing with a free object](../../CatLib/TensorCategory/ExactSequence/Central/Local/Crossing.lean) defines the half-braiding on the underlying object. Naturality with respect to the counit determines the crossing on every module. The [action](../../CatLib/TensorCategory/ExactSequence/Central/Local/Actions.lean) is central and unchanged by double braiding. This gives a [fully faithful functor](../../CatLib/TensorCategory/ExactSequence/Central/Local/Local.lean) to the actual local right modules in Z(C).

For the inverse, [descend the half-braiding](../../CatLib/TensorCategory/ExactSequence/Central/Local/Descent.lean) along the balanced quotient. Its [invertibility](../../CatLib/TensorCategory/ExactSequence/Central/Local/Inverse.lean) on free objects follows from the two projection formulas. Reflexive presentations then give invertibility on all objects. This proves [Schauenburg’s equivalence](../../CatLib/TensorCategory/ExactSequence/Central/Local/Equivalence.lean) in Theorem 6.27 in this setting. We transport the braided monoidal structure along this explicit equivalence. The [tensorator and braiding](../../CatLib/TensorCategory/ExactSequence/Central/Local/Tensor.lean) are respectively the relative quotient and the descent of the center braiding. The [comparison in Corollary G](../../CatLib/TensorCategory/ExactSequence/Central/Local/Projection.lean) is monoidal and has identity components.

For [an arbitrary commutative central monoid M](../../CatLib/TensorCategory/ExactSequence/Central/Local/Arbitrary.lean), the strengths of Theorem 5.6 are invertible and recover the chosen crossing. Thus the relative tensor product, Theorem 6.27 and the forgetful comparison also hold directly under the reflexive coequalizer and tensor preservation assumptions on C. The Hopf algebra applications in Section 7 remain outside this reader.
