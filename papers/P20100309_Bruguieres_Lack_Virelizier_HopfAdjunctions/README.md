# Hopf monads on monoidal categories

Alain Bruguières, Steve Lack and Alexis Virelizier, [arXiv:1003.1920v4](https://arxiv.org/abs/1003.1920v4). [Lean reader](Main.lean) · [axiom audit](../../Tests/HopfAdjunctions.lean).

## Fusion and Hopf adjunctions

The [fusion operators](../../CatLib/CategoryTheory/Monoidal/Bimonad/Fusion.lean) use the multiplication of the monad on one tensor factor. When that factor is a general algebra, its action replaces the multiplication. The proof of [Lemma 2.19](../../CatLib/CategoryTheory/MonadFreeTest.lean) constructs the inverse on any algebra using the unit, inverse on a free algebra and algebra action.

[Propositions 2.14 and 2.16 and Theorem 2.15](../../CatLib/CategoryTheory/Monoidal/Bimonad/HopfAdjunction.lean) compare fusion with the Hopf operators for a monoidal adjunction. They cover both sides separately, composition and the pre-Hopf tests at the unit.

## Closed and rigid categories

[Proposition 3.5](../../CatLib/CategoryTheory/Monoidal/Bimonad/ClosedAdjunction.lean) identifies the internal Hom comparison as the mate of the Hopf operator. Theorem 3.6 uses arbitrary choices of adjunctions for tensoring. For example, `Adjunction.left_preserves_iff` tests whether each functor tensoring on the right in the algebra category has a right adjoint whose comparison is invertible. [The construction](../../CatLib/CategoryTheory/Monoidal/Bimonad/Closed.lean) supplies the right adjoints.

The [binary antipode](../../CatLib/CategoryTheory/ParametricLifting.lean) has components from T[TX,Y] to [X,TY]. We express naturality in X and the two axioms on their mates β(X,Y), from TY ⊗ X to T(Y ⊗ TX) on the left side. In this presentation (1b) composes β with fusion to give TY ⊗ η(X). Equation (1a) starts with the opmonoidal comparison, then applies β(TX,Y) and T(Y ⊗ μ(X)), giving T(Y ⊗ η(X)). The lemmas `left_comparison` and `right_comparison` identify the comparison in this [general inverse construction](../../CatLib/CategoryTheory/MonadBinaryInverse.lean) with the opmonoidal map. The right side reverses the tensor factors.

[Theorem 3.10](../../CatLib/CategoryTheory/Monoidal/Bimonad/FusionRigidity.lean) compares fusion with the [unary antipodes](../P20060408_Bruguieres_Virelizier_HopfMonads/README.md). For a single algebra with dualizable carrier, invertibility at the unit and the carrier dual suffices to lift the dual. The proof defines the dual action by transposing evaluation and verifies coevaluation by cancellation.

[Theorem 3.13](../../CatLib/CategoryTheory/MonadLifting.lean) works for two arbitrary monads. The lifting datum for the left adjoint extends to a pair exactly when it is invertible. The mate of the inverse is the unique possible partner. The construction lifts the unit and counit to actual algebra morphisms.

## Cross products and quotients

[Proposition 4.3](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cross/Strict.lean) proves the comparison is a strict isomorphism of categories. The proof uses Beck’s criterion on reflexive pairs split by the composite, with preservation by Q alone. Both the product and quotient comparisons are bijective on objects, by transport of structures along isomorphisms and equality of structures over an identity. [Proposition 4.4](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cross/Product.lean) applies separately to left and right Hopf monads.

[Lemma 4.9 and Remark 4.10](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cross/Monadic.lean) hold for arbitrary monads. The restriction functor is monadic exactly when it has a left adjoint, equivalently when the specified reflexive pairs in the target algebra category admit coequalizers. [Extension of scalars](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cross/Extension.lean) uses these coequalizers objectwise. Conversely the unit of any such adjunction exhibits the coequalizer. Reflexive coequalizers in the base and their preservation by P suffice.

[Proposition 4.11](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cross/BimonadInverse.lean) gives the two inverse isomorphisms, including both comonoidal equations, for any choice of left adjoint. [The unit morphism](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cross/Inclusion.lean) has components given by the unit of Q on free T-algebras. Restriction along this morphism recovers the forgetful functor through the comparison. The [monad map from a triangle of right adjoints](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cross/MonadMap.lean) is invertible whenever the intervening functor is an equivalence.

[Lemma 4.2](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cross/Coequalizers.lean) lifts preservation in each tensor variable separately. [Lemma 4.8](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cross/Cancellation.lean) cancels the free Hopf adjunction from any composite by testing the Hopf operators on free algebras and then passing to the reflexive coequalizer. [Proposition 4.13](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cross/HopfQuotient.lean) gives the left, right and two-sided Hopf conclusions for the cross quotient. The left statement uses preservation in the left variable, and the right statement uses preservation in the right variable.

## Augmented bimonads

[Regular](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/Regular.lean) defines the two comparison maps u and v on a trivial T-algebra X. They are the two Hopf operators with unitors inserted. This gives regularity under the one-sided pre-Hopf condition. [Lemma 5.16](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/RegularInverse.lean) identifies the inverse using the unit, the inverse left fusion operator and T applied to the augmentation.

For a left regular augmentation, u identifies the free T-algebra on X with T(𝟙) ⊗ X. Comparing two algebra morphisms out of this tensor product therefore only requires testing them on the generators. This gives the [lax half-braiding](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/Crossing.lean) σ = vu⁻¹ and proves that the [multiplication](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/CentralMonoid.lean) and [coalgebra](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/CentralCoalgebra.lean) commute with σ. In [Lemma 5.15](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/LaxCenter.lean), `Regular.reconstruct` packages the resulting bialgebra in the lax center. [The comparison](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/Comparison.lean) intertwines the monad, comonoidal structure and augmentation. Right pre-Hopfness makes σ invertible.

[Theorem 5.17](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/Equivalence.lean) gives an equivalence of categories for any monoidal category C. Its source uses the four structure maps and a possibly noninvertible half-braiding, with morphisms satisfying the algebra, coalgebra and crossing equations. Its target is the full subcategory of augmented bimonads with left regular augmentation.

* [Realization](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/Realization.lean) sends H to the left action monad H ⊗ − with the [counit augmentation](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/Counit.lean). A bialgebra map f acts by f ⊗ X.
* Conversely [evaluation at the unit](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/Evaluation.lean) recovers f from any augmented bimonad morphism between realizations. Compatibility with u forces all its components to be f ⊗ X. Compatibility with v gives the crossing equation. [Full faithfulness](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/Full.lean) follows by testing the other equations at the unit.
* `Augmented.comparison` is an isomorphism of augmented bimonads with component u at X. `CentralBialg.image_iff` characterizes the essential image, including invariance of regularity under isomorphism.

[Lemma 5.1(a)](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/RecoverAntipode.lean) recovers the antipode by inserting the unit, applying inverse fusion and reading out with the counit. [Proposition 5.4(a)](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/CentralAntipode.lean) checks the crossing equation and uses the coaction on H ⊗ X to invert all left fusion maps. [Corollary 5.18(a)](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/Restriction.lean) restricts realization to an equivalence between lax central left Hopf algebras and augmented left Hopf monads. For augmented bimonads [the pre-Hopf and Hopf tests coincide on each side](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/FusionTransport.lean).

[Lemma 5.1(b)](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/OppositeAlgebra.lean) factors opfusion using the opposite product after reversing tensor order. This step requires only the self-crossing to be invertible. [Proposition 5.4(b)](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/RightFusion.lean) derives invertibility of the entire crossing from the right regularity map v and tests for an opantipode.

[Theorem 5.7 and Corollary 5.18(b)](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/HopfEquivalence.lean) identify central Hopf algebras with augmented Hopf monads. The source is the full subcategory with invertible crossing and invertible central antipode. [The corresponding object in the Drinfeld center](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/CenterObject.lean) has Mathlib’s `HopfObj` structure. [Invertibility of its antipode](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/InverseAntipode.lean) follows by composing the first opantipode identity on both sides with the antipode and applying uniqueness of convolution inverses.

[Corollary 5.9](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/Representation.lean) starts with a bare Hopf monad on a braided category. An isomorphism with a standard realization pulls back the counit augmentation. Conversely, [the compatibility equation](../../CatLib/CategoryTheory/Monoidal/Bimonad/Augmentation/Compatible.lean) forces the recovered crossing to be the ambient braiding. The standard realizations use precisely braided bialgebras with an invertible antipode, via `ofBraided_hopf` and `standardHopf`.

## The induced central coalgebra

[Lemma 6.2](../../CatLib/CategoryTheory/Monoidal/Bimonad/Induced/Comonoidal.lean) proves that tensoring by a lax central coalgebra is a comonoidal comonad exactly when the coalgebra is cocommutative. Necessity follows by testing at the pair of units, then applying the counit on the two outside factors of the fourfold coproduct.

[Lemma 6.5](../../CatLib/CategoryTheory/Monoidal/Bimonad/Induced/Projection.lean) proves the counit and comultiplication equations for both projections from FU. The [left and right coactions](../../CatLib/CategoryTheory/Monoidal/Bimonad/Induced/Coactions.lean) and their interchange are available for any oplax monoidal F.

[Theorem 6.6 and Corollary 6.7](../../CatLib/CategoryTheory/Monoidal/Bimonad/Induced/Representation.lean) use H = F(𝟙). Left pre-Hopfness alone gives the comonad isomorphism FU ≅ H ⊗ −. The proof checks its two comonoidal equations, the crossing equation on every FY, cocommutativity and all the lax central coalgebra axioms. With both pre-Hopf hypotheses, `Induced.inCenter` gives a commutative comonoid object in the Drinfeld center.

## Cotensor products and the hypothesis of Theorem 6.4

The assertion of associativity on [arXiv v4, p. 33](https://arxiv.org/pdf/1003.1920v4#page=33) is false with the definition of cotensorability on that page. It requires preservation of the defining equalizers by H ⊗ −. An associator would also have to compare iterated products involving other tensor factors.

* [The pair and the universal property](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cotensor/Pair.lean) use the coalgebras for the tensor comonad. The pair is coreflexive. [The binary construction](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cotensor/Create.lean) lifts the coaction through the preserved equalizer, using monicity of the twice-tensored inclusion to prove coassociativity.
* Take [H free over ℤ on g and x](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cotensor/Primitive.lean) with g group-like and Δx = g ⊗ x + x ⊗ g. The usual symmetry gives the crossing. H is flat, so H ⊗ − preserves all finite limits. [A square-zero endomorphism D](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cotensor/SquareZero.lean) gives the coaction m ↦ g ⊗ m + x ⊗ Dm.
* Put M = ℤ² with D(a,b) = (2b,0). Give N = ℤ and P = ℤ/2 the zero differential. [M □ N](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cotensor/Kernel.lean) is the first coordinate copy of ℤ with zero differential. [N □ P](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cotensor/Torsion.lean) is ℤ/2, and tensoring D with ℤ/2 gives zero.
* [`Primitive.concrete_sizes` and `Primitive.counterexample`](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cotensor/Associativity.lean) construct all binary products and show that (M □ N) □ P has two elements while M □ (N □ P) has four. The cardinalities hold for **every** choice of the four equalizers with the specified coactions. Even a noncanonical associator is impossible.

This obstructs the construction of the monoidal source of Theorem 6.4 under its stated hypotheses. Lemma 6.3 assumes preservation of coreflexive equalizers by tensoring on both sides with arbitrary objects. The example does not satisfy that stronger assumption.

### A sufficient hypothesis for associativity

[`Cotensor`](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cotensor/System.lean) asks that the defining equalizers be preserved by tensoring with each object on either side. `ofCoreflexive` derives these data from the assumptions of Lemma 6.3. [The triple equalizer argument](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cotensor/Triple.lean) constructs both directions of the associator by balancing at one pair and then the other. [The monoidal structure](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cotensor/Monoidal.lean) includes the regular comodule as unit, the triangle and pentagon, and the forgetful functor’s oplax structure.

[Lemma 6.3](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cotensor/Preservation.lean) holds even for lax crossings. The forgetful functor creates coreflexive equalizers. To interchange one with a cotensor product, first lift through the equalizer on the ambient tensor products. The lifted arrow satisfies the balancing equation by cancellation against the monomorphism on the three tensor factors. This gives preservation in both variables.

[The repaired Theorem 6.4](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cotensor/Recovery.lean) constructs the strong monoidal cofree functor and proves that the adjunction is left Hopf. Invertible crossings give the right Hopf operator as well. On the regular comodule the induced coproduct is Δ, the left projection is the identity and the right projection is the original crossing. Thus the adjunction recovers the given lax central coalgebra.

## The comonadic comparison

[Proposition 6.9](../../CatLib/CategoryTheory/Monoidal/Bimonad/Induced/MonoidalComparison.lean) uses the original hypotheses. The comparison equivalence `K` sends X to FX with its left coaction. On pairs in its image, the middle equalizer is exactly the cotensor inclusion. Transport along the counit isomorphisms supplies the equalizers for all comodules. The product agrees on morphisms, the unit is regular and the comparison tensor constraint followed by the original comonoidal map is the inclusion. This constructs the monoidal structure by transport from the source category. It does not require arbitrary tensor factors to preserve the defining equalizers.

[The Hopf operators](../../CatLib/CategoryTheory/Monoidal/Bimonad/Induced/MiddleHopf.lean) are invertible already from the corresponding pre-Hopf operator and the middle equalizers. Each proof compares the equalizer at a cofree object with a split fork.

## Pre-Hopf modules

[Theorem 6.11 and Remark 6.12](../../CatLib/CategoryTheory/Monoidal/Bimonad/PreHopf.lean) are proved for right Hopf modules. The free functor is an equivalence exactly when T reflects isomorphisms and admits and preserves the coinvariant equalizers. In the reverse construction an isomorphism from a free module gives the equalizer. Its preservation follows from the split descent map. Maschke’s criterion also holds under the right pre-Hopf hypothesis.

[Reversal](../../CatLib/CategoryTheory/Monoidal/Bimonad/Reversal.lean) interchanges the two fusion maps by changing tensor order while leaving the category and monad fixed. This gives [Theorem 6.11 on the left](../../CatLib/CategoryTheory/Monoidal/Bimonad/LeftDescent.lean). `LeftModule.ofCoaction` uses a left coaction M → T(𝟙) ⊗ M in the algebra category. The free coaction is T₂(𝟙,X) after applying T to the inverse left unitor. The coinvariant equalizer compares the coaction with η(𝟙) ⊗ M, inserting the left unitor. On both sides `inverse_limit` realizes the inverse equivalence by a natural family of these equalizers.

## The three descriptions in Theorem 6.14

[The exactness predicates](../../CatLib/CategoryTheory/Monoidal/Bimonad/Induced/Exactness.lean) encode (A) for Hopf monads, (B) for Hopf adjunctions and (C) for cocommutative central coalgebras. The two categories in an adjunction use a common morphism universe, as in mathlib's Beck theorems. Their object universes may differ.

* [Lemma 6.15](../../CatLib/CategoryTheory/Monoidal/Bimonad/Induced/UnitLimit.lean) proves that the unit is an equalizer by splitting the image fork and reflecting its limit. [Lemma 6.16](../../CatLib/CategoryTheory/Monoidal/Bimonad/Induced/FusionLimit.lean) transports that fork by the left Hopf operator. The proof works for the adjunction itself and specializes to the monad by applying the forgetful functor.
* [From (A) to (B)](../../CatLib/CategoryTheory/Monoidal/Bimonad/Induced/FreeExactness.lean), the free adjunction has the required exactness. In the other direction `toMonad` checks (A). The monadic comparison is strong monoidal by `comparisonMonoidal`, and [`free_round_trip`](../../CatLib/CategoryTheory/Monoidal/Bimonad/Induced/RoundTrip.lean) checks that the monad isomorphism respects both comonoidal maps.
* [From (C) to (B)](../../CatLib/CategoryTheory/Monoidal/Bimonad/Induced/CofreeExactness.lean), Lemma 6.3 supplies the canonical cotensor product, so Theorem 6.4 applies with the repaired hypothesis. [From (B) to (C)](../../CatLib/CategoryTheory/Monoidal/Bimonad/Induced/InducedExactness.lean), both Beck comparisons are equivalences and the assumptions of Proposition 6.9 follow. [The comparison is strong monoidal](../../CatLib/CategoryTheory/Monoidal/Bimonad/Induced/CanonicalMonoidal.lean) for the canonical cotensor product. The [isomorphism to the cofree functor](../../CatLib/CategoryTheory/Monoidal/Bimonad/Induced/CofreeComparison.lean) respects the unit and counit of the adjunction and [is monoidal](../../CatLib/CategoryTheory/Monoidal/Bimonad/Induced/RoundTrip.lean).

## Split Hopf monads

[Corollary 5.12](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cross/Split.lean) starts with two Hopf monads and the given bimonad maps `f : T ⟶ P`, `g : P ⟶ T` with `f ≫ g = 𝟙 T`. Only P and tensoring on each side need to preserve reflexive coequalizers. [Preservation for T](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cross/Retract.lean) follows by retraction. Restriction along g [augments the quotient](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cross/Section.lean), so Proposition 4.13 and Theorem 5.7 produce a central Hopf algebra in T-algebras. [Both triangles](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cross/Triangles.lean) identify f with the canonical inclusion and g with the projection from the augmentation. [Changing the augmented factor](../../CatLib/CategoryTheory/Monoidal/Bimonad/Cross/ProductIso.lean) preserves both identifications.

## The regular representation

[Theorem 7.7(a)](../../CatLib/CategoryTheory/Monoidal/Bimonad/Fibre/Hopf.lean) applies to a strong monoidal functor into a category of endofunctors whose underlying action is naturally isomorphic to left tensoring. Evaluation at the unit is a left inverse. The [explicit inverse to the comparison](../../CatLib/CategoryTheory/Monoidal/Bimonad/Fibre/Monadic.lean) works even with different morphism universes, and the comparison is strong monoidal.

[Part (b)](../../CatLib/CategoryTheory/Monoidal/Bimonad/Fibre/Regular.lean) uses full faithfulness of the inclusion into endofunctors. The left adjoint exists exactly when the [coends of e(Y) ⊗ Y∨](../../CatLib/CategoryTheory/Monoidal/Bimonad/Fibre/Coend.lean) exist for every e. Its value is that coend. The paper's right dual Y∨ has evaluation Y ⊗ Y∨ → 1, so this uses mathlib's `LeftRigidCategory`. The right fusion map is invertible. For (c), the duals of the free algebras are obtained by applying the comparison to duals in the source of the right adjoint. Both fusion maps are then invertible.

The bialgebroid results remain open.
