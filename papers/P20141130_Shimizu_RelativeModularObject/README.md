# The relative modular object and Frobenius extensions of finite Hopf algebras

Kenichi Shimizu, [arXiv:1412.0211v3](https://arxiv.org/abs/1412.0211v3).
[Lean reader](Main.lean) · [Axiom checks](../../Tests/RelativeModularObject.lean)

## The modular object

The field is arbitrary. The categorical results use `FiniteMultitensorCategory`, matching the convention of Definition 2.4 that the tensor unit need not be simple.

* [ProjectiveNakayama](../../CatLib/CategoryTheory/Abelian/ProjectiveNakayama.lean) represents Hom(V,P)* on projective P for every V in a finite abelian category. The proof presents the required module on a projective generator, then passes to retracts of finite sums. [NakayamaCoend](../../CatLib/CategoryTheory/Abelian/NakayamaCoend.lean) proves the universal property in Proposition 3.13, with each copower map expressed as a linear map from the coefficient space. At V = 𝟙 this constructs α.
* [ModularObject](../../CatLib/TensorCategory/Distinguished/ModularObject.lean) proves uniqueness and Proposition 3.12. The construction in the [opposite category](../../CatLib/CategoryTheory/Abelian/NakayamaInverse.lean) gives a preimage of the unit. Moving tensor factors through the pairing produces both inverses of α. Over an algebraically closed field with scalar unit endomorphisms this identifies α with CatLib’s distinguished object, the top of the projective with unit socle.
* [ModularRadford](../../CatLib/TensorCategory/Distinguished/ModularRadford.lean) gives invariance under k-linear equivalences preserving the unit (Corollary 3.14) and the Radford comparison (Theorem 3.16). The crossing gives (3.25) by cancellation on the right. Cancelling on the left gives the equivalent EGNO orientation with a monoidal comparison including the unit law.

## The categorical formula

Write `L ⊣ F ⊣ I`. The relative modular object χ is characterized by
`L(− ⊗ χ) ≅ I`. Taking one more right adjoint gives `G ≅ F(−) ⊗ χᘁ`.
The [projection formulas](../../CatLib/TensorCategory/RelativeModular/Projection.lean)
recover both orders of tensoring with `G(𝟙)`.

* [Perfect](../../CatLib/TensorCategory/RelativeModular/Perfect.lean) proves the six equivalent conditions of Lemma 4.3. The two further adjoints, existence of χ, the missing exactness of each adjoint and preservation of projectives are equivalent.
* [Adjoints](../../CatLib/TensorCategory/RelativeModular/Adjoints.lean) and [Twists](../../CatLib/TensorCategory/RelativeModular/Twists.lean) give the four natural isomorphisms of (4.4) and uniqueness for each. [Duality of the adjoints](../../CatLib/TensorCategory/RelativeModular/DualAdjoints.lean) gives a natural isomorphism I(Vᘁ) ≅ L(V)ᘁ. Consequently χ [represents](../../CatLib/TensorCategory/RelativeModular/Represent.lean) the functor V ↦ Hom(𝟙,L(V)). Evaluating it on V ⊗ χ shows that χ ⊗ ᘁχ ≅ 𝟙 by Yoneda.
* [Proposition 4.7(2)](../../CatLib/TensorCategory/RelativeModular/Invertible.lean) gives invertibility using only rigidity. Evaluating the same representing functor on the other tensor order supplies a left inverse independently. The two inverses are necessarily isomorphic. This gives all four twists, their outer adjoints (4.5) and the unit identifications (4.6).
* [Proposition 4.7(3)](../../CatLib/TensorCategory/RelativeModular/Centralizer.lean) constructs the relative half-braiding without assumptions on the field. The second right adjoint sends each central object to one centralizing the image of F. [Pulling the crossing back](../../CatLib/TensorCategory/RelativeModular/Crossings.lean) through the first adjoint and applying the second counit detects the hexagon. Taking a left dual at the unit gives the crossing on χ.
* [General](../../CatLib/TensorCategory/RelativeModular/General.lean) proves the first three equivalences of Lemma 4.3 under rigidity alone. For finite multitensor categories it applies the constructed pairings in [Formula](../../CatLib/TensorCategory/RelativeModular/Formula.lean) to prove Theorem 4.8
  `χ ≅ α_Dᘁ ⊗ F(α_C) ≅ F(α_C) ⊗ α_Dᘁ`.
  The key step is [projective duality for the second right adjoint](../../CatLib/TensorCategory/Distinguished/DoubleAdjoint.lean), which gives `G(α_C) ≅ α_D`. Thus a perfect functor is Frobenius exactly when it preserves α.

[Cayley](../../CatLib/TensorCategory/Distinguished/Cayley.lean) identifies the coend with Definition 3.10. For the right exact linear functor J(X) = Hom(X,𝟙)* • 𝟙 it proves a bijection Hom(α,M) ≃ Nat(J, (−) ⊗ M) natural in M. [ModularOpposite](../../CatLib/TensorCategory/Distinguished/ModularOpposite.lean) proves Corollary 3.15. Reversing the tensor product leaves α unchanged, while reversing arrows gives the coend pairing on the dual of α.

## Internal modules and integrals

For any augmented algebra A, [IntegralObject](../../CatLib/TensorCategory/RelativeModular/IntegralObject.lean) constructs its object I of right integrals by an equalizer. The invariants of the free module on P are exactly the maps 𝟙 → P ⊗ I. [FreePairing](../../CatLib/TensorCategory/RelativeModular/FreePairing.lean) uses this on projective P to identify the underlying Nakayama object of the trivial module as α ⊗ Iᘁ.

[IntegralCharacter](../../CatLib/TensorCategory/RelativeModular/IntegralCharacter.lean) computes the action on that object. The counit from the free module on P ⊗ A acts on invariants by the character in (5.2). [ModularFunction](../../CatLib/TensorCategory/RelativeModular/ModularFunction.lean) constructs the unique character when I is invertible, and proves this invertibility whenever the underlying Nakayama object is invertible.

[FiniteHopfMonad](../../CatLib/TensorCategory/FiniteHopfMonad.lean) shows that for a right exact linear bimonad on a finite multitensor category either fusion isomorphism implies the other. The missing duals are obtained by [detecting rigidity](../../CatLib/TensorCategory/RigidDetection.lean) through the forgetful functor, using the length of underlying objects. [ModuleFormula](../../CatLib/TensorCategory/RelativeModular/ModuleFormula.lean) then derives the invertible integral, character and modular object from the augmentation and one fusion isomorphism.

For Theorem 5.2 the input to [braided_formula](../../CatLib/TensorCategory/RelativeModular/BraidedFormula.lean) is a Mathlib Hopf object in a braided finite multitensor category. [CentralBialgebra](../../CatLib/TensorCategory/RelativeModular/CentralBialgebra.lean) constructs the comonoidal monad, [GaloisMap](../../CatLib/TensorCategory/RelativeModular/GaloisMap.lean) inverts the Galois map by the antipode identities, and [CentralFusion](../../CatLib/TensorCategory/RelativeModular/CentralFusion.lean) derives the required fusion isomorphism. The result uses (5.1) and presents Iᘁ ⊗ α with the action through χ as in Definition 5.1. No inverse antipode is assumed. [UnimodularModules](../../CatLib/TensorCategory/RelativeModular/UnimodularModules.lean) proves (2) ⇔ (3) of Corollary 5.4 by cancellation of the invertible object.

[BraidedAntipode](../../CatLib/TensorCategory/RelativeModular/BraidedAntipode.lean) applies the other fusion operator to the regular module and proves the antipode monic, hence invertible by finite length. [LeftIntegral](../../CatLib/TensorCategory/RelativeModular/LeftIntegral.lean) transports the right integral by the inverse antipode. Its character is χ ∘ S. [LeftFormula](../../CatLib/TensorCategory/RelativeModular/LeftFormula.lean) proves Corollary 5.3 and the remaining equivalence in Corollary 5.4. Left modules are right modules in the tensor reverse, with tensor order reversed as permitted by Corollary 3.15.

[Bosonization](../../CatLib/TensorCategory/RelativeModular/Bosonization.lean) takes a Hopf algebra B in the Drinfeld center and uses its half-braiding to form the category of left B-modules in the base. [BosonIntegral](../../CatLib/TensorCategory/RelativeModular/BosonIntegral.lean) identifies its object of left integrals with the underlying object of the central integral. The underlying inclusion is monic and invariant, so factors through the universal integral. The comparison is a monomorphism between invertible objects and hence an isomorphism by finite length.

Consequently [Theorem 6.1 and Corollary 6.2](../../CatLib/TensorCategory/RelativeModular/BosonFormula.lean) hold without assuming the extra adjoint of the forgetful functor U. The formula uses U(I)ᘁ ⊗ α with U(χ ∘ S) acting from the left. Unimodularity is equivalent to U(I) ≅ α and the left modular function being the counit.

### Dominance over nonsplit fields

[ProjectiveLifting.preserves](../../CatLib/TensorCategory/Dominance/Projectives.lean) proves that additive dominant strong monoidal functors between finite multitensor categories preserve projectives. The proof tests maps to a fixed object Y against an epimorphism from a projective onto Y. The dimension of the cokernel on Hom spaces is the [lifting defect](../../CatLib/CategoryTheory/Abelian/LiftingDefect.lean).

If the image of a simple cover fails to be projective, [every map](../../CatLib/TensorCategory/Dominance/Support.lean) from that cover to an object with projective image vanishes. The vanishing persists under left tensor products. Taking Y to be the sum of the images of all simple covers gives a [uniform bound](../../CatLib/TensorCategory/Dominance/DefectBound.lean) on the Hom dimension into Y by a multiple of the defect. By dominance a projective generator splits off an image. [Iterating](../../CatLib/TensorCategory/Dominance/Iterate.lean) tensor products with that image forces the ratio of defect to Hom dimension to tend to zero, contradicting the bound. This proves the [Frobenius criterion](../../CatLib/TensorCategory/RelativeModular/Dominant.lean) for dominant exact linear tensor functors without assuming exact adjoints.

### Restriction along a Hopf algebra inclusion

* [RestrictionDominant](../../CatLib/TensorCategory/Module/RestrictionDominant.lean) embeds the free B-module on X into the restriction of the free A-module via X ⊗ i. Every B-module is a quotient of such a free module. Restriction is exact because it commutes with the forgetful functors.
* [RestrictionTensor](../../CatLib/TensorCategory/RelativeModular/RestrictionTensor.lean) lifts the identity tensorator and unit constraint using preservation of coproduct, counit and the crossing. The [shared criterion](../../CatLib/TensorCategory/RelativeModular/RestrictionCriterion.lean) compares the modular objects and cancels the invertible base modular object. In Theorem 5.5, `braided_restriction_iff` works with any chosen integral objects and characters. `braided_extension` constructs them from the inclusion alone. Restriction is Frobenius exactly when I_A ≅ I_B and the character of A restricts to that of B.
* In [Corollary 6.3](../../CatLib/TensorCategory/RelativeModular/BosonRestriction.lean), `Bosonization.extension_criterion` starts with an inclusion in the center. Only the underlying integral objects U(I_A) and U(I_B) have to be isomorphic. Faithfulness detects the character equality in the center. Antipode naturality and invertibility identify the criteria using left and right modular functions. Neither result needs a supplied adjoint.

## The Hopf extension theorem

The proof of (1.3) works over any field. It constructs the map directly.
For `f : B → A`, choose Frobenius functionals λ on each algebra by composing
left integrals of the duals with the antipodes. The [transfer](../../CatLib/HopfAlgebra/RelativeModular/Pairing.lean)
is uniquely determined by

```
λ_B(transfer(x) b) = λ_A(x f(b)).
```

The [winding automorphism](../../CatLib/HopfAlgebra/RelativeModular/Winding.lean) β
uses the paper's right integrals and convolution order. The transfer is right
B-linear and satisfies `transfer(f(b) x) = β(b) transfer(x)`.
Consequently [the comparison](../../CatLib/HopfAlgebra/RelativeModular/Extension.lean)
sends a to the right B-linear map `x ↦ transfer(a x)`. The two bimodule
laws are stated pointwise in `Intertwines`. Bijectivity and the
[untwisted criterion](../../CatLib/HopfAlgebra/RelativeModular/Criterion.lean)
already hold for arbitrary Hopf maps between finite-dimensional Hopf algebras.

For an embedding, [projectivity descends](../../CatLib/HopfAlgebra/RelativeModular/Projective.lean)
from Nichols–Zoeller over the algebraic closure by retracting along a linear
functional taking 1 to 1. [Antipode transport](../../CatLib/HopfAlgebra/RelativeModular/Right.lean)
gives right projectivity and finishes the twisted extension theorem.
The extension is Frobenius exactly when the modular character of A restricts
to that of B.
