# The relative modular object and Frobenius extensions of finite Hopf algebras

Kenichi Shimizu, [arXiv:1412.0211v3](https://arxiv.org/abs/1412.0211v3).
[Lean reader](Main.lean) · [Axiom checks](../../Tests/RelativeModularObject.lean)

## The categorical formula

Write `L ⊣ F ⊣ I`. The relative modular object χ is characterized by
`L(− ⊗ χ) ≅ I`. Taking one more right adjoint gives `G ≅ F(−) ⊗ χᘁ`.
The [projection formulas](../../CatLib/TensorCategory/RelativeModular/Projection.lean)
recover both orders of tensoring with `G(𝟙)`.

* [Perfect](../../CatLib/TensorCategory/RelativeModular/Perfect.lean) proves the six equivalent conditions of Lemma 4.3. The two further adjoints, existence of χ, the missing exactness of each adjoint and preservation of projectives are equivalent.
* [Adjoints](../../CatLib/TensorCategory/RelativeModular/Adjoints.lean) and [Twists](../../CatLib/TensorCategory/RelativeModular/Twists.lean) give the four natural isomorphisms of (4.4) and uniqueness for each. [Duality of the adjoints](../../CatLib/TensorCategory/RelativeModular/DualAdjoints.lean) gives a natural isomorphism I(Vᘁ) ≅ L(V)ᘁ. Consequently χ [represents](../../CatLib/TensorCategory/RelativeModular/Represent.lean) the functor V ↦ Hom(𝟙,L(V)). Evaluating it on V ⊗ χ shows that χ ⊗ ᘁχ ≅ 𝟙 by Yoneda.
* [Proposition 4.7(2)](../../CatLib/TensorCategory/RelativeModular/Invertible.lean) upgrades this to invertibility when the target is abelian with additive tensor and simple unit. The proof uses the triangle identities and needs no finiteness or field assumptions. This gives all four twists, their outer adjoints (4.5) and the unit identifications (4.6).
* [Proposition 4.7(3)](../../CatLib/TensorCategory/RelativeModular/Centralizer.lean) constructs the relative half-braiding without assumptions on the field. The second right adjoint sends each central object to one centralizing the image of F. [Pulling the crossing back](../../CatLib/TensorCategory/RelativeModular/Crossings.lean) through the first adjoint and applying the second counit detects the hexagon. Taking a left dual at the unit gives the crossing on χ.
* [Formula](../../CatLib/TensorCategory/RelativeModular/Formula.lean) proves
  `χ ≅ α_Dᘁ ⊗ F(α_C) ≅ F(α_C) ⊗ α_Dᘁ`.
  The key step is [projective duality for the second right adjoint](../../CatLib/TensorCategory/Distinguished/DoubleAdjoint.lean), which gives `G(α_C) ≅ α_D`. Thus a perfect functor is Frobenius exactly when it preserves α.

CatLib uses the top of the projective with unit socle for `IsDistinguishedObject`.
This is the paper's α. The categorical statements use CatLib's finite tensor
categories with simple unit. The formula uses an algebraically closed field,
or explicitly supplied perfect projective pairings and invertibility over a
general field. The reader does not derive the general modular object of §3
or the internal braided and
bosonization results of §§5–6.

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
