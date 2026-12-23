# The monoidal center and the character algebra

Kenichi Shimizu · [arXiv:1504.01178v3](https://arxiv.org/abs/1504.01178v3) · [Lean](Main.lean) · [Axiom checks](../../Tests/CharacterAlgebra.lean)

## The character embedding

Write U for the forgetful functor from the Drinfeld center and I for any right adjoint. The adjoint algebra A is UI(1). The [end equivalence](../../CatLib/FusionCategory/Characters/Action.lean) identifies maps T → A with natural families T ⊗ X → X, up to the unit constraint. The universal action crosses I(1) past X and applies the counit.

* Theorem 3.8 identifies class functions A → 1 with central endomorphisms of I(1). The [ring construction](../../CatLib/FusionCategory/Characters/Ring.lean) uses this endomorphism algebra and verifies the comonad formula (3.14) for its multiplication. Theorem 3.10 gives multiplicativity of the pivotal partial trace.
* [Additivity](../../CatLib/FusionCategory/Characters/Additivity.lean) holds on arbitrary short exact sequences. The proof uses a local lift of the quotient cup along an epimorphism.
* Theorem 4.1 gives [linear independence](../../CatLib/FusionCategory/Characters/Independence.lean) over a splitting field in arbitrary characteristic. A projective parameter can act by prescribed maps on all simple representatives at once. Choosing one nonzero component isolates its character without dividing by any pivotal dimension.
* Corollaries 4.2 and 4.3 give an injective algebra homomorphism from the exact Grothendieck ring after extension of scalars to k. The corresponding linear map into Hom(A, 1) sends the simple basis to the irreducible characters.

## Composition factors of a coend

[Theorem 4.11](../../CatLib/TensorCategory/CoendFactors.lean) proves (4.10) for every left exact k-linear endofunctor F. Here k is algebraically closed of arbitrary characteristic. The proof also works with a nonsimple tensor unit.

* The [representing kernel](../../CatLib/CategoryTheory/Abelian/DeligneKernelExistence.lean) identifies maps from X ⊠ Y with maps from Y to F(Xᘁ). This construction works over any field.
* [Reindexing](../../CatLib/CategoryTheory/Abelian/DeligneKernelReindex.lean) gives the universal cowedge on (ᘁX) ⊠ F(X). The quasi-inverse of right duality supplies the left dual here.
* [Evaluation at projective covers](../../CatLib/CategoryTheory/Abelian/DeligneKernelFactors.lean) gives the coefficient of Vᵢ ⊠ Vⱼ as the multiplicity of Vⱼ in F(Pᵢᘁ). The notation Xᘁ denotes the right dual in CatLib and corresponds to X* in the paper.

## Semisimplicity

For Theorem 5.9, k is algebraically closed, with objects in the next universe and Hom spaces in the universe of k. In a unimodular pivotal finite tensor category, [equality of dimensions and bijectivity](../../CatLib/FusionCategory/Characters/Semisimplicity.lean) are each equivalent to semisimplicity.

The proof uses [double adjunction](../../CatLib/TensorCategory/Distinguished/DoubleAdjoint.lean) to obtain a [cointegral](../../CatLib/FusionCategory/Characters/Cointegral.lean) with perfect multiplication pairing. If characters span, any generalized element acting by zero on every simple [pairs to zero](../../CatLib/FusionCategory/Characters/Separation.lean) with the entire algebra. Thus the actions separate elements. In coordinates on projective covers this forces the cover of the unit to be an isomorphism. The reverse direction counts dimensions using the twisted Fourier transform (5.16).

## General integrals and the trace formula

* [Theorem 5.1](../../CatLib/FusionCategory/Characters/Fourier/Unimodular.lean) uses the Frobenius criterion for tensor functors and the modular object. For any right adjoint I of U, unimodularity is equivalent both to I being left adjoint to U and to the existence of a nonzero central map I(1) → 1.
* [Propositions 5.2 and 5.6](../../CatLib/FusionCategory/Characters/Fourier/Semisimple.lean) detect sums of units by the canonical action and semisimplicity by any nonzero integral. The four-way criterion includes semisimplicity of End(id) and non-nilpotence of the integral acting on the identity.
* [Proposition 5.5](../../CatLib/FusionCategory/Characters/Fourier/Pairing.lean) constructs the exact pairing inside the center from a nonzero cointegral. Contracting its cup with the counit gives the unique integral pairing to one.
* [Proposition 5.7](../../CatLib/FusionCategory/Characters/Fourier/Trace.lean) is an equality of endomorphisms of the unit. The trace uses the braided closure on p. 22 with a proof of independence of the dual object. The product of the central cup with the endomorphism corresponding to a class function is determined by its image under the counit.
* [Definition 5.8 and (5.14)–(5.17)](../../CatLib/FusionCategory/Characters/Fourier/Duality.lean) give linear equivalences and explicit inverses for the twisted and ordinary Fourier transforms. They use dual conjugation on natural endomorphisms and require no pivotal structure. In the fusion case `CharacterTable.fourier_eq` compares the normalized construction below to this equivalence.

## Fusion categories in arbitrary characteristic

[CharacterTable.equivalence](../../CatLib/FusionCategory/Characters/Conjugacy/Maschke.lean) realizes (6.7) for any right adjoint of the center forgetful functor. Theorem 6.5 identifies four conditions for a pivotal fusion category over an algebraically closed field. The Grothendieck algebra over k is semisimple exactly when the intrinsic dimension is nonzero in k, the center is semisimple, or the induced unit is a semisimple object.

* In the [regular eigenvector](../../CatLib/FusionCategory/Characters/Conjugacy/Regular.lean) the coefficient of each simple is its pivotal dimension. The eigenvalue of left multiplication uses the dual dimension. If the intrinsic dimension vanishes this nonzero element belongs to the Jacobson radical.
* [Maschke’s argument](../../CatLib/FusionCategory/Center/Maschke.lean) gives semisimplicity of the center from nonvanishing. Conversely, for any finite sum of simples the [endomorphism ring](../../CatLib/CategoryTheory/Semisimple/EndRing.lean) is semisimple.
* Theorem 6.6 follows by [testing commutativity](../../CatLib/CategoryTheory/Semisimple/CommutativeEnd.lean) on the simple summands of the induced unit. In positive characteristic the ring being tested is the Grothendieck algebra after extending scalars to k.

## Integrals in a pivotal fusion category

* [Lemma 6.1](../../CatLib/FusionCategory/Characters/Conjugacy/Integral.lean) gives both invariance equations for the projector onto the unit and computes its augmentation.
* [Lemma 6.2](../../CatLib/FusionCategory/Characters/Conjugacy/Frobenius.lean) identifies the symmetric Frobenius trace with the multiplicity of the unit. The duality permutation supplies a dual basis and the explicit isomorphism Θ of (6.5).
* [Lemma 6.3](../../CatLib/FusionCategory/Characters/Conjugacy/Cointegral.lean) identifies categorical cointegrals with the eigenvectors of convolution for the pivotal dimension character. The sum weighted by dual dimensions spans this line even in zero global dimension. Its value on the unit is the intrinsic dimension.
* [Dual conjugation](../../CatLib/FusionCategory/Characters/Conjugacy/Antipode.lean) checks Definition 3.6 on every object. It gives the action on the projectors in (6.2) and the uniqueness of the normalized cointegral in (6.8).

## The Fourier transform

[Central elements](../../CatLib/FusionCategory/Characters/Conjugacy/CentralElements.lean) act on each simple by a scalar. Multiplication is pointwise in these coordinates. Pairing with the internal character multiplies the scalar by the pivotal dimension. The [Fourier transform](../../CatLib/FusionCategory/Characters/Conjugacy/Fourier.lean) uses dualization of the central action and left multiplication against the character sum (6.8).

In [v3, equation (6.10)](https://arxiv.org/pdf/1504.01178v3#page=28), the forward formula sends eᵢ to dᵢ χᵢ* / dim(C). Consequently the inverse sends χᵢ to dim(C) eᵢ* / dᵢ*. The printed denominator dᵢ works exactly when dᵢ = dᵢ*. The [counterexample](../../CatLib/FusionCategory/Characters/Conjugacy/FourierExample.lean) uses complex vector spaces graded by the cube roots of unity. Modifying the dimension-one pivot by the grading character gives dimensions ζ and ζ² on dual lines, for a primitive cube root ζ. The Grothendieck algebra is commutative and the intrinsic dimension is nonzero.

## The character table

[Definitions 6.7–6.8](../../CatLib/FusionCategory/Characters/Conjugacy/ClassSum.lean) take a simple summand of I(1), project onto it and apply inverse Fourier transformation to the corresponding class function. Its class sum divided by the pivotal dimension of the summand gives the average. Theorem 6.9 holds as printed because the dimension in the corrected denominator cancels against the character pairing.

* [Tracing the projection](../../CatLib/FusionCategory/Characters/Conjugacy/ClassTrace.lean) gives the size of the conjugacy class. The comparison with the direct sum model of induction works for any right adjoint.
* When the Grothendieck algebra over k is commutative, [each column](../../CatLib/FusionCategory/Characters/Conjugacy/Evaluation.lean) is an algebra character. Its value on the unit gives Lemma 6.10.
* [Corollary 6.11](../../CatLib/FusionCategory/Characters/Conjugacy/Orthogonality.lean) gives both orthogonality relations and (6.13). Simultaneous evaluation identifies the Grothendieck algebra with all functions on the conjugacy classes. This also gives the class count.
* [Theorem 6.12](../../CatLib/FusionCategory/Characters/Conjugacy/Cyclotomic.lean) puts every entry of a column in the integral ring generated by one root of unity. This step assumes characteristic zero and uses k in Type. The preceding results allow arbitrary characteristic, with nonzero intrinsic dimension for inversion and the table.

The Hopf algebra examples in §5.6 are outside this reader.
