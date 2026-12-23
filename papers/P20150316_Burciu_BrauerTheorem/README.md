# On an analogue of a Brauer theorem for fusion categories

Sebastian Burciu, [arXiv:1503.04601v1](https://arxiv.org/abs/1503.04601v1), 16 March 2015. [Lean reader](Main.lean) · [Independent client](../../Tests/BrauerCriterion.lean)

## Definition 3.7 and Theorem 3.9

An object has trivial character kernel when the Frobenius–Perron character is the only complex ring character taking the Frobenius–Perron value on it. Assume the Grothendieck ring is commutative.

* [Based rings](../../CatLib/FusionRing/BrauerCriterion.lean). The proof isolates the weight of the dimension character in the coefficient formula by subtracting successive moments. Each basis element occurs in a power of degree strictly less than the number of distinct character values on the generator.
* [Fusion categories](../../CatLib/FusionCategory/Grading/BrauerCriterion.lean). Every simple object embeds in a tensor power of degree below the rank. This implies generation as a tensor subcategory. The input object may be reducible.

Theorem 3.9 in v1 says “any other object”. Its proof tests simple constituents. The [checked counterexample](../../CatLib/Models/FiniteVectorSpaces/Brauer.lean) uses finite-dimensional vector spaces. The Grothendieck ring is commutative and the tensor unit has trivial character kernel. Every power of it is simple, so two copies of the unit cannot embed together in any one power. For arbitrary objects, `embeds_sum` gives a monomorphism into a finite direct sum of bounded powers, with repetitions allowed.

## Proposition 3.14 and Section 4

* [Powers and generators](../../CatLib/FusionCategory/Grading/GeneratorIndex.lean). Generating the tensor subcategory is equivalent to reaching all simple objects by ordinary powers. Proposition 3.14 follows for arbitrary generators without commutativity. Combined with Theorem 3.9 this gives `trivialKernel_iff_tensorGenerator`.
* [Spectrum](../../CatLib/FusionRing/Grading/PeripheralSpectrum.lean). `tensorIndex` counts distinct complex eigenvalues of left multiplication on the spectral circle. A maximizing eigenfunctional achieves the dimension bound at the unit and hence on all [constituents of powers](../../CatLib/FusionRing/Grading/PowerSupport.lean).
* [Imprimitivity](../../CatLib/FusionRing/Grading/ImprimitivityIndex.lean). For a generating basis element, peripheral phases are exactly the roots of unity of order dividing the order of its universal degree. This counts the eigenvalues and proves the congruence for powers with a common constituent.
* [Theorems 4.1 and 4.2, Corollary 4.4](../../CatLib/FusionCategory/Grading/GeneratorIndex.lean). For a faithful simple object, `indexEquiv` identifies the cyclic group of order the spectral index with the universal group. It sends the standard generator to the degree of the object. The index divides the least positive tensor return.

### Proper generated subcategories

[Theorems 4.1 and 4.2 and Corollary 4.4](../../CatLib/FusionCategory/Grading/GeneratedIndex.lean) hold for every simple object X. The index is measured in the ambient category and the universal group is that of C(X). The [support of all powers](../../CatLib/FusionCategory/Grading/PowerClasses.lean) constructs C(X) and agrees with the tensor Serre closure. [Inclusion](../../CatLib/FusionCategory/Grading/IndexInclusion.lean) preserves the index. In fact [any ring embedding](../../CatLib/FusionRing/Grading/SpectrumInclusion.lean) between these integral algebras preserves the whole left multiplication spectrum. Right translation normalizes eigenfunctionals and Cayley–Hamilton gives the reverse inclusion.

### Character centers

For Definition 4.5 the center consists of complex characters whose value on X has modulus FPdim(X). The [two identities following (4.6)](../../CatLib/FusionRing/Grading/CenterKernel.lean) identify it with the kernel for XX* when X is simple. Intersecting over all simples gives the kernel for the sum of their adjoint products.

[Corollary 4.7](../../CatLib/FusionCategory/Grading/CharacterCenter.lean) gives an explicit bijection for a simple X. The characters in its center in C(X) take every value ξ FPdim(X) exactly once as ξ ranges over the p-th roots of unity, where p is the ambient index. The [uniqueness of normalized eigenfunctionals](../../CatLib/FusionRing/Grading/PeripheralCharacters.lean) forces multiplicativity even for a noncommutative fusion ring.

## Modular categories

[Equation (6.2)](../../CatLib/FusionCategory/Grading/ModularGenerator.lean) identifies the simple labels with all complex ring characters by normalized Hopf links. For a simple tensor generator, [equality of character moduli](../../CatLib/FusionCategory/Grading/GeneratorCharacter.lean) at the generator is equivalent to equality on every simple. For a modular category this holds exactly when the corresponding formal codegree equals the global FP dimension.

For the geometric statements we assume that the ribbon dimensions equal the positive FP dimensions. Under this hypothesis the character kernel detects centralization, and a simple label generates exactly when its only simple centralizer is the unit. [Corollary 6.3 and (6.5)](../../CatLib/FusionCategory/Grading/ModularCharacterCenter.lean) identify the labels in the character center of a simple generator, or the intersection of all simple character centers, with the invertible labels. The positivity assumption matters for the argument in [§6](https://arxiv.org/pdf/1503.04601v1#page=14). Even with the unit as one input, (6.1) would force the ribbon dimensions to be the FP dimensions.

## Proposition 6.7

[Equation (6.8)](https://arxiv.org/pdf/1503.04601v1#page=15) holds for a spherical fusion category over ℂ **if and only if it is pseudo-unitary**. Here the kernel is defined using the Frobenius–Perron value. We specify the central label A of a character χ by χ ∘ F = s_A on Grothendieck rings, where F forgets the half-braiding. This formulation needs no surjectivity of F on rings.

* [The square formula](../../CatLib/FusionCategory/Center/CharacterSquare.lean) computes the codegree of χ ∘ F as the square of the codegree of χ. It uses the induction adjunction and complex conjugation on duals.
* [Unitarity of the normalized S-matrix](../../CatLib/FusionCategory/Center/CharacterVacuum.lean) and its fixed column of unit multiplicities imply that A occurs once in I(𝟙). The value of χ on the adjoint sum times the ribbon dimension of A equals the spherical global dimension. Conversely, each multiplicity-one row [descends uniquely](../../CatLib/FusionCategory/Center/CharacterDescent.lean) via the action on its line in I(𝟙).
* [Under pseudo-unitarity](../../CatLib/FusionCategory/Center/CharacterKernel.lean) the norm of the ribbon dimension of A is its FP dimension, even for a signed spherical structure. An invertible A in I(𝟙) forgets to the unit. Applying this to the Perron character alone [forces pseudo-unitarity](../../CatLib/FusionCategory/Center/AdjointKernel.lean).
* [The other Galois conjugate of Fibonacci](../../CatLib/Models/Fibonacci/OtherRoot.lean) is spherical and its intrinsic global dimension differs from its FP dimension. This gives a [counterexample](../../CatLib/Models/Fibonacci/AdjointKernel.lean) to (6.8) for every choice of spherical pivot on that category.

## Hopf representations

For a finite-dimensional bialgebra, [leftKernel](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/Basic.lean) tests the action of a on X ⊗ M against its action on the first factor alone. Taking X regular recovers equation (5.1). The [slice test](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/Coideal.lean) proves that this is a left coideal subalgebra and is the largest one acting trivially on M.

[Corollary 5.8](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/Generation.lean) holds for semisimple Hopf algebras over an algebraically closed field, without a commutativity or characteristic assumption. The objects generated by M are exactly those on which its left kernel L acts by the counit. One direction uses tensor powers. In the other direction the projector e onto the generated simple blocks belongs to L because it [commutes with tensoring on the right](../../CatLib/FusionCategory/RightSupportProjector.lean) by M. Triviality of the L-action forces e to act as the identity.

[Proposition 5.2(1)](../../CatLib/FusionCategory/Dimension/RegularInclusion.lean) holds in both directions. The unit entry of the product of regular matrices computes the dimension of the intersection, which detects inclusion.

[Proposition 5.2(2)](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/Retraction.lean) holds over any field for any finite-dimensional Hopf algebra H. For left coideal subalgebras L and K, with K normal, H L⁺ ⊆ H K⁺ if and only if L ⊆ K.

The proof constructs a K-linear projection p from H onto K. [Weighting composition factors](../../CatLib/CategoryTheory/Abelian/HomWeight.lean) by the dimension of their Hom space into K gives an upper bound on the dimension of maps into K. Tensoring with H takes the regular K-module to [dim H copies of itself](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/TensorAction.lean) and increases Hom dimensions by [at least that factor](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/Growth.lean). The bound is therefore attained on H tensored with any simple quotient of K, including the counit module. This lets the identity of K extend to H. [Convolution of the antipode with p](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/Augmentation.lean) kills H K⁺ and recovers the inclusion. In characteristic zero for semisimple H the [regular trace](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/TraceRetraction.lean) gives a second construction of p.

[The Hopf image](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/Quotient.lean) is the quotient by H L⁺. The whole kernel ideal is H(1−e). The [coinvariant test](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/Coinvariants.lean) recovers L from the coproduct and the quotient map, giving Proposition 5.2(2) for left kernels. These Hopf image statements use H and the field in the same universe.

### The left kernel and the character kernel

[The character test](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/CharacterTest.lean) proves (5.6) for any nonzero left coideal V on which every character χ restricts to μ(χ) times the counit. This includes (5.10) of Remark 5.9 without commutativity. The character equality for X propagates to the entire generated category, in particular to the regular representation of the Hopf quotient E. The [regular trace criterion](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/IntegralTest.lean) forces the image of V in E into the scalar line. Applying this to every left slice of the coproduct recovers the left kernel condition.

[Theorem 5.5](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/LabelExhaustion.lean) constructs the labels for a finite-dimensional semisimple Hopf algebra over any algebraically closed field k of characteristic zero with commutative Grothendieck ring. The label takes values in k. For the spectral version, `character_kernel_complex` embeds its algebraic values in ℂ and compares them with FP dimension simultaneously for every module. The underlying field and algebra can inhabit any common universe. The only data in `character_kernel` beyond these assumptions are the module and a character.

* [Induction of the unit](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/ClassMap.lean) identifies the underlying vector space with H. Its coaction is Δ and its action is the left adjoint action. The dual operators use the inverse antipode as in (5.3).
* [Multiplicity one](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/SimpleClass.lean) from Shimizu’s Theorem 6.6 (paper #32) and the [simple projections](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/Pieces.lean) give the decomposition (5.4). A normal left coideal is a sum of these minimal subspaces.
* [Traces on a simple summand](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/ClassCharacter.lean) are proportional to the counit. The coefficients [define a ring character](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/TraceLabel.lean). Independence of character rows proves exhaustion. Averaging an element of counit one under the adjoint action gives a central element with the prescribed traces, which proves uniqueness.

### The index and the left center

Let X be a nonzero module over a semisimple Hopf algebra H over an algebraically closed field of characteristic zero. Assume the character ring is commutative. Write L for its left kernel, LZ for the left kernel of X ⊗ X* and E for H//L.

* [Theorem 5.11, corrected](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/CenterIndex.lean). The image of LZ in E is a central Hopf subalgebra isomorphic to the group algebra of a cyclic group of order equal to the index of X. The kernel of the restriction is LZ L⁺. If X is simple, this image is the largest central Hopf subalgebra of E. [Maximality](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/Maximal.lean) even tests all central bialgebra morphisms into E.
* [Contraction](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/Scalar.lean) gives a scalar action on each [tensor power](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/Powers.lean). Common constituents force [periodicity](../../CatLib/FusionRing/Grading/PeriodicScalars.lean) with the return gcd. [Interpolation](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/Interpolation.lean) expresses the resulting element as a polynomial in a scalar grouplike. Conversely each such grouplike [lifts to LZ](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/Lift.lean) by extending by zero on the other simple blocks.
* The [printed order assertion](https://arxiv.org/pdf/1503.04601v1#page=13) for the **largest** central Hopf subalgebra fails for reducible X. In the [checked counterexample](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/Regular.lean), H is the algebra of functions on any nontrivial finite abelian group G and X is the regular module. The left kernel consists of scalars, E is commutative of dimension |G|, and the index is one.

## Check

```sh
lake build papers.P20150316_Burciu_BrauerTheorem.Main
lake env lean -DautoImplicit=false Tests/BrauerCriterion.lean
```
