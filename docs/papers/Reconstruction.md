# 71–80 · Reconstruction and Hopf algebras

[Paper list](README.md) · [Paper catalog](../../papers/README.md) · [Standalone applications and axiom checks](../../Tests/InfluentialReconstruction.lean)

Given a category of representations, how much algebra can we recover? Start with the linear category in 71–72. The tensor product then controls the coproduct, the associator measures a possible failure of coassociativity, and duality supplies an antipode. For the converse direction, [78](#p78) reconstructs a quasi-antipode on the algebra we started with.

```mermaid
flowchart LR
  P["71 · Pointed coalgebras"] --> D["72 · Deligne products"]
  F["73 · Frobenius functors preserve duality"] --> W["74 · Weak Hopf reconstruction"]
  E["Endomorphisms of a fiber functor"] --> W
  E --> Q["75 · Quasi-monoidal reconstruction"]
  E --> B["76 · Double from the center"]
  A["77 · Quasi-Hopf modules and duality"] --> Q
  A --> S["78 · Rigidity criterion"]
  Q --> S
  A --> N["79 · Restricting the regular module"]
  I["Integral pairing and involutivity"] --> L["80 · Semisimplicity of representations"]
```

## Linear categories and tensor products

<a id="p71"></a>
### 71 · Mitsuhiro Takeuchi, [Morita theorems for categories of comodules](https://zbmath.org/0385.18007) (1977)

[Lean reader](../../papers/P1977_Takeuchi_ComoduleMoritaTheorems/Main.lean)

**Finite-comodule presentations over arbitrary fields.** [The reconstruction](../../CatLib/HopfAlgebra/Takeuchi.lean) supplies a coalgebra `A` and a linear equivalence of an essentially small locally finite abelian category with finite-dimensional right `A`-comodules. Each simple `S` is realized in dimension `dimₖ End(S)`. This condition determines `A` up to coalgebra isomorphism. Indeed, any nonzero vector in the image of `S` generates the space under `End(S)`, since every nonzero endomorphism is invertible and the dimensions agree. A [natural transformation nonzero on simples](../../CatLib/CategoryTheory/Abelian/SimpleLineUniqueness.lean) is therefore invertible, and the two coends agree. The uniqueness assertion uses this dimension condition on both presentations. The general criterion for equivalence of unrestricted comodule categories via bicomodules is separate.

**Pointed presentation and uniqueness.** Use the finite-comodule formulation in [Etingof, Gelaki, Nikshych and Ostrik, Theorem 1.9.15](https://math.mit.edu/~etingof/egnobookfinal.pdf#page=31). For an essentially small, split, locally finite abelian category over `k`, [the construction](../../CatLib/HopfAlgebra/Takeuchi.lean) produces a pointed coalgebra `A` and a linear equivalence with finite-dimensional right `A`-comodules. The coalgebra may be infinite-dimensional. Splitting holds automatically over an algebraically closed field.

Two pointed presentations yield [an isomorphism of coalgebras](../../CatLib/HopfAlgebra/PointedUniqueness.lean). Pointedness forces the two forgetful functors to send each simple to a line. The result concerns uniqueness up to isomorphism and does not assert uniqueness of the isomorphism. The title links to the bibliographic record.

<a id="p72"></a>
### 72 · Ignacio López Franco, [Tensor products of finitely cocomplete and abelian categories](https://arxiv.org/abs/1212.1545) (2012)

[Lean reader](../../papers/P2012_LopezFranco_TensorProducts/Main.lean)

**Proposition 21 over an arbitrary field.** For coalgebras `A` and `B`, the exterior product of finite right comodules exhibits the finite comodules over `A ⊗[k] B` as a [Deligne product](../../CatLib/HopfAlgebra/ComoduleTensor/Deligne.lean). For any two essentially small linear abelian categories with finite-dimensional Hom spaces and objects of finite length, `exists_deligneTensorProduct_of_locallyFinite` transports this universal property along [coalgebra presentations](../../CatLib/HopfAlgebra/Takeuchi.lean). The product is again locally finite.

The key point over a nonsplitting field is the [calculation on a simple object](../../CatLib/CategoryTheory/Abelian/SimpleLineCovers.lean). The restricted Hom from the sum of projective covers takes a simple `S` to a copy of `End(S)`. This can have dimension greater than one. It is finite-dimensional and nonzero, so [finite-length induction](../../CatLib/CategoryTheory/Abelian/RestrictedHom.lean) gives a faithful exact functor with finite-dimensional values. Its coend supplies a coalgebra without a pointedness requirement.

For [finite abelian categories](../../CatLib/TensorCategory/Center/FiniteProducts.lean), the product is itself finite abelian over any field. The paper’s criterion for arbitrary abelian categories remains separate.

## Duality and reconstruction

<a id="p73"></a>
### 73 · Brian Day and Craig Pastro, [Note on Frobenius monoidal functors](https://arxiv.org/abs/0801.4107v2) (2008)

[Lean reader](../../papers/P2008_Day_Pastro_FrobeniusMonoidalFunctors/Main.lean)

**Theorem 2 and Proposition 7.** For a Frobenius monoidal functor `F`, [transport an exact pairing](../../CatLib/CategoryTheory/Monoidal/FrobeniusPairing.lean) by applying the lax product to the inputs of the cap and the oplax coproduct to the outputs of the cup. The two mixed associativity identities suffice. The pairing agrees definitionally with the existing construction when `F` is separable.

If `a : F ⟶ G` is both monoidal and comonoidal, the components at a dual pair preserve these two maps. The mate of the second component [inverts the first](../../CatLib/CategoryTheory/Monoidal/FrobeniusTransformations.lean). This gives pointwise invertibility at each right-dualizable object and a natural isomorphism on a right rigid source, without requiring a rigid target.

<a id="p74"></a>
### 74 · Micah Blake McCurdy, [Graphical Methods for Tannaka Duality of Weak Bialgebras and Weak Hopf Algebras in Arbitrary Braided Monoidal Categories](https://arxiv.org/abs/1110.5542) (2011)

[Lean reader](../../papers/P2011_McCurdy_GraphicalTannakaDuality/Main.lean)

**Theorems 1 and 2, vector space target.** Take a left-exact linear functor from a finite abelian monoidal category to finite-dimensional vector spaces with a separable Frobenius structure. Its endomorphisms form a [weak bialgebra](../../CatLib/TensorCategory/Reconstruction/Weak/Bialgebra.lean). Duals in the source give the [weak antipode](../../CatLib/TensorCategory/Reconstruction/Weak/Antipode.lean). Mathlib uses `RightRigidCategory` for the convention with cup `𝟙 ⟶ X ⊗ Xᘁ`.

The [bimodule construction](../../CatLib/TensorCategory/Reconstruction/Weak/Reconstruction.lean) supplies such a structure from a [normalized Frobenius system](../../CatLib/HopfAlgebra/Weak/FrobeniusSystem.lean) with `∑ᵢ pᵢqᵢ = 1`. For a right rigid source and a faithful exact functor with bimodule tensor structure over a finite-dimensional semisimple base and algebraically closed field, it identifies the target subalgebra and proves the tensor comparison is an equivalence. The general braided target remains open here.

<a id="p75"></a>
### 75 · Shahn Majid, [Tannaka–Krein theorem for quasi-Hopf algebras and other results](https://doi.org/10.1090/conm/134/1187289) (1992)

[Lean reader](../../papers/P1992_Majid_QuasiHopfTannakaKrein/Main.lean)

**Finite-dimensional reconstruction.** A [quasi-fiber functor](../../CatLib/TensorCategory/FiberFunctor.lean) is faithful, exact, linear and finite-dimensional on objects. It comes with a natural tensor isomorphism and a unit isomorphism, without an associativity constraint on the tensor comparison. Comparing the two ways of multiplying three factors records the associator on `End F`. The [comparison](../../CatLib/TensorCategory/Reconstruction/Quasi/Comparison.lean) normalizes the unit constraints and identifies the original functor with the forgetful functor on finite modules. For normalized unit constraints and a finite [ring category](../../CatLib/TensorCategory/TensorStructure.lean) with scalar endomorphisms of the unit, right duals yield a [quasi-antipode](../../CatLib/TensorCategory/Reconstruction/Quasi/Antipode.lean).

This is the finite, endomorphism-algebra version of reconstruction. The [classification](../../CatLib/TensorCategory/Reconstruction/Quasi/HopfClassification.lean) passes to equivalence classes of rigid finite categories with quasi-fiber functor and gauge classes of finite quasi-Hopf algebras. It leaves the infinite-dimensional coalgebra version aside.

## Doubles and quasi-Hopf algebras

<a id="p76"></a>
### 76 · Vladimir G. Drinfeld, [Quantum groups](https://maths-people.anu.edu.au/~nwhite/crystals/drinfeldICM.pdf#page=19) (1987)

[Lean reader](../../papers/P1987_Drinfeld_QuantumGroups/Main.lean)

**§13, the quantum double.** For a finite-dimensional Hopf algebra `H`, the [presentation by cross relations](../../CatLib/HopfAlgebra/QuantumDouble/Presented.lean) identifies the ordered product of `H` and its coopposite dual with the underlying vector space of the quotient. In particular `dim D(H) = (dim H)²`. The quotient carries a Hopf structure, and [the canonical tensor in dual bases](../../CatLib/HopfAlgebra/QuantumDouble/UniversalR.lean) is its universal R-matrix.

The same presentation is compared with reconstruction from the Drinfeld center of the representation category. The equivalence identifies the underlying vector space functors monoidally. This entry concerns the double, leaving quantization of Lie bialgebras aside.

<a id="p77"></a>
### 77 · Vladimir G. Drinfeld, [Quasi-Hopf algebras](https://www.mathnet.ru/eng/aa53) (1989)

[Lean reader](../../papers/P1989_Drinfeld_QuasiHopfAlgebras/Main.lean)

**Representations, twists and duality.** The [monoidal structure](../../CatLib/HopfAlgebra/QuasiRep/Monoidal.lean) on finite modules uses the coproduct for the tensor action and the associator for reassociation. A [gauge equivalence](../../CatLib/HopfAlgebra/QuasiRep/Gauge.lean) gives a tensor equivalence compatible with the underlying quasi-fiber functors.

The [duality construction](../../CatLib/HopfAlgebra/QuasiRep/Dual.lean) uses the antipode and distinguished elements `α` and `β` to modify the ordinary dual action, cap and cup. Bijectivity of the antipode gives duals on both sides. For finite-dimensional algebras, [78](#p78) discharges bijectivity. The entry covers the algebraic constructions and excludes the analytic theory of associators.

<a id="p78"></a>
### 78 · Peter Schauenburg, [Two characterizations of finite quasi-Hopf algebras](https://arxiv.org/abs/math/0207069) (2002)

[Lean reader](../../papers/P2002_Schauenburg_FiniteQuasiHopfAlgebras/Main.lean)

**Theorem 3.1 (1) ↔ (2) and Theorem 4.1.** For a finite-dimensional quasi-bialgebra `Q` over any field, [the rigidity criterion](../../CatLib/TensorCategory/Reconstruction/Quasi/RigidityCriterion.lean) proves `Q.IsQuasiHopf` if and only if the category of finite left modules with its given associator is rigid. In fact, right rigidity in Mathlib's convention suffices.

Apply [75](#p75) to the forgetful functor. The regular action identifies the original algebra with the endomorphisms of that functor. Preservation of the counit, coproduct and associator lets us [pull the reconstructed triple back](../../CatLib/HopfAlgebra/QuasiRep/TransportAntipode.lean) to the original algebra. [Finite-dimensional bijectivity](../../CatLib/HopfAlgebra/QuasiRep/FiniteAntipode.lean) finishes the argument. The additional characterization via Hopf bimodules is separate.

## Freeness and semisimplicity

<a id="p79"></a>
### 79 · W. D. Nichols and M. B. Zoeller, [A Hopf algebra freeness theorem](https://doi.org/10.2307/2374514) (1989)

[Lean reader](../../papers/P1989_Nichols_Zoeller_HopfAlgebraFreeness/Main.lean)

**Freeness over any field.** For an injective bialgebra map `f : B →ₐc[k] H` between Hopf algebras, finite dimension of H suffices. Lean constructs [left coordinates](../../CatLib/HopfAlgebra/QuasiRep/NicholsZoellerField.lean) and [right coordinates](../../CatLib/HopfAlgebra/QuasiRep/NicholsZoellerRight.lean) of size n with dim H = n dim B. Right coordinates use the two bijective antipodes. The field may be finite or imperfect.

The [basis construction over the algebraic closure](../../CatLib/HopfAlgebra/QuasiRep/Freeness.lean) also applies to strict embeddings of finite quasi-Hopf algebras there. For the Hopf case, [Noether–Deuring](../../CatLib/HopfAlgebra/FiniteModuleRep/NoetherDeuring.lean) descends the resulting module isomorphism. A [finite subalgebra](../../CatLib/LinearAlgebra/FiniteScalarDescent.lean) contains all its coefficients. Restriction of scalars then gives an isomorphism of equal positive numbers of copies. [Krull–Schmidt cancellation](../../CatLib/CategoryTheory/Abelian/CancelCopies.lean) recovers the isomorphism over k. The proof works over finite and imperfect fields.

**Relative Hopf modules.** [`RelativeHopfModule.free`](../../CatLib/HopfAlgebra/NicholsZoellerRelative.lean) proves freeness of every left B-module M with a left H-coaction that is B-linear for the diagonal action on H ⊗ M. There is no finiteness assumption on M. For [finite M](../../CatLib/HopfAlgebra/RelativeHopfFree.lean), two changes of coordinates show that dim H copies of M form a free B-module. Applying Hom into the counit representation counts the free summands and [permits cancellation](../../CatLib/HopfAlgebra/FiniteModuleRep/FreeCopies.lean). In general, every nonzero [stable quotient](../../CatLib/HopfAlgebra/LeftCoactionSubquotient.lean) contains a nonzero finite relative module obtained by taking the B-span of the coefficients of one vector. [Lifting its basis](../../CatLib/LinearAlgebra/FreeFiltration.lean) extends any partial basis with stable span. Maximality gives a basis of M. The relative statement here uses the left action and left coaction convention.

<a id="p80"></a>
### 80 · Richard G. Larson and David E. Radford, [Finite-dimensional cosemisimple Hopf algebras in characteristic 0 are semisimple](https://doi.org/10.1016/0021-8693(88)90107-X) (1988)

[Lean reader](../../papers/P1988_Larson_Radford_CosemisimpleHopfAlgebras/Main.lean)

**Main implication and representation criterion.** For a finite-dimensional Hopf algebra over any field of characteristic zero, [the new criterion](../../CatLib/HopfAlgebra/LarsonRadfordCriterion.lean) identifies cosemisimplicity with `S² = 1` and with every finite-dimensional representation being a finite biproduct of simple representations.

Cosemisimplicity gives semisimplicity of the coopposite dual. Apply [involutivity](../../CatLib/HopfAlgebra/LarsonRadfordInvolutive.lean) there and test on every linear functional to recover `S² = 1` on the original algebra. Now `tr(S²) = dim H ≠ 0`, so the [integral pairing trace criterion](../../CatLib/HopfAlgebra/IntegralPairingTrace.lean) gives semisimplicity. This argument works without a splitting assumption.
