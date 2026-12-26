# Quantum topology proofs used by CatLib

This directory contains selected Lean declarations from
[formal-math-library/quantum-topology at 4934c65](https://github.com/formal-math-library/quantum-topology/tree/4934c65b02a1a91fbdcd7ddc4a69bfd1e335ccbf/library).
Paths under `Canon/` correspond to the same paths under `library/Canon/` in that revision.
The upstream [NOTICE](NOTICE) and [attributions](ATTRIBUTION.md) are preserved verbatim
and cover the original distribution. Only the source files present here are included.
The code is licensed under [Apache 2.0](LICENSE). The upstream text license is
[CC BY 4.0](LICENSE-CC-BY-4.0).

The CatLib adaptations use Lean and Mathlib 4.35. They select proof dependencies,
remove unrelated declarations, adapt the module headers and imports, and update
the endomorphism, tensor induction and categorical APIs. The proof modules build
as part of the same Lake package. No upstream binary artifacts or statement
placeholders are used.

## Finite tensor categories

[Shimizu's nondegeneracy theorem](../../CatLib/TensorCategory/Center/CoendPairing.lean)
uses the coend pairing, dual translation, Deligne multiplication and transparent
objects from R959–961. CatLib supplies the abelian structure of the center, the
exact forgetful functor and the criterion for its own Deligne center lift.
The public statements use `HopfDouble.integrand`, Mathlib's coend and CatLib's
finite tensor category instances. The supporting proofs are private imports.

## Intrinsic dimensions and the Verlinde formulas

* [The center dimension theorem](../../CatLib/FusionCategory/Center/IntrinsicDimension.lean)
  uses R510 with fusion of the center as its only extra hypothesis over an
  algebraically closed field. R220 and CatLib’s central Maschke theorem
  discharge it in characteristic zero. The dual category, Morita invariance,
  grading and equivariantization formulas use this common result.
* [The split Müger criterion](../../CatLib/Modular/SplitCriterion.lean)
  retains the dimension condition from R506 and R509 in arbitrary characteristic.
* [R565 and R566](../../CatLib/QuantumTopology/Verlinde.lean) have the same
  dual output index and input-column convention as CatLib. The
  [categorical consequences](../../CatLib/Modular/VerlindeOver.lean) include
  the characteristic polynomial and spectrum of each fusion matrix.

## Centralizers and Drinfeld centers

* [The Deligne product comparison](../../CatLib/QuantumTopology/Deligne.lean)
  converts Hom tensor isomorphisms and finite biproduct decompositions
  into the equivalence of the specified right exact lift. R160 applies
  with nonzero intrinsic dimension of the nondegenerate subcategory. R508
  gives the [multiplication equivalence](../../CatLib/FusionCategory/MugerDecomposition.lean)
  for a modular subcategory of a premodular category.
* [R507](../../CatLib/QuantumTopology/CenterFactorization.lean) treats the
  reversed braiding and also the ordinary opposite via duality. The lift
  is definitionally the functor used for finite tensor categories. This
  also removes the characteristic restriction on factorization without
  assuming a ribbon structure.
* [The pivotal comparison](../../CatLib/QuantumTopology/Pivotal.lean)
  exchanges the names of the two traces. For R505 and R562 the
  [center comparison](../../CatLib/QuantumTopology/CenterRibbon.lean)
  identifies the twists through the forgetful functor and changes the
  chosen duals. Both Gauss sums equal the intrinsic dimension, including
  in positive characteristic when that dimension is nonzero.

## Congruence and cyclotomic data

* The comparison of [S and T](../../CatLib/QuantumTopology/ModularMatrices.lean)
  reindexes the simple objects, including the dual row convention for S.
  [R473–475](../../CatLib/Modular/ProjectiveCongruenceOver.lean) give the exact
  projective level, a finite quotient with its two generators, and
  [unitarity and algebraicity](../../CatLib/Modular/FormalCodegree.lean).
  The order of the translation works in any characteristic. The congruence
  theorem uses characteristic zero.
* [R567](../../CatLib/Modular/VafaDimensionBound.lean) gives the algebraic
  integer bound on each twist order in a premodular category. Bézout's
  identity yields the bound on the least common period. The independent
  [formal codegree argument](../../CatLib/Modular/PremodularTwistBound.lean)
  remains available.
* [R568–569](../../CatLib/Modular/CyclotomicRibbon.lean) supply the cyclotomic
  lift of the projective action and conjugation of the Gauss sums.
  The [field bound](../../CatLib/Modular/RibbonLevelField.lean) uses the
  category's exact twist level in the modular case. In the premodular case,
  the twist level of the spherical center works simultaneously for all
  dimensions, twists, Hopf links and both Gauss sums.
* [The Deligne comparison](../../CatLib/QuantumTopology/DeligneUniversal.lean)
  also goes from right exact extensions to the Hom and biproduct description.
  This lets the [summation formula from R569](../../CatLib/QuantumTopology/DeligneMoments.lean)
  apply to both [Witt products](../../CatLib/FusionCategory/Witt/ProductGaussSums.lean)
  and [Müger decompositions](../../CatLib/FusionCategory/MugerGaussSums.lean).
  All signed higher Gauss sums multiply and the twist level is the least
  common multiple of the two levels. [Reversing the braiding](../../CatLib/Modular/ReverseRibbonData.lean)
  negates the index. [Cyclotomic conjugation](../../CatLib/Modular/CyclotomicRibbon.lean)
  does the same in characteristic zero.

## Rank finiteness

The following arguments use CatLib's native definitions and proofs. They can
be checked together in [ModularRankFiniteness](../../results/ModularRankFiniteness.lean).

* R221 uses the [weighted class equation](../../CatLib/FusionCategory/Finiteness/IntegralRank.lean)
  and [reconstruction of a single normalized twist](../../CatLib/TensorCategory/Reconstruction/Quasi/GaugeCriterion.lean).
  The [matrix-block statement](../../CatLib/FusionCategory/Finiteness/HopfRank.lean)
  allows arbitrary algebra universes.
* R226 bounds the [rank of the center](../../CatLib/FusionCategory/Finiteness/CenterRank.lean)
  using the symmetric intersection of the two braided embeddings. A
  [complex model](../../CatLib/FusionCategory/Finiteness/RankTransfer.lean) transfers
  the resulting dimension bound to algebraically closed fields of characteristic zero.
* R227 uses [gauging and marked categories](../../CatLib/FusionCategory/Finiteness/CrossedRank.lean)
  and [inversion of crossed equivalences](../../CatLib/TensorCategory/Crossed/EquivalenceOperations.lean).
  It requires a fixed finite group and allows nonfaithful gradings.

## Pointed braided categories

* R606 supplies the unrestricted kernel argument and the divisible-coefficient
  construction in [abelian cohomology](../../CatLib/GroupTheory/AbelianTraceGeneral.lean).
  The [quotient comparison](../../CatLib/QuantumTopology/AbelianCohomology.lean)
  intertwines both trace and pullback. The finite cyclic construction remains
  available for arbitrary coefficients.
* [R605](../../CatLib/QuantumTopology/Pointed.lean) identifies homogeneous
  lines in CatLib's graded model with the delta objects of the matrix model.
  [Lifting an isometry](../../CatLib/FusionCategory/Pointed/Isometry.lean)
  specifies all simple images, including the odd line in the comparison of
  the two models of super vector spaces.
* [R607–608](../../CatLib/QuantumTopology/PreMetric.lean) use the intrinsic
  group of invertible classes. The radical detects transparency, and the
  polar pairing is perfect exactly when its radical is trivial, in arbitrary
  characteristic.

## Twisted centers

R1102 and R1103 use the graded matrix category, the positive twist of its
Drinfeld center, and the Mignard–Schauenburg calculations. The two starting
points are the [order 55 construction](Canon/Lemmas/TensorCat/MignardSchauenburg/OrderFiftyFive.lean)
and the [family of arbitrary size](Canon/TensorCat/SameModularData/Proofs.lean).
Only the trace identities required in this calculation are included.

CatLib's [fixed-cocycle equivalence](../../CatLib/QuantumTopology/VecG.lean)
and [ribbon comparison](../../CatLib/QuantumTopology/Ribbon.lean) transfer
these proofs to [right modules of the twisted double](../../CatLib/Modular/MignardSchauenburg.lean).
The [paper guide](../../papers/P20170809_Mignard_Schauenburg_ModularData/README.md)
describes the normalization and the consequences for rank finiteness.

## Four-dimensional state sum

R1501 and R1502 give the [oriented bistellar and PL invariance proofs](Canon/DouglasReutter/SingularManifold/Proofs.lean).
They combine the local (3,3), (2,4) and (1,5) calculations with vertex exchanges,
a comparison of skeletons and the singular version of Pachner's theorem.
The [formula](Canon/DouglasReutter/Invariant.lean) sums over object, 1-morphism
and basis labels. It applies to spherical prefusion 2-categories over an algebraically
closed field of characteristic zero.

The PL arguments use [CatLib's finite barycentric coordinates](../../CatLib/Topology/Barycentric.lean).
The scalar identification of endomorphisms of the unit factors through
`End.linearEquiv` so the trace and its pairing act on the original hom spaces.

## Minimal nondegenerate extensions

The [existence proof](Canon/ModularExtension/MinimalClasses/Existence.lean)
is selected from R1455 in `Canon.ModularExtension.MinimalClasses.Proofs`.
It constructs the charged component inside the Drinfeld center, corrects
the associator and braiding, and proves the centralizer and global dimension
identities. This file can be imported separately from the classification
of the sixteen extensions.

CatLib's [super vector spaces](../../CatLib/QuantumTopology/SuperVec.lean)
agree with the graded matrix category by their self-braiding forms.
[Minimality](../../CatLib/QuantumTopology/MinimalExtension.lean) compares the
centralizers for the given embedding. [The resulting existence theorem](../../CatLib/FusionCategory/SuperWitt/ExtensionExistence.lean)
gives the two dimension identities and the surjection onto the super-Witt group.

R1456–1457 use the [classification for the fermionic unit](Canon/Lemmas/ModularExtension/Minimal/Classes.lean)
and the [relative-product relation](Canon/Lemmas/ModularExtension/Relative/Torsor.lean).
The relation records the monoidal comparison of embeddings. It has a unique
product and unique division by a chosen extension. The calculation for the
unit uses matrix models of the Ising, cyclic and Klein cases.

For the unitary existence step of R488, the [odd ambient category](Canon/Other/Proofs/Lemmas/Category/ModularExtension/OddAmbientOfCentre.lean)
and its [coefficients](Canon/Other/Proofs/Lemmas/Category/ModularExtension/OddAmbient/Scalars.lean)
give an [extension with a dagger](Canon/Other/Proofs/Lemmas/Category/ModularExtension/OddAmbient/Extension.lean).
The [comparison of unitary structures](Canon/Bridge/Proofs/TensorCat/Unitary.lean)
corrects the signs of the dagger. The [operator norm construction](Canon/Lemmas/TensorCat/Unitarise/SemisimpleCStarNorm.lean)
represents morphisms by matrices in orthonormal bases of morphisms from simples.

R1606 [classifies multifusion 2-categories](Canon/HigherFusion/FusionTwo/Classification/Proofs.lean)
over algebraically closed fields of characteristic zero. The proof identifies
the map from central endomorphisms to transparent loops, descends along
super fiber functors and compares the space of identifications with a
homotopy pullback. The comparison uses a common map between Kan replacements
of the superspaces of nondegenerate categories and Witt contexts.

## Hopf algebras over arbitrary fields

* R588–591 give the [two integral lines](../../CatLib/HopfAlgebra/IntegralLines.lean),
  a Frobenius form and Maschke criteria. A normalized integral is unique.
  The left integral and its dual enter the existing Nakayama calculation.
* R592–594 apply Skryabin's rank argument to a Hopf subalgebra. The
  [image construction](../../CatLib/HopfAlgebra/SubalgebraFreeness.lean)
  transports both free actions along an embedding and identifies the common index.
* R672–673 give [Radford's formula and the antipode period](../../CatLib/HopfAlgebra/AntipodePeriod.lean).
  CatLib identifies the character with its own integral character and allows the
  algebra and field to live in independent universes.

## Semisimple Hopf algebras and R-matrices

* R624–627 and R988–989 give the [second indicator](../../CatLib/HopfAlgebra/HigherIndicators/Second.lean),
  Cauchy's theorem and [Sweedler periods](../../CatLib/HopfAlgebra/Exponent/Sweedler.lean).
  Uniqueness identifies the two normalized integrals. Involutivity identifies the
  convolution order with the order of the Drinfeld element. The characteristic-zero
  cubic period now descends without requiring equal universes.
* R629–630 give [simple dimension divisibility](../../CatLib/HopfAlgebra/Quantum/SimpleDimension.lean).
  The [R-matrix comparison](../../CatLib/QuantumTopology/RMatrix.lean) rebrackets the
  two hexagons, and the two contractions of the monodromy are transposes.
  [Both CatLib doubles](../../CatLib/HopfAlgebra/QuantumDouble/SimpleDimension.lean)
  inherit the bound by the dimension of the original Hopf algebra.
* R798–800 use the group-like generator argument for
  [prime dimension](../../CatLib/HopfAlgebra/PrimeDimensionClassification.lean).
  Scalar descent still works over arbitrary characteristic-zero fields.

## Quantum doubles

* The [tensor-product model of R857–859](../../CatLib/QuantumTopology/DrinfeldDouble.lean)
  uses the order dual then algebra. The comparison with the reconstructed
  and presented doubles identifies the inclusions, the R-matrices and the
  underlying vector space functor. Its
  [ordered realization argument](../../CatLib/HopfAlgebra/QuantumDouble/CanonicalComparison.lean)
  works for any two bialgebra maps with the specified properties.
* R860 gives the [Kauffman–Radford criterion](../../CatLib/HopfAlgebra/QuantumDouble/Ribbon.lean)
  over an arbitrary field. The [semisimple corollary](../../CatLib/HopfAlgebra/QuantumDouble/SemisimpleRibbon.lean)
  uses the trivial pair of square roots in characteristic zero.

## Central Hopf monads

* [R635–637](../../CatLib/QuantumTopology/CentralMonad.lean) identify all
  five structure maps of the central coend with those of CatLib's identity
  centralizer. Passing the algebra braiding through the classification
  recovers the original exchange and a strict comparison over the base.
* [R638](../../CatLib/QuantumTopology/DoubleMonad.lean) identifies this
  bimonad on the monoidal opposite with induction to the Drinfeld double.
  The [induction argument](../../CatLib/QuantumTopology/InductionMonad.lean)
  also works for bialgebra maps into a finite dimensional Hopf algebra.
* [Finite centralizers](../../CatLib/TensorCategory/Center/FiniteCentralizer.lean)
  use CatLib's category of right exact linear functors. This proves existence
  over any field and supplies the coends for Shimizu's criterion and for
  [doubles of right exact Hopf monads](../../CatLib/TensorCategory/Center/CentralMonad.lean).

### Braided functors on graded categories

* The [matrix pushforward](../../CatLib/QuantumTopology/GradedPushforward.lean)
  extends R605 to arbitrary homomorphisms preserving the diagonal, with
  independent universes for the two groups and the field. Its essential image
  consists of exactly the objects supported on the image subgroup.
* [Transport to graded spaces and pointed categories](../../CatLib/QuantumTopology/Pointed.lean)
  detects fullness and essential surjectivity. The comparison of the two
  graded models works for infinite abelian groups over an arbitrary field.

### Unitarity of tensor and module equivalences

* [R731, R732 and R734](../../CatLib/FusionCategory/Unitarity/Reutter.lean)
  replace a given tensor or braided equivalence with a unitary one and
  retain its monoidal comparison and unitary essential surjectivity.
  The fermionic applications use the comparison over the base.
* [R735](../../CatLib/QuantumTopology/UnitaryModule.lean) converts the two
  conventions for a module transformation and removes the common hom
  universe from the module replacement theorem.
* [R733](../../CatLib/QuantumTopology/Polar.lean) produces a positive
  representative with positive tensorator and inverse. The
  [lattice example](../../CatLib/QuantumTopology/UnitaryLattice.lean) shows
  why a positive factor is needed. CatLib also proves the converse to the
  norm obstruction for any abelian grading group by constructing a
  [positive gauge](../../CatLib/GroupTheory/UnitaryMultiplierGauge.lean).

Files named `Additional.lean` extend the corresponding upstream module with
selected declarations that were not needed in an earlier group of proofs.

## Modular invariants

[The ADE classification](../../CatLib/Models/SlTwo/ADE.lean) uses R813–816
after removing the common vacuum phase and rescaling the Hopf matrix. CatLib
counts distinct invariants at every level, including the coincidence of
D₃ and A₃. The result transports to the [ribbon and Hilbert models](../../CatLib/Models/SlTwo/CategoricalADE.lean)
and the [A₁ weight-lattice model](../../CatLib/Models/WZW/ADE.lean).
[General transport](../../CatLib/Modular/Invariant.lean) also accounts for
the inverse twist convention of the modular datum.
