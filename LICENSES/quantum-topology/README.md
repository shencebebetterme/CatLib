# Quantum topology proofs in CatLib

The following proofs draw on
[formal-math-library/quantum-topology at 4934c65](https://github.com/formal-math-library/quantum-topology/tree/4934c65b02a1a91fbdcd7ddc4a69bfd1e335ccbf/library).
The result numbers refer to that revision. Its [NOTICE](NOTICE) and
[attributions](ATTRIBUTION.md) cover the original distribution, including
material such as the wiki and MathJax that CatLib does not distribute.
The original code is licensed under [Apache 2.0](LICENSE) and the original
text under [CC BY 4.0](LICENSE-CC-BY-4.0). The original Mathlib license
appears [here](third_party/mathlib/LICENSE).

The links below point to Lean proofs in CatLib. The adaptations use
CatLib’s categories, semisimplicity and exactness results, simple classes,
Grothendieck rings, pivotal structures and Gray monoids. They update
the declarations and imports for Lean and Mathlib 4.35. The build does
not require a checkout of quantum-topology.

## Further adaptations from cc485809

The following entries refer to the [cc485809 revision](https://github.com/formal-math-library/quantum-topology/tree/cc485809f807bea82f0257f8a2a760ba5eb57f79/library)
of quantum-topology, copyright 2026 Anthropic PBC, Apache-2.0.
Its NOTICE is unchanged. The original numbering is in
[results.csv](https://github.com/formal-math-library/quantum-topology/blob/cc485809f807bea82f0257f8a2a760ba5eb57f79/pinnacles/results.csv).

For R1535 the [Friedlander–Suslin proof](../../CatLib/HopfAlgebra/Cohomology/Cocommutative.lean)
uses the finite generation arguments for general linear Frobenius kernels,
norm classes, coinduction and descent. The proof uses CatLib’s diagonal
module category, Yoneda algebra, graded interchange and Nichols–Zoeller
freeness. The auxiliary proofs include [central quotients](../../CatLib/CategoryTheory/Homological/CentralQuotient/Class.lean),
[regular quotients](../../CatLib/CategoryTheory/Homological/RegularQuotient/Iterate.lean),
[leading Koszul complexes](../../CatLib/CategoryTheory/Homological/LeadingKoszul/Complex.lean)
and [enveloping algebra powers](../../CatLib/LieTheory/EnvelopingPowerSpan.lean).
The result uses the original [finite generation predicate](../../CatLib/HopfAlgebra/Cohomology/Algebra.lean)
and its action on self-extensions.

For R1537, the [pointed reduction](../../CatLib/HopfAlgebra/Cohomology/Pointed.lean)
and the [quantum linear case](../../CatLib/HopfAlgebra/Cohomology/QuantumLinear.lean)
use the first layer, diagonal Nichols algebras, Cartan words, graded duality,
linking and normal quotient arguments. CatLib uses the same Yoneda action
and finite generation predicate as in the cocommutative case. For diagrams
with edges the [positive part](../../CatLib/HopfAlgebra/Cohomology/SkewFamily/PositivePart.lean)
still requires root vector bases and power identities.

R260–264 and R1205–1207 were compared with the tilting and unitarity
statements. The [generated category](../../CatLib/Modular/WZW/TiltingClosure.lean),
[quotient comparison](../../CatLib/Models/WZW/TiltingQuotient.lean),
[Kac–Walton formula](../../CatLib/Models/WZW/KacWalton.lean) and
[positive pairings](../../CatLib/Models/WZW/TracePairing.lean) use the
CatLib WZW model at the standard parameter. The [WZW guide](../../CatLib/Modular/WZW/README.md)
records the scope of the filtration, root-order and unitarity results.

For R1292 the [boundary blocks](../../CatLib/ModularFunctor/BoundaryBlocks.lean),
[framed spheres](../../CatLib/ModularFunctor/SphereBraids.lean) and
[weighted torus](../../CatLib/ModularFunctor/TorusProbes.lean) use CatLib's
finite coend, free braided category and torus normalization conventions.
The [puncture convention](../../CatLib/ModularFunctor/LoopConvention.lean)
adapts the two-crossing word from `TensorCat/TensorWord` and the cup
slide from `Lemmas/BordismPresentation/ModularFunctor/LinkedArcs`.
The comparison concerns algebraic sewing, local moves and torus criteria.
Descent to all parameterized surfaces remains open.

The R1449 [crossings](../../CatLib/FusionCategory/Grading/RelativeTransport.lean)
adapt the graded center proof using the split unit of a homogeneous test
object, CatLib's tensor contractions and the existing relative center.
The finite rank [relative action](../../CatLib/FusionCategory/Grading/RelativeAction.lean)
also works when the characteristic divides the order of the grading group.

For R922–925 the [Serre comparison](../../CatLib/HopfAlgebra/Quantum/FrobeniusComparison.lean)
uses Cartan and higher Serre relations in the divided-power specialization.
[Faithfulness](../../CatLib/LieTheory/SerreFaithful.lean) follows by
homogeneous descent. The [Hopf kernel](../../CatLib/HopfAlgebra/Quantum/SmallCoinvariants.lean)
uses the convolution argument for normal coinvariants and a triangular
retraction. The [Steinberg comparison](../../CatLib/HopfAlgebra/Quantum/SteinbergClassical.lean)
uses CatLib's integral weight projectors and diagonal tensor action.

## CatLib adaptations

The 41 CatLib files consolidated into the subject modules below carried
the following notice, retained here for the merged definitions and proofs.

    Copyright (c) 2026 shence.
    Authors: shence

These contributions include the [bimonad extensionality lemma](../../CatLib/CategoryTheory/Monad/HopfMonad/Bimonad.lean),
[Deligne product comparisons](../../CatLib/CategoryTheory/Abelian/DeligneProduct/ProductFunctor.lean),
[central induction](../../CatLib/HopfAlgebra/DoubleCenter/InductionBraiding.lean),
[Müger decomposition](../../CatLib/FusionCategory/MugerDecomposition.lean),
[modular data](../../CatLib/Modular/DataEquiv.lean),
[unitary module equivalences](../../CatLib/FusionCategory/Unitarity/Linear/ModuleEquivalence.lean),
[rescaling graded functors](../../CatLib/Models/GradedVec/Scalar/Cohomologous.lean),
and [multifusion 2-categories](../../CatLib/TwoCategory/Classification/Multifusion.lean).
The original source notices continue to apply to the adapted proofs.

Several adaptations now serve other subjects as well. The shared modules
include [linearity of adjoints](../../CatLib/CategoryTheory/Linear/Adjoints.lean),
[the squared norm of invertible objects](../../CatLib/FusionCategory/Dimension/SquaredNorm/Invertible.lean),
[conjugation of functors](../../CatLib/TensorCategory/Unitary/Conjugate.lean)
and [Frobenius–Perron dimensions of products](../../CatLib/TensorCategory/Deligne/FPDimension.lean).
The last module supplies the argument used for both Gauss sums and Witt products.

## Finite tensor categories

[Shimizu's nondegeneracy theorem](../../CatLib/TensorCategory/Center/CoendPairing.lean)
uses the coend pairing, dual translation, Deligne multiplication and transparent
objects from R959–961. CatLib supplies the abelian structure of the center, the
exact forgetful functor and the criterion for its own Deligne center lift.
The public statements use `HopfDouble.integrand`, Mathlib's coend and CatLib's
finite tensor category instances. The [comparison of factorization functors](../../CatLib/TensorCategory/Center/FactorizationComparison.lean)
uses [currying for right exact bilinear functors](../../CatLib/CategoryTheory/Abelian/DeligneCurrying.lean).
The criterion accepts a supplied right coend pairing and a supplied factorization
functor. Its left pairing version detects weak factorizability.

For R1131, the [Picard boundary isomorphism](../../CatLib/TensorCategory/Center/NondegeneratePicard.lean)
identifies the group of invertible module classes with braided autoequivalence
classes of a nondegenerate braided finite tensor category. For braided fusion
categories over algebraically closed fields of characteristic zero the
[monoidal equivalence of groupoids](../../CatLib/FusionCategory/Morita/PicardComparison.lean)
induces this isomorphism. Its map on automorphisms is computed by negative
induction and monodromy. Objects may live in any universe.

The [groupoid of modules](../../CatLib/TensorCategory/Center/PicardGroupoid.lean)
takes module equivalences modulo module isomorphism. The
[target groupoid](../../CatLib/FusionCategory/BraidedAutGroupoid.lean)
retains monoidal natural isomorphisms as arrows. For the usual choices of
module universe, including categories small and large relative to the ground
field, the [tensor on arrows](../../CatLib/FusionCategory/Morita/PicardRelativeProduct.lean)
is characterized by the balanced square for relative Deligne products.
[Associativity and the unit laws](../../CatLib/FusionCategory/Morita/PicardConstraints.lean)
are realized by balanced reassociations and the two regular actions. The
[regression tests](../../Tests/PicardMonoidalEquivalence.lean) also compare
the induced group isomorphism on Mathlib's skeletons.

## Spherical quotients

For Barrett–Westbury R258, the [trace radical](../../CatLib/TensorCategory/Pivotal/TraceIdeal.lean)
determines a tensor congruence. Its [quotient](../../CatLib/TensorCategory/Pivotal/ProjectedUnit.lean)
inherits the scalar unit and finite-dimensional Hom spaces. Cyclicity gives
nondegeneracy in the second variable from nondegeneracy in the first.

## Spherical covers and universal gradings

* In characteristic different from two, each simple object has
  [exactly two lifts](../../CatLib/FusionCategory/Sphericalization/CanonicalRank.lean)
  in the canonical spherical cover. R224 doubles both the rank and the
  [global dimension](../../CatLib/FusionCategory/Sphericalization/CanonicalDimensions.lean).
* R595–596 characterize a [universal grading](../../CatLib/FusionCategory/Grading/UniversalCharacter.lean)
  by its comparison maps and identify the neutral component with the adjoint
  subcategory. For a nondegenerate braiding, R597–598 identify the universal grading group with the
  [character group of invertible objects](../../CatLib/FusionCategory/Grading/InvertibleCharacters.lean)
  by double braiding. The [centralizer identities](../../CatLib/FusionCategory/Grading/PointedCentralizer.lean)
  exchange the pointed and adjoint subcategories.

## Intrinsic dimensions and the Verlinde formulas

* [The center dimension theorem](../../CatLib/FusionCategory/Center/IntrinsicDimension.lean)
  uses R510 with fusion of the center as its only extra hypothesis over an
  algebraically closed field. R220 and CatLib’s central Maschke theorem
  discharge it in characteristic zero. The dual category, Morita invariance,
  grading and equivariantization formulas use this common result.
* [The split Müger criterion](../../CatLib/Modular/SplitCriterion.lean)
  retains the dimension condition from R506 and R509 in arbitrary characteristic.
* [R565 and R566](../../CatLib/Modular/VerlindeOver.lean) use the
  [row product formula](../../CatLib/TensorCategory/Premodular.lean) with
  inputs in columns and a dual output index. They give the characteristic
  polynomial and spectrum of each fusion matrix.

## Centralizers and Drinfeld centers

* [The Deligne product comparison](../../CatLib/CategoryTheory/Semisimple/DeligneEquivalence.lean)
  converts Hom tensor isomorphisms and finite biproduct decompositions
  into the equivalence of the specified right exact lift. Its
  [simple pairs](../../CatLib/CategoryTheory/Abelian/DeligneProduct/Simples.lean)
  also index the FP dimensions and the ribbon sums. R160 applies
  with nonzero intrinsic dimension of the nondegenerate subcategory. R508
  gives the [multiplication equivalence](../../CatLib/FusionCategory/MugerDecomposition.lean)
  for a modular subcategory of a premodular category.
* [R507](../../CatLib/FusionCategory/Center/DeligneFactorization.lean) treats the
  reversed braiding and also the ordinary opposite via duality. The lift
  is definitionally the functor used for finite tensor categories. This
  also removes the characteristic restriction on factorization without
  assuming a ribbon structure.
* [The twist of a pivotal structure](../../CatLib/TensorCategory/Ribbon/Balancing.lean)
  is determined by its double-dual isomorphism. For R505 and R562 the
  [center comparison](../../CatLib/FusionCategory/Center/NonzeroDimension.lean)
  uses the [uniqueness of the induced pivot](../../CatLib/TensorCategory/Center/Fusion/InducedPivotal.lean)
  to identify the twists through the forgetful functor. Both Gauss sums equal the intrinsic dimension, including
  in positive characteristic when that dimension is nonzero.

## Condensation and the Witt group

* R647–648 use the [braided structure on local modules](../../CatLib/FusionCategory/LocalModuleRibbon.lean)
  and [nondegeneracy after condensation](../../CatLib/FusionCategory/Dimension/LocalGlobal.lean).
  The [center factorization](../../CatLib/FusionCategory/Dimension/IntrinsicCondensation.lean)
  computes the dimension of the local modules. Its two braiding conventions
  give R650 and the wall category in R1127.
* For R649, [averaging a twist](../../CatLib/FusionCategory/LocalModuleTwistTrace.lean)
  kills its trace on nonlocal simples. The [free-module trace calculation](../../CatLib/FusionCategory/LocalModuleSMatrix.lean)
  then gives the S-matrix identity without assuming nondegeneracy.
  In the modular case, [both signed Gauss sums](../../CatLib/FusionCategory/LocalModuleGauss.lean)
  scale by the ribbon dimension of the algebra, and the
  [two normalized matrices](../../CatLib/FusionCategory/LocalModuleData.lean)
  intertwine restriction and projected induction. These proofs adapt
  the arguments in the original TwistTrace and SMatrix files.
* The [Lagrangian criterion](../../CatLib/FusionCategory/Dimension/LagrangianCriterion.lean)
  in R1128 uses the dimension index of the right modules and allows any
  choice of right duals. For a twist-free algebra the
  [adjunction index](../../CatLib/FusionCategory/Dimension/CondensationIndex.lean)
  agrees with its ribbon dimension. R1129 uses the [universal property of the full center](../../CatLib/TensorCategory/Module/ActionEnd/FullCenter.lean)
  to [classify module categories](../../CatLib/FusionCategory/Center/FullCenterClassification.lean)
  by Lagrangian algebras in the Drinfeld center.
* For R762–764, the [two embeddings of a braided Deligne product](../../CatLib/FusionCategory/Witt/DeligneProduct.lean)
  witness addition in the Witt group. The [DMNO entry](../../papers/P2010_DavydovEtAl_WittGroup/Main.lean)
  also records the classification by full centers and the uniqueness of
  the completely anisotropic representative.
* R1047–1048 give [dimension signatures](../../CatLib/FusionCategory/Signature/Intrinsic.lean)
  on the Witt group and express [higher central charges](../../CatLib/FusionCategory/Signature/Higher.lean)
  at integer powers through the Galois action on algebraic numbers.

## Congruence and cyclotomic data

* The [modular relations](../../CatLib/Modular/ProjectiveActionOver.lean)
  use a common twist scalar. Replacing the twists by inverse twists
  exchanges the dual-row and ordinary conventions for S.
  [R473–475](../../CatLib/Modular/ProjectiveCongruenceOver.lean) give the exact
  projective level, a finite quotient with its two generators, and
  [unitarity and algebraicity](../../CatLib/Modular/FormalCodegree.lean).
  The order of the translation works in any characteristic. The congruence
  theorem uses characteristic zero.
* [R476](../../CatLib/Modular/RibbonIndicator.lean) compares the twist
  order and the Frobenius–Schur exponent. The [Bantay sum](../../CatLib/Modular/Data/Indicator.lean)
  also detects the twist period by a single weighted equality. The
  [rotation theorem](../../CatLib/FusionCategory/Grading/RotationBound.lean)
  uses the pivotal structure of the given ribbon category.
* [R477](../../CatLib/Modular/LinearLift.lean) computes the exact congruence
  level of any linear lift. The [character action](../../CatLib/Modular/Group/LinearLift.lean)
  gives twelve choices. The [central extension argument](../../CatLib/Modular/Group/CentralCover/Main.lean)
  proves the [kernel criterion](../../CatLib/Modular/Group/LiftCongruence.lean).
  The inverse-twist convention makes the negative Gauss sum the cubic scalar.
  The resulting action of the finite modular group has a unique
  [model with the given entries](../../CatLib/Modular/Data/LinearLift.lean)
  over the cyclotomic field at the linear level.
* [R478](../../CatLib/FusionCategory/Indicators/GeneralizedExponent.lean)
  covers every signed degree and winding for arbitrary central objects.
  The proof uses [natural traces](../../CatLib/CategoryTheory/Semisimple/PrecompositionTrace.lean),
  [annular descent](../../CatLib/FusionCategory/Indicators/GeneralizedField.lean)
  and the [degree-zero loop](../../CatLib/FusionCategory/Indicators/ZeroDegree.lean).
  [One automorphism](../../CatLib/FusionCategory/Indicators/GeneralizedCyclotomic.lean)
  of the field at the exponent acts on all admissible pairs.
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
* [The Deligne comparison](../../CatLib/CategoryTheory/Abelian/DeligneExteriorHom.lean)
  also goes from right exact extensions to the Hom and biproduct description.
  The [weighted sum](../../CatLib/TensorCategory/DeligneGaussSum/Properties.lean)
  over pairs of simple objects gives the [ribbon formulas from R569](../../CatLib/Modular/DeligneProduct.lean)
  for both [Witt products](../../CatLib/FusionCategory/Witt/ProductGaussSums.lean)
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
  allows arbitrary algebra and scalar universes for both Hopf and quasi-Hopf algebras.
* R226 bounds the [rank of the center](../../CatLib/FusionCategory/Finiteness/CenterRank.lean)
  using the symmetric intersection of the two braided embeddings. A
  [complex model](../../CatLib/FusionCategory/Finiteness/RankTransfer.lean) transfers
  the resulting dimension bound to algebraically closed fields of characteristic zero.
  [Descent to a countable coefficient field](../../CatLib/FusionCategory/Finiteness/CountableForm.lean)
  removes the size restriction on the field.
* R227 uses [gauging and marked categories](../../CatLib/FusionCategory/Finiteness/CrossedRank.lean)
  and [inversion of crossed equivalences](../../CatLib/TensorCategory/Crossed/EquivalenceOperations.lean).
  The [family bound](../../CatLib/FusionCategory/Finiteness/CrossedRankFamily.lean)
  allows nonfaithful gradings and independent universes for the field, the
  finite group, objects and morphisms. [Reindexing the action and grading](../../CatLib/TensorCategory/Crossed/Reindex.lean)
  along a group isomorphism preserves and reflects crossed equivalences.

## Pointed braided categories

* R606 supplies the unrestricted kernel argument and the divisible-coefficient
  construction in [abelian cohomology](../../CatLib/GroupTheory/AbelianTraceGeneral.lean).
  The [pullback on cohomology classes](../../CatLib/GroupTheory/AbelianTracePullback.lean)
  commutes with the trace. The finite cyclic construction remains
  available for arbitrary coefficients.
* [R605](../../CatLib/FusionCategory/Pointed/Braided/PrescribedDegrees.lean) identifies homogeneous
  lines in CatLib's graded model with the delta objects of the matrix model.
  [Lifting an isometry](../../CatLib/FusionCategory/Pointed/Isometry.lean)
  specifies all simple images, including the odd line in the comparison of
  the two models of super vector spaces.
* [R607–608](../../CatLib/FusionCategory/Pointed/Braided/IntrinsicForm.lean) use the intrinsic
  group of invertible classes. The radical detects transparency, and the
  polar pairing is perfect exactly when its radical is trivial, in arbitrary
  characteristic.

## Twisted centers

R1102 and R1103 use the graded matrix category, the positive twist of its
Drinfeld center, and the Mignard–Schauenburg calculations. The two starting
points are the [order 55 construction](../../CatLib/Modular/MignardSchauenburg/OrderFiftyFive.lean)
and the [family of arbitrary size](../../CatLib/Modular/MignardSchauenburg/Families/Theorems.lean).
Only the trace identities required in this calculation are included.

CatLib's [fixed-cocycle equivalence](../../CatLib/Models/GradedVec/Scalar/Reconstruction.lean)
and [modular data equivalence](../../CatLib/Modular/DataEquiv.lean) transfer
these proofs to [right modules of the twisted double](../../CatLib/Modular/MignardSchauenburg.lean).
The [paper guide](../../papers/P20170809_Mignard_Schauenburg_ModularData/README.md)
describes the normalization and the consequences for rank finiteness.

## Reconstruction of finite semisimple 2-categories

R1500 uses [the Hom pseudofunctor](../../CatLib/CategoryTheory/Bicategory/HomModule/Reconstruction.lean)
from a generator to give a linear biequivalence with the 2-category
of finite semisimple modules. The source and target of the equivalence
can use different universes.

## Four-dimensional state sum

R1501 and R1502 give the [oriented bistellar and PL invariance proofs](../../CatLib/TwoCategory/StateSum/SingularManifold/Theorems.lean).
They combine the local (3,3), (2,4) and (1,5) calculations with vertex exchanges,
a comparison of skeletons and the singular version of Pachner's theorem.
The [formula](../../CatLib/TwoCategory/StateSum/Pachner/Invariant.lean) sums over object, 1-morphism
and basis labels. It applies to spherical prefusion 2-categories over an algebraically
closed field of characteristic zero. The [prefusion comparison](../../CatLib/TwoCategory/Gray/Prefusion.lean)
uses the linearity of the two tensor actions. The [surface trace](../../CatLib/TwoCategory/StateSum/Pivotal/Surface.lean)
and the [component dimension](../../CatLib/TwoCategory/Structural/Dimension/Basic.lean)
enter the same state sum.

The PL arguments use [CatLib's finite barycentric coordinates](../../CatLib/Topology/Barycentric.lean).
The scalar identification of endomorphisms of the unit factors through
`End.linearEquiv` so the trace and its pairing act on the original hom spaces.

## Minimal nondegenerate extensions

The [existence proof](../../CatLib/FusionCategory/ModularExtension/MinimalClasses/Existence.lean)
follows the charged-component argument of R1455.
It constructs the charged component inside the Drinfeld center, corrects
the associator and braiding, and proves the centralizer and global dimension
identities. This file can be imported separately from the classification
of the sixteen extensions.

The [coordinate equivalence](../../CatLib/Models/GradedVec/Scalar/SVecBridge.lean)
works over any field of characteristic zero. It identifies the odd homogeneous
line with the sign representation and intertwines the parity actions and braidings.
[Minimality](../../CatLib/FusionCategory/ModularExtension/Minimality.lean) compares the
centralizers for the given embedding. [The resulting existence theorem](../../CatLib/FusionCategory/SuperWitt/ExtensionExistence.lean)
gives the two dimension identities and the surjection onto the super-Witt group.

R1456–1457 use the [classification for the fermionic unit](../../CatLib/FusionCategory/ModularExtension/Minimal/Classes.lean)
and the [relative-product relation](../../CatLib/FusionCategory/ModularExtension/Relative/Torsor.lean).
The relation records the monoidal comparison of embeddings. It has a unique
product and unique division by a chosen extension. The calculation for the
unit uses matrix models of the Ising, cyclic and Klein cases.
The [two families](../../CatLib/FusionCategory/ModularExtension/Minimal/Kinds.lean)
have eight parameters each. The [relative product group](../../CatLib/FusionCategory/ModularExtension/Relative/Group.lean)
acts simply transitively on extensions with the given center marking whenever
one exists. Over super vector spaces the [group is cyclic of order sixteen](../../CatLib/FusionCategory/ModularExtension/Minimal/SVecGroup.lean).
[Finite classification](../../CatLib/FusionCategory/ModularExtension/FiniteClasses.lean)
uses the FP dimension formula and rigidity for functors over any complex braided fusion base.

For the unitary existence step of R488, the [odd ambient category](../../CatLib/FusionCategory/ModularExtension/OddAmbientOfCentre.lean)
and its [coefficients](../../CatLib/FusionCategory/ModularExtension/OddAmbient/Scalars.lean)
give an [extension with a dagger](../../CatLib/FusionCategory/ModularExtension/OddAmbient/Extension.lean).
The [comparison of unitary structures](../../CatLib/FusionCategory/Unitarity/Linear/Comparison.lean)
corrects the signs of the dagger. The [operator norm construction](../../CatLib/FusionCategory/Unitarity/Lifting/SemisimpleCStarNorm.lean)
represents morphisms by matrices in orthonormal bases of morphisms from simples.
The [unitary count](../../CatLib/FusionCategory/ModularExtension/Minimal/UnitaryCount.lean)
transports marked classes along a braided equivalence of bases. For a unitary
slightly degenerate category it gives exactly sixteen classes, with independent
object and morphism universes and no choice of a positive twist.

R1606 [classifies multifusion 2-categories](../../CatLib/TwoCategory/Classification/Theorems.lean)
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
  The [R-matrix comparison](../../CatLib/HopfAlgebra/Quantum/UniversalRMatrix.lean) rebrackets the
  two hexagons, and the two contractions of the monodromy are transposes.
  [Both CatLib doubles](../../CatLib/HopfAlgebra/QuantumDouble/SimpleDimension.lean)
  inherit the bound by the dimension of the original Hopf algebra.
* R798–800 use the group-like generator argument for
  [prime dimension](../../CatLib/HopfAlgebra/PrimeDimensionClassification.lean).
  Scalar descent still works over arbitrary characteristic-zero fields.

## Drinfeld–Jimbo algebras

For R128, the generator formulas determine a [unique Hopf structure](../../CatLib/HopfAlgebra/Quantum/HopfUniqueness.lean)
on the presented algebra with its fixed scalar action. For the one-dimensional
case of R130, [characters](../../CatLib/HopfAlgebra/Quantum/OneDimensional.lean)
are classified by independent signs at the nodes. The two signs coincide in
characteristic two.

## Quantum doubles

* The [tensor-product model of R857–859](../../CatLib/HopfAlgebra/QuantumDouble/TensorModel.lean)
  uses the order dual then algebra. The comparison with the reconstructed
  and presented doubles identifies the inclusions, the R-matrices and the
  underlying vector space functor. Its
  [ordered realization argument](../../CatLib/HopfAlgebra/QuantumDouble/CanonicalComparison.lean)
  works for any two bialgebra maps with the specified properties.
* R860 gives the [Kauffman–Radford criterion](../../CatLib/HopfAlgebra/QuantumDouble/Ribbon.lean)
  over an arbitrary field. The [semisimple corollary](../../CatLib/HopfAlgebra/QuantumDouble/SemisimpleRibbon.lean)
  uses the trivial pair of square roots in characteristic zero.

## Central Hopf monads

* [R635–637](../../CatLib/TensorCategory/Center/Monad/IdentityCentralizer.lean) identify all
  five structure maps of the central coend with those of CatLib's identity
  centralizer. Passing the algebra braiding through the classification
  recovers the original exchange and a strict comparison over the base.
* [R638](../../CatLib/HopfAlgebra/DoubleCenter/CentralComparison.lean) identifies this
  bimonad on the monoidal opposite with induction to the Drinfeld double.
  The [induction argument](../../CatLib/HopfAlgebra/DoubleCenter/InductionBraiding.lean)
  also works for bialgebra maps into a finite dimensional Hopf algebra.
* [Finite centralizers](../../CatLib/TensorCategory/Center/FiniteCentralizer.lean)
  use CatLib's category of right exact linear functors. This proves existence
  over any field and supplies the coends for Shimizu's criterion and for
  [doubles of right exact Hopf monads](../../CatLib/TensorCategory/Center/CentralMonad.lean).

### Braided functors on graded categories

* The [matrix pushforward](../../CatLib/Models/GradedVec/Scalar/BraidedDegreeMap.lean)
  extends R605 to arbitrary homomorphisms preserving the diagonal, with
  independent universes for the two groups and the field. Its essential image
  consists of exactly the objects supported on the image subgroup.
* [Transport to graded spaces and pointed categories](../../CatLib/FusionCategory/Pointed/Braided/PrescribedDegrees.lean)
  detects fullness and essential surjectivity. The comparison of the two
  graded models works for infinite abelian groups over an arbitrary field.

### Unitarity of tensor and module equivalences

* [R731, R732 and R734](../../CatLib/FusionCategory/Unitarity/Reutter.lean)
  replace a given tensor or braided equivalence with a unitary one and
  retain its monoidal comparison and unitary essential surjectivity.
  The fermionic applications use the comparison over the base.
* [R735](../../CatLib/FusionCategory/Unitarity/ModuleEquivalences.lean) converts the two
  conventions for a module transformation. The proof constructs an
  ordinary [module natural transformation](../../CatLib/TensorCategory/Module/Transformation.lean)
  directly and allows distinct Hom universes.
* [R733](../../CatLib/FusionCategory/Unitarity/Polar/Semisimple.lean) produces a positive
  representative with positive tensorator and inverse. The
  [lattice example](../../CatLib/FusionCategory/Unitarity/Lifting/LatticeExample.lean) shows
  why a positive factor is needed. CatLib also proves the converse to the
  norm obstruction for any abelian grading group by constructing a
  [positive gauge](../../CatLib/GroupTheory/UnitaryMultiplierGauge.lean).

## Modular invariants

[The ADE classification](../../CatLib/Models/SlTwo/ADE.lean) uses R813–816
after removing the common vacuum phase and rescaling the Hopf matrix. CatLib
counts distinct invariants at every level, including the coincidence of
D₃ and A₃. The result transports to the [ribbon and Hilbert models](../../CatLib/Models/SlTwo/CategoricalADE.lean)
and the [A₁ weight-lattice model](../../CatLib/Models/WZW/ADE.lean).
[General transport](../../CatLib/Modular/Invariant.lean) also accounts for
the inverse twist convention of the modular datum.

## Marked categorifications and global dimension

[The orbit bound](../../CatLib/FusionCategory/Finiteness/BasedClasses.lean)
from R218–219 applies to independent object, Hom and scalar universes. It uses CatLib’s
[Grothendieck ring](../../CatLib/FusionCategory/Grothendieck/Grothendieck.lean)
with the simple classes as basis. Refining the unmarked
orbits by basis permutations gives the marked theorem even for multifusion
categories. The original infinitesimal and block arguments remain available.

[Intrinsic dimensions](../../CatLib/FusionCategory/Dimension/IntrinsicCyclotomic.lean)
use the spherical cover argument of R222. It yields a real cyclotomic integer
for every loop category, and a common cyclotomic field for the component
contributions, the [Douglas–Reutter dimension](../../CatLib/TwoCategory/Structural/Dimension/Cyclotomic.lean)
and the [normalized edge factors](../../CatLib/TwoCategory/StateSum/TenJ/Colors.lean).

## Index and dimension bounds

* R30–31 give the [Jones restriction below four](../../CatLib/OperatorAlgebra/Subfactor/IndexSpectrum.lean)
  for a finite-depth inclusion, using CatLib's principal graph. For R33
  [multiplication of indices](../../CatLib/OperatorAlgebra/Subfactor/IndexProduct.lean)
  and the index-one criterion use finite standard presentations.
* For R225, R831 and R832, [transport of rank bounds](../../CatLib/FusionCategory/Finiteness/RankTransfer.lean)
  and the [rank-three estimate](../../CatLib/FusionCategory/Finiteness/SmallRankOver.lean)
  apply to algebraically closed fields of characteristic zero. The latter
  estimate gives tensor finiteness up to rank three without a pivotal structure.
* In R599 the [fusion table](../../CatLib/FusionCategory/Grading/PrimePowerTransfer.lean)
  transfers the first prime cyclic grading. [Descent](../../CatLib/FusionCategory/Grading/PrimePowerDescent.lean)
  and induction give [cyclic nilpotence](../../CatLib/FusionCategory/Grading/PrimePowerNilpotence.lean)
  for prime-power FP dimension.

## Bilinear forms on bialgebras

For R891 the [FRT relations](../../CatLib/HopfAlgebra/Quantum/FRT/Basic.lean)
determine the coproduct and counit of the generating matrix. The
[comatrix lemmas](../../CatLib/HopfAlgebra/Comatrix/Basic.lean) apply to this
bialgebra without an antipode. For R892 an invertible Yang–Baxter operator
determines a [unique form](../../CatLib/HopfAlgebra/Quantum/FRT.lean).
The Hopf version of the definition now extends the
[bialgebra form](../../CatLib/HopfAlgebra/Quantum/CoquasitriangularForm.lean).

## Traces, surfaces and models

* R501 extends an [ambidextrous trace](../../CatLib/TensorCategory/ModifiedTrace/Extension.lean)
  to the generated ideal. The [ribbon specialization](../../CatLib/TensorCategory/ModifiedTrace/Ribbon.lean)
  identifies the partial traces and determines every trace by its normalization.
* R574 computes [closed-surface block dimensions](../../CatLib/ModularFunctor/HandleBlocks.lean)
  in both normalizations of the Verlinde formula. The [congruence argument](../../CatLib/ModularFunctor/TorusCongruence.lean)
  of R1173 compares traces of linear lifts for matrices conjugate modulo
  twelve times the twist level. The mapping-torus invariant and its framing
  correction lie beyond this trace comparison.
* R1240 uses [Galois transport of Fibonacci data](../../CatLib/Models/Fibonacci/Conjugate.lean)
  to obtain the modular [Yang–Lee model](../../CatLib/Models/Fibonacci/YangLee.lean),
  its simple dimensions, twists and nonunitarity.
* R1411 identifies the [module biequivalence](../../CatLib/TwoCategory/Suspension/ModuleBiequivalence.lean)
  on the completion of the delooping, including the action of bimodule
  maps on relative tensor products.
* R1511 tests for [surface defects](../../CatLib/FusionCategory/Witt/SurfaceDefects.lean)
  by a Lagrangian algebra on the folded product. For pseudo-unitary inputs
  the criterion also has a spherical center formulation.

## Braid groups and their representations

* R1–4, R14 and R887 use the same Artin group for the
  [positive monoid embedding](../../CatLib/BraidGroup/Positive/Embedding.lean),
  [order and word problem](../../CatLib/BraidGroup/WordProblem.lean) and
  [faithful free-group action](../../CatLib/BraidGroup/ArtinRepresentation.lean).
  The [Garside theory](../../CatLib/GroupTheory/Garside.lean) of R9–10
  and the [positive braid lattice](../../CatLib/BraidGroup/Garside/Lattice.lean)
  of R13 give the [greedy normal form](../../CatLib/BraidGroup/Garside/Greedy.lean)
  of R12. For R5–7 the [band monoid](../../CatLib/BraidGroup/Band/Cancellation.lean)
  gives the [dual normal form](../../CatLib/BraidGroup/Band/NormalForm.lean).
* R29 obtains [linearity](../../CatLib/BraidGroup/LawrenceKrammer/Linearity.lean)
  from the faithful Lawrence–Krammer representation. R777–779 treat
  [powers of Artin generators](../../CatLib/BraidGroup/Coxeter.lean) and
  identify the [subgroup generated by their squares](../../CatLib/BraidGroup/Coxeter/Squares.lean).
* R448 gives the [Markov trace](../../CatLib/BraidGroup/Hecke/MarkovTrace.lean)
  on the Hecke tower. R868–869 use the
  [Jimbo operator](../../CatLib/HopfAlgebra/Quantum/JimboHecke.lean) on
  [tensor powers of the vector representation](../../CatLib/HopfAlgebra/Quantum/GLHecke.lean).
  R893 recovers a coquasitriangular form from a
  [braiding on left comodules](../../CatLib/HopfAlgebra/LeftComodule/Braiding.lean).
* R919 presents the [Drinfeld–Kohno Lie algebra](../../CatLib/LieTheory/DrinfeldKohno.lean).
  R1189 determines the [hexagon parameter](../../CatLib/LieTheory/KZ/HexagonParameter.lean)
  up to sign.

## Fusion categories, models and traces

* R156–159 extend the [categorical Burnside theorem](../../CatLib/FusionCategory/Grading/CategoricalBurnside.lean)
  to general algebraically closed fields of characteristic zero and establish
  [solvability of Deligne products](../../CatLib/FusionCategory/Grading/DeligneSolvable.lean).
  R962 treats the [center of an indecomposable multifusion category](../../CatLib/FusionCategory/Center/Indecomposable.lean).
  For R1511 [surface models](../../CatLib/FusionCategory/Witt/SurfaceModels.lean)
  allow categories in different object universes.
* R1049 constructs [infinitely many Witt square roots](../../CatLib/Models/WZW/OddOrthogonal/IsingRoots.lean)
  for members of the Ising subgroup. R1096 gives
  [metaplectic labels and property F](../../CatLib/Models/WZW/Metaplectic/Anyons.lean).
  For R410 the [Fibonacci calculation](../../CatLib/FusionCategory/Braid/Fibonacci.lean)
  rules out density on a product by controlling the tensor orbit.
* R285 relates [Frobenius copairings](../../CatLib/RingTheory/Frobenius/Copairing.lean)
  to [perfect traces and duality](../../CatLib/RingTheory/Frobenius/Dualizable.lean).
  R739 treats [rank two](../../CatLib/RingTheory/Frobenius/RankTwo.lean).
  R4632 compares [unitary module criteria](../../CatLib/FusionCategory/Unitarity/ModuleCriterion.lean).
  The [Deligne reflection lemmas](../../CatLib/CategoryTheory/Monoidal/DeligneReflection.lean)
  cover the comparison step of R4638.

## PL moves and surgery

* R975–976 prove [invariance under bistellar moves](../../CatLib/Topology/Pachner/BistellarInvariance.lean)
  and construct a [chain of moves from a PL equivalence](../../CatLib/Topology/Pachner/BistellarChain.lean).
  The [weighted lens spaces](../../CatLib/Topology/LensSpace/Weighted.lean)
  of R834 and R836 include the covering and the sufficient condition for
  homeomorphism. A full classification would also need necessity.
* For R876–878 [matrix Gauss sums](../../CatLib/NumberTheory/MatrixGaussSum.lean)
  give [surgery identities](../../CatLib/ModularFunctor/LinkingGaussSum.lean)
  and agree with the [cyclic pointed colour sum](../../CatLib/ModularFunctor/CyclicSurgery.lean).
  These calculations use a linking matrix and a choice of normalization.

## Extensions and duality

* For R1133, [circle coefficients](../../CatLib/GroupTheory/CircleCocycles.lean)
  compute the degree-four obstruction and the degree-three action on
  [coherent reassociations](../../CatLib/FusionCategory/Grading/CircleObstruction.lean)
  for a fixed multiplication. R1449 gives the
  [crossed ribbon structure](../../CatLib/TensorCategory/Crossed/Ribbon.lean)
  and [relative modularity](../../CatLib/FusionCategory/Grading/RelativeModularity.lean)
  for faithful spherical gradings over algebraically closed fields with
  finite components and nonzero neutral dimension.
* The [central charge](../../CatLib/FusionCategory/ModularExtension/Minimal/UnitaryCharge.lean)
  of R490 takes values in the half-integers modulo eight. For R491 its
  [parity](../../CatLib/FusionCategory/ModularExtension/Minimal/ByCharge.lean)
  distinguishes the Ising and pointed cases and determines the two real phases.
  R492 uses the [relative product](../../CatLib/FusionCategory/ModularExtension/Minimal/UnitaryGroup.lean)
  to describe unitary extensions of a slightly degenerate category.
* R131–132 use the [duality of bicharacters](../../CatLib/Algebra/Bicharacter/Duality.lean)
  to [classify labelled categorifications](../../CatLib/Models/TambaraYamagami/MarkedClassification.lean)
  of Tambara–Yamagami fusion rules. [Recognition](../../CatLib/Models/TambaraYamagami/GradedRecognition.lean)
  recovers these rules from a grading. The field can live in any universe.
  The input fusion category may have independent object and morphism
  universes. [Reconstruction](../../CatLib/FusionCategory/FusionMultiplicity/Reconstruction.lean)
  retains the specified images of simple objects.
* R674 constructs [monoidal conjugation formulas](../../CatLib/TensorCategory/Distinguished/QuadrupleDual.lean)
  for the fourth dual and compares the left and right double duals.
* For R963–965 the [two center actions](../../CatLib/FusionCategory/Morita/BimoduleCentralPair.lean)
  on bimodule endofunctors are compatible with
  [conjugation](../../CatLib/FusionCategory/Morita/BimoduleCentralComparison.lean).
  The [closure result](../../CatLib/FusionCategory/Morita/BimoduleClosure.lean)
  assumes a module duality equivalence.

## Further braid representations and surgery formulas

* R11 treats the [conjugacy problem](../../CatLib/BraidGroup/Conjugacy.lean)
  in Artin and [band](../../CatLib/BraidGroup/Band/Conjugacy.lean) words.
  R861–863 construct [pure braid combing and a bi-order](../../CatLib/BraidGroup/Pure/Order.lean).
  R242 [separates braids](../../CatLib/BraidGroup/Vassiliev/Separation.lean)
  by finite-type invariants. For R613–616 the reduced Burau representation
  is faithful [through three strands](../../CatLib/BraidGroup/Burau/Three.lean)
  and has [nontrivial kernel](../../CatLib/BraidGroup/Burau/Faithfulness.lean)
  from five strands on.
* R870 computes [both centralizers](../../CatLib/HopfAlgebra/Quantum/SchurWeyl/DoubleCentralizer.lean)
  in quantum Schur–Weyl duality for generic parameters. R267 concerns
  [finite braid images](../../CatLib/FusionCategory/Braid/WeaklyGroupTheoretical.lean)
  for weakly group-theoretical categories. R269 derives property F from
  [odd metaplectic fusion rules](../../CatLib/FusionCategory/Braid/OddMetaplectic.lean)
  and treats actions on [fusion spaces](../../CatLib/FusionCategory/Braid/FusionSpaces.lean).
* In R876–878 the [linking pairing](../../CatLib/LinearAlgebra/IntegralForm/LinkingPairing.lean)
  and the free rank determine the [normalized Gauss sum](../../CatLib/ModularFunctor/PresentedGaussSum.lean).
  R530 computes the [level-three phase and vanishing criterion](../../CatLib/ModularFunctor/LevelThreeLinking.lean).
  R708–710 give [genus bounds](../../CatLib/ModularFunctor/HeegaardCoefficient.lean)
  for coefficients of unitary operators on surface blocks. The formulas concern
  algebraic presentations and operators, with no choice of a topological
  realization of the surgery or gluing data.

## Coherent lifts, projectors and representations

* For R1132–1133 the [Picard lifting criterion](../../CatLib/FusionCategory/Morita/PicardLift.lean)
  detects the degree-three obstruction to a monoidal lift of the prescribed
  action. [Twisting such lifts](../../CatLib/FusionCategory/Morita/PicardTwist.lean)
  realizes the degree-two action on classes. The
  [Picard sector](../../CatLib/FusionCategory/Grading/PicardSector.lean)
  uses relative products of invertible modules. For R1449,
  [relative projectors](../../CatLib/FusionCategory/Grading/RelativeProjectorAction.lean)
  recover the composition and unit maps of the action.
* R920 identifies the [rational graded Lie algebra of pure braids](../../CatLib/BraidGroup/Pure/Kohno.lean)
  with the Drinfeld–Kohno Lie algebra, respecting the grading.
  R871 gives the [shape support and tensor power splitting](../../CatLib/HopfAlgebra/Quantum/SchurWeyl/ShapeSupport.lean)
  for the generic Hecke action, including the action on multiplicity spaces.
  For R268 the [rank-one fusion rules](../../CatLib/Models/SlTwo/PropertyF.lean)
  determine the weakly integral levels. At these levels the braid images
  are finite.

## Braids, tensor powers and diagram categories

* R243 proves [universality of the Magnus expansion](../../CatLib/BraidGroup/Vassiliev/Magnus.lean)
  on pure braids as well as its injectivity and the failure of multiplicativity.
  For R331–337 the [diagram category](../../CatLib/TemperleyLieb/Category.lean)
  supplies the [Hecke quotient](../../CatLib/TemperleyLieb/Hecke.lean),
  [generic standard modules](../../CatLib/TemperleyLieb/Semisimple.lean)
  and the [negligible quotient](../../CatLib/TemperleyLieb/Semisimplification.lean).
  For R871 the [highest weight characterization](../../CatLib/HopfAlgebra/Quantum/SchurWeyl/HighestWeight.lean)
  identifies the multiplicity spaces and gives the simple bimodule decomposition.
* For R268, [braid images for the sl₂ rules](../../CatLib/Models/SlTwo/BraidImages.lean)
  are finite exactly at the weakly integral levels. The single-power test uses
  four strands at level eight and three otherwise. The proof uses
  [cup relations](../../CatLib/FusionCategory/Braid/Kauffman.lean) from
  Lemmas/BraidRep/Kauffman and the [trace obstruction](../../CatLib/FusionCategory/Braid/FourStrandTrace.lean)
  and [four-strand action](../../CatLib/FusionCategory/Braid/FourStrands.lean)
  from Lemmas/BraidRep/TemperleyLieb.

## Picard lifts, condensation and modular invariants

* For R1132–1133 [the fourth obstruction](../../CatLib/FusionCategory/Grading/PicardSectorObstruction.lean)
  depends only on the lift class. Its vanishing characterizes the existence
  of a fusion realization for the prescribed sector products, and third
  cohomology acts simply transitively on coherent reassociation classes.
  [Crossing formulas](../../CatLib/FusionCategory/Grading/PicardCrossingTensor.lean)
  use the negative section. For R963 the [splitting functor](../../CatLib/TensorCategory/Module/BimoduleCrossingEquivalence.lean)
  identifies ordered half-braidings with pairs of module linearities.
* R489 computes [the eight solutions in the Kitaev gauge](../../CatLib/FusionCategory/ModularExtension/Sixteen/KitaevIndices.lean).
  The [rational central charge](../../CatLib/Modular/AdditiveCentralCharge.lean),
  adapted from TensorCat/GaussSum and Lemmas/TensorCat/GaussSum, gives an
  [additive invariant](../../CatLib/FusionCategory/ModularExtension/Minimal/AdditiveInvariant.lean)
  for R490–491. In R765 [the Ising generators](../../CatLib/FusionCategory/Fermionic/IsingGenerator.lean)
  give an order-sixteen subgroup of the kernel over algebraically closed
  fields of characteristic zero. The [kernel calculation](../../CatLib/FusionCategory/Fermionic/FieldKernel.lean)
  proves equality and computes the order of every fiber over these fields.
* R1605, R1607 and R1608 give [maximal condensation](../../CatLib/TwoCategory/Gray/LoopCondensation.lean)
  and the [residual sector](../../CatLib/TwoCategory/Gray/Braided/Residual.lean)
  for CatLib's Gray models. This includes the supergroup and parity
  of point particles.
* R1111–1113 refine [pointed surgery sums](../../CatLib/ModularFunctor/PointedRefinement.lean)
  by degree, cohomology and characteristic sublink. For R1124 the
  [density argument](../../CatLib/ModularFunctor/HeegaardDensity.lean)
  assumes a projectively dense family of gluings. For R1520 the
  [torus filling bound](../../CatLib/ModularFunctor/TorusFilling.lean)
  uses the vacuum column and a choice of slopes.

## Gauging, central actions and scalar extension

* R670 gives a [biequivalence](../../CatLib/TensorCategory/Crossed/Gauging/Biequivalence.lean)
  between crossed braided categories and braided categories equipped with
  a functor from the representation category. The [comparison on functors](../../CatLib/TensorCategory/Crossed/Gauging/DescentIso.lean)
  identifies the inverse on morphisms with change of scalars. It applies
  to noninvertible functors as well.
* R963 identifies the center of bimodule endofunctors with the Deligne
  product of the centers, for a nonzero finite semisimple bimodule over
  indecomposable multifusion categories. Both the [enveloping category](../../CatLib/FusionCategory/Morita/BimoduleEnveloping.lean)
  and [diagrammatic composition](../../CatLib/FusionCategory/Morita/DiagrammaticCenter.lean)
  descriptions use the two given central actions.
* For R1132–1133, [twists of sector products](../../CatLib/FusionCategory/Grading/PicardSectorTwist.lean)
  and [restriction of associators](../../CatLib/FusionCategory/Grading/PicardAssociatorPullback.lean)
  relate the obstruction classes to the balanced product of modules.
* R765 uses [specialization of embeddings](../../CatLib/FusionCategory/SuperWitt/ExtensionTransfer.lean)
  for a countable field of definition. [Scalar transport](../../CatLib/FusionCategory/SuperWitt/FieldTransport.lean)
  compares base change through a common model. [Lifting](../../CatLib/FusionCategory/SuperWitt/LiftTransport.lean)
  then gives minimal extensions over algebraically closed fields of
  characteristic zero in any universe.
* R1408–1412 and R1605 use [completion](../../CatLib/TwoCategory/Classification/CondensationEnvelope.lean)
  and [suspension](../../CatLib/TwoCategory/Suspension/Classification.lean)
  in the Gray model. The loop category carries the braiding.

## Generic diagrams and Markov moves

* R28 identifies the [Lawrence–Krammer representation](../../CatLib/BraidGroup/LawrenceKrammer/BMWSummand.lean)
  as an irreducible summand of the BMW algebra. R334 and R693 give the
  [generic simple modules](../../CatLib/BraidGroup/GenericClassification.lean)
  of the BMW, Hecke and Temperley–Lieb algebras. R338 gives the
  [truncated fusion rule](../../CatLib/TemperleyLieb/SlTwo.lean).
* R96 proves [Markov invariance](../../CatLib/LinearAlgebra/YangBaxter/Markov.lean)
  for enhanced Yang–Baxter operators. R345 provides [Markov traces](../../CatLib/BraidGroup/BMW/MarkovFamily.lean)
  on the BMW tower.
* R871 combines [quantum Schur–Weyl duality](../../CatLib/HopfAlgebra/Quantum/SchurWeyl.lean)
  with specialization to Specht modules.

## Trace quotients, stabilization and changes of basis

* R805–807 give the [positive trace](../../CatLib/BraidGroup/Hecke/Wenzl/Positivity.lean)
  at a root of unity, the [quotient by its radical](../../CatLib/BraidGroup/Hecke/Wenzl/Quotient.lean)
  and the [classification and branching](../../CatLib/BraidGroup/Hecke/Wenzl/SimpleModules.lean)
  of simple modules.
* R345, R449 and R450 include the [BMW Markov family](../../CatLib/BraidGroup/BMW/MarkovInvariant.lean),
  the [positive trace on the skein algebra](../../CatLib/BraidGroup/Hecke/SkeinPositiveTrace.lean)
  and the [Ocneanu invariant](../../CatLib/BraidGroup/Hecke/SkeinInvariant.lean).
  Invariance here is under algebraic Markov moves.
* For R765, [stabilization](../../CatLib/FusionCategory/SuperWitt/Stabilization.lean)
  characterizes equality in the super-Witt group. The
  [relative center criterion](../../CatLib/FusionCategory/SuperWitt/RelativeCenterCriterion.lean)
  detects the zero class.
* For R1111–1113, [the refined sums](../../CatLib/ModularFunctor/SpinIsometry.lean)
  match under isometries of the torsion linking form at fixed free rank.
* For R1007–1008, R1010 and R4647–4648, the action admits
  [free integral models at prime power level](../../CatLib/Modular/PrimePowerLift.lean).
  The [reduction kernels](../../CatLib/Modular/ReductionLevel.lean)
  recover the original level for sufficiently deep reductions.
* R964 includes [nonvanishing of balanced products](../../CatLib/FusionCategory/Morita/RelativeProductNonzero.lean),
  [the regular center pair](../../CatLib/FusionCategory/Morita/RegularCenterPair.lean)
  and [finite right exact endomorphisms](../../CatLib/TensorCategory/Module/FiniteBimoduleEnd.lean).
* Tools for R1132 and R1248 include the [pointed group classifying space](../../CatLib/AlgebraicTopology/ClassifyingSpace.lean),
  the [pointed comparison for Kan realization](../../CatLib/AlgebraicTopology/Realization/PointedMaps.lean)
  and its [homotopy groups](../../CatLib/AlgebraicTopology/Realization/HomotopyGroups.lean).
  [Horn filling](../../CatLib/Topology/Simplex/Horn.lean) uses a relative
  extension theorem for cubes.

## Products, classifying data and crossed realizations

* R964 compares [the two braided center actions](../../CatLib/TensorCategory/Module/FiniteBimoduleCentralComparison.lean)
  under a bimodule equivalence. [Finite right exact bimodule functors](../../CatLib/TensorCategory/Module/FiniteRightExactBimodule.lean)
  form a finite abelian category, with composition right exact in each variable.
* For R1248, [the Brauer–Picard groupoid](../../CatLib/FusionCategory/Morita/BrauerPicardGroupoid.lean)
  uses equivalences modulo bimodule isomorphism. Its monoidal structure
  [compares with braided autoequivalences](../../CatLib/FusionCategory/Morita/BrauerPicardCenter.lean)
  of the center. [Reassociation](../../CatLib/FusionCategory/Morita/BrauerPicardCoherence.lean)
  and the [pentagon ratio](../../CatLib/FusionCategory/Morita/BrauerPicardPentagon.lean)
  use the actual balanced functors on the specified bimodule categories.
* R1132–1133 now include [existence of a crossed braiding](../../CatLib/FusionCategory/Grading/PicardCrossedRealization.lean)
  on a realization of the sector data exactly when the fourth obstruction
  vanishes, with the third cohomology action on reassociations.
* For R1412 and R1605, a [relative tensor product](../../CatLib/TwoCategory/Suspension/ModuleProduct.lean)
  is constructed for finite semisimple module categories using separable algebras.
* R4638 gives the [restriction equivalence](../../CatLib/TwoCategory/MonoidalBimodule/Comparison.lean),
  including the reverse braiding and the uniquely determined extension of isomorphisms.
* For R1205–1207 the [trace pairing](../../CatLib/FusionCategory/Unitarity/TracePairing.lean)
  and [strictification](../../CatLib/FusionCategory/Unitarity/StrictModular.lean)
  compare unitary structures, twists and traces across equivalences.

## Subfactors, braid representations and cohomology

* For R30–33, [the range of the Jones index](../../CatLib/OperatorAlgebra/Subfactor/IndexValues.lean)
  includes the discrete and continuous realizations. The
  [Kosaki comparison](../../CatLib/OperatorAlgebra/VonNeumann/Kosaki/Jones.lean),
  [multiplicativity](../../CatLib/OperatorAlgebra/VonNeumann/Kosaki/Multiplicative.lean)
  and [tower relations](../../CatLib/OperatorAlgebra/VonNeumann/JonesTowerRelations.lean)
  use concrete factors and conditional expectations. R808 constructs
  [the Wenzl subfactors](../../CatLib/BraidGroup/Hecke/Wenzl/Subfactor.lean).
* R8 includes [biautomaticity](../../CatLib/BraidGroup/Garside/Biautomatic.lean)
  and [a time bound for the braid word problem](../../CatLib/BraidGroup/WordProgram.lean).
  R780 identifies [the second highest-weight space](../../CatLib/BraidGroup/LawrenceKrammer/WeightTwo/TensorAction.lean)
  of a Verma tensor power with the Lawrence–Krammer representation.
* R725 includes [the Adams trace formula](../../CatLib/LieTheory/HighestWeight/AdamsTrace.lean).
  R921 includes [flatness of the logarithmic form](../../CatLib/LieTheory/DrinfeldKohno/KZ.lean).
* For R545–546 and R548–552 the [Habiro ring](../../CatLib/NumberTheory/Habiro/Basic.lean)
  supplies [interpolation](../../CatLib/NumberTheory/Habiro/Interpolation.lean),
  Taylor expansion and [specialization](../../CatLib/Models/SlTwo/Habiro.lean).
  The surgery input is separate.
* R1535–1537 include [graded commutativity](../../CatLib/HopfAlgebra/Cohomology/Algebra.lean)
  with applications to [periodic resolutions](../../CatLib/HopfAlgebra/Cohomology/Periodic.lean)
  and [Taft algebras](../../CatLib/HopfAlgebra/Cohomology/Taft.lean).

## Classifying spaces, finite gauge theory and tensor products

* For R1248 the [Brauer–Picard space](../../CatLib/FusionCategory/Morita/BrauerPicardSpace.lean)
  is pointed by the regular bimodule. The [Kan proof](../../CatLib/AlgebraicTopology/CategoricalGroup/Kan.lean)
  and [homotopy group calculations](../../CatLib/AlgebraicTopology/CategoricalGroup/Third.lean)
  use a categorical group, representatives of its products and a scalar action on
  reassociations. The [center equivalence](../../CatLib/FusionCategory/Morita/BrauerPicardCenter.lean)
  also computes its fundamental group.
* The [fixed-base comparison](../../CatLib/FusionCategory/Grading/FixedExtension.lean)
  and [diagram correspondence](../../CatLib/FusionCategory/Grading/DiagramExtension.lean)
  use the same relative products. The [tensor comparison](../../CatLib/CategoryTheory/Monoidal/TensorChainComparison.lean)
  compares pentagons for different categories on the edges of a simplex.
  [Changes of representatives](../../CatLib/FusionCategory/Morita/BrauerPicardDiagramChange.lean)
  act on all tetrahedra.
* For R1132–1133 the [marked realization criterion](../../CatLib/FusionCategory/Grading/MarkedCrossedRealization.lean)
  uses the [lift comparison](../../CatLib/FusionCategory/Grading/CrossedLift.lean).
  For R964, the [balanced tensor of endomorphisms](../../CatLib/TwoCategory/Modules/Relative/EndBalanced.lean)
  is defined for a general finite bimodule product.
* R578 relates [finite gauge theory](../../CatLib/TQFT/FiniteGauge.lean)
  to [holonomy](../../CatLib/Topology/Covering/Holonomy.lean) and
  [groupoid cardinality](../../CatLib/CategoryTheory/GroupoidCardinality.lean).
  R715 gives [boundary conditions as vector bundles](../../CatLib/CategoryTheory/Linear/Boundary/Classification.lean).
  R1446–1447 concern [torus invariants](../../CatLib/TensorCategory/Bimodule/TorusInvariant.lean)
  and [Morita invariance of multiplicities](../../CatLib/TensorCategory/Bimodule/Induction.lean).

## Configuration spaces, quantum groups and module graphs

* For R883–886 the [geometric strands](../../CatLib/BraidGroup/Configuration/StrandHomotopy.lean)
  and [Artin generators](../../CatLib/BraidGroup/Configuration/Presentation.lean)
  are compared by paths of unordered configurations. The
  [classifying space theorem](../../CatLib/BraidGroup/Configuration/ClassifyingSpace.lean)
  includes ordered configurations, and [pure braid combing](../../CatLib/BraidGroup/Configuration/Combing.lean)
  uses the forgetful map and a free kernel.
* Tools for R541–543 include the [infinite Burau image](../../CatLib/BraidGroup/BurauImage.lean),
  [finite image tests](../../CatLib/Models/SlTwo/LowLevelImage.lean)
  and [four-puncture trace criterion](../../CatLib/Models/SlTwo/FourPuncturesAMU.lean).
* R926–929 include the [Haar state](../../CatLib/OperatorAlgebra/CompactQuantumGroup/Haar.lean),
  [decomposition](../../CatLib/OperatorAlgebra/CompactQuantumGroup/Decomposition.lean) and
  [Hopf structure](../../CatLib/OperatorAlgebra/CompactQuantumGroup/HopfAlgebra.lean).
  The [free orthogonal classification](../../CatLib/OperatorAlgebra/CompactQuantumGroup/FreeOrthogonal/Classification.lean)
  and [comparison with SUq](../../CatLib/OperatorAlgebra/CompactQuantumGroup/FreeOrthogonal/SUqEquivalence.lean)
  address R782–784.
* For R1245–1247, [Cartan data](../../CatLib/HopfAlgebra/Quantum/Cartan/Datum.lean)
  are shared between the finite, [affine](../../CatLib/HopfAlgebra/Quantum/Affine/Classification.lean)
  and [Yangian](../../CatLib/HopfAlgebra/Quantum/Yangian/Classification.lean) presentations.
* For R1537, finite generation extends to [abelian groups](../../CatLib/HopfAlgebra/Cohomology/AbelianGroup.lean)
  and [tensor products](../../CatLib/HopfAlgebra/Cohomology/TensorProduct.lean).
  A separate [ADE criterion](../../CatLib/FusionCategory/Frobenius/ModuleDynkin.lean)
  applies to module graphs of simple self-dual generators.

### Pointed maps, geometric braids and representation theory

* For R1248, [coherent products](../../CatLib/FusionCategory/Grading/DiagramExtension.lean)
  give maps out of the classifying space. The [cylinder comparison](../../CatLib/FusionCategory/Grading/CylinderComparison.lean)
  and [pointed classification](../../CatLib/FusionCategory/Grading/ExtensionClassification.lean)
  identify precisely the maps that represent a given marked extension.
  The [realization of a prescribed Picard action](../../CatLib/FusionCategory/Grading/PicardLiftedRealization.lean)
  treats R1133. [Positive pairings](../../CatLib/FusionCategory/Morita/PicardPairingChange.lean)
  also apply to degenerate braided categories.
* For R26 and R27, the [integral calculation](../../CatLib/BraidGroup/LawrenceKrammer/Homology/Leray/FreeRank.lean)
  and [comparison of the half twists](../../CatLib/BraidGroup/LawrenceKrammer/Homology/Comparison.lean)
  relate the homology of the configuration cover to the faithful representation.
* For R728–730, see the [graph planar algebra](../../CatLib/OperatorAlgebra/Planar/Graph/Dimension.lean).
  The annular classification at [index parameter above two](../../CatLib/TemperleyLieb/Annular/Classification/TwoLt.lean)
  and at [roots of unity](../../CatLib/TemperleyLieb/Annular/Classification/RootOfUnity.lean)
  treats R758, R759 and R761. The [annular representation](../../CatLib/TemperleyLieb/Annular/StarRep/Unitary.lean)
  and [GNS tower](../../CatLib/OperatorAlgebra/VonNeumann/TowerGNSUnique.lean)
  proofs share the [unitary extension from a dense span](../../CatLib/Analysis/DenseSpanIsometry.lean).
* For R1308–1312, see the [quantum affine character ring](../../CatLib/HopfAlgebra/Quantum/Affine/Character/RepresentationRing.lean).
  For R964, [relative middle generators](../../CatLib/TensorCategory/Module/RelativeMiddleGenerator.lean)
  supply a criterion for natural families of balanced maps.
* For R1016, see [the E₆ algebra](../../CatLib/Models/SlTwo/E6Algebra.lean)
  and [extension graphs](../../CatLib/Models/SlTwo/ExtensionGraphIso.lean).
  Related calculations of [handle multiplicities](../../CatLib/Models/SlTwo/HandleBlocks.lean),
  [odd twists](../../CatLib/Models/SlTwo/OddTwistIrreducible.lean)
  and [cyclotomic expansion](../../CatLib/NumberTheory/CyclicExpansion/Recovery.lean)
  enter the study of R539 and R1122.
* For R580 and R1163–1166, see [finite gauge theory](../../CatLib/TQFT/DijkgraafWitten.lean),
  [classifying spaces](../../CatLib/TQFT/ClassifyingSpace.lean),
  the [degree-one Eilenberg–Mac Lane condition](../../CatLib/Topology/EilenbergMacLane.lean)
  and [mapping spaces](../../CatLib/Topology/Homotopy/MappingSpace.lean).
  For R1461–1462, the [circle calculation](../../CatLib/AlgebraicTopology/Blob/Circle/Hochschild.lean)
  compares the blob complex and Hochschild chains.

## Prime modular categories and their WZW models

R223 classifies based rings of prime complex modular categories in ranks two through five.
The [numerical argument](../../CatLib/Classification/Modular/SmallRank.lean) draws on
the low-rank lemmas at the revision above, including the Galois and dimension constraints.
The [categorical comparison](../../CatLib/Classification/Modular/Categorical.lean)
applies it directly to CatLib simple classes. The [catalog](../../CatLib/Classification/Modular/Catalog.lean)
reuses the existing verified tables and their fusion laws. The
[Grothendieck theorem](../../CatLib/Classification/Modular/Grothendieck.lean)
detects equivalence by the rank and the numbers of invertible and self-dual simples.

The [twelve representatives](../../CatLib/Classification/Modular/WZW.lean)
come with compatible ribbons and based-ring identifications.
[Müger factorization](../../CatLib/FusionCategory/MugerRank.lean) treats prime ranks,
and the [rank-four criterion](../../CatLib/Classification/RankFour/Modular/Primality.lean)
tests rank-two closed sets. The constructions use the [full and integral SU(2) models](../../CatLib/Models/SlTwo/Prime.lean),
the [cyclic models](../../CatLib/Models/WZW/CyclicRules.lean) and the
[level-one D₄ twists](../../CatLib/Models/WZW/EvenOrthogonalEight/LevelOne.lean).
At A₂ level four, the [vector graph](../../CatLib/Models/WZW/SpecialLinearThree/Graph.lean)
determines the [integral fusion table](../../CatLib/Models/WZW/SpecialLinearThree/IntegralRows.lean).
[Restriction of the ambient ribbon](../../CatLib/Models/WZW/SpecialLinearThree/Adjoint.lean)
gives the final prime model. The [client checks](../../Tests/PrimeModularModels.lean)
identify every category and test the classification in independent object and morphism universes.

## Extensions, centers and reconstruction

* R1132 identifies [marked braided crossed extensions](../../CatLib/FusionCategory/Grading/CrossedExtensionClassification.lean)
  with pointed homotopy classes of maps into the [Picard space](../../CatLib/FusionCategory/Morita/PicardSpace.lean).
  The base braiding can be degenerate. R1248 gives the corresponding
  [Brauer–Picard classification](../../CatLib/FusionCategory/Grading/ExtensionClassification.lean).
  The [paper reader](../../papers/P2009_Etingof_Nikshych_Ostrik_FusionCategoriesAndHomotopy/Main.lean)
  compares these descriptions with the obstruction and torsor results.
* R1133 includes the [existence criterion for a prescribed lift](../../CatLib/FusionCategory/Grading/MarkedObstruction.lean)
  over a nondegenerate base and [equivalence of presented lifts](../../CatLib/FusionCategory/Grading/LiftedModels.lean).
  On each nonempty fiber the [third-cohomology torsor](../../CatLib/FusionCategory/Grading/LiftedTorsor.lean)
  acts on equivalence classes preserving the neutral marking and the lift comparison.
  [Normalized cocycle twists](../../CatLib/FusionCategory/Grading/LiftedTwist.lean)
  compute the translation between any two extensions.
  The [universal class and its pullback](../../CatLib/FusionCategory/Grading/PicardExtensionCriterion.lean)
  give the obstruction for every monoidal lift. The
  [classification for larger groups](../../CatLib/FusionCategory/Grading/LiftedClassification.lean)
  keeps both the cohomology classes and the marked extensions over the original finite group.
* For R964 the [balanced product of endofunctors](../../CatLib/TwoCategory/Modules/Relative/EndUniversal.lean)
  has a [compatible monoidal comparison](../../CatLib/TwoCategory/Modules/Relative/EndUniqueness.lean).
  [Target exactness](../../CatLib/FusionCategory/Morita/RelativeEndExact.lean) follows from the module hypotheses.
  R965 includes [reconstruction of exact modules by their full centers](../../CatLib/TensorCategory/Module/ActionEnd/OrbitReconstruction.lean).
  Recovering the [enveloping action](../../CatLib/FusionCategory/Morita/EnvelopingRecovery.lean)
  from a closed center pair detects bimodule equivalences.
  [Realization of every closed pair](../../CatLib/FusionCategory/Morita/BimoduleRealization.lean)
  gives the [bijection on nonzero bimodule classes](../../CatLib/FusionCategory/Morita/CenterFullyFaithful.lean).
  The [product criterion](../../CatLib/FusionCategory/Finiteness/IndecomposableProduct.lean)
  identifies the two formulations of indecomposability.

## Other comparisons within CatLib

* R305 constructs the [free rigid category](../../CatLib/CategoryTheory/Monoidal/FreeRigid/Freeness.lean)
  using [isotopy classes](../../CatLib/CategoryTheory/Monoidal/FreeRigid/IsotopyClasses.lean).
  For R168 the [tower shifts](../../CatLib/OperatorAlgebra/Subfactor/Tower/ShiftBy.lean)
  and [vertical composition](../../CatLib/OperatorAlgebra/Subfactor/Tower/Vertical.lean)
  use the existing algebraic Jones tower.
* R127–130 include [triangular decomposition](../../CatLib/HopfAlgebra/Quantum/LatticeTriangular.lean),
  [uniqueness of the Hopf structure](../../CatLib/HopfAlgebra/Quantum/HopfUniqueness.lean),
  [complete reducibility](../../CatLib/HopfAlgebra/Quantum/CompleteReducibility.lean),
  [classification by dominant weights](../../CatLib/HopfAlgebra/Quantum/HighestWeight/Classification.lean)
  and the [Weyl character identity](../../CatLib/HopfAlgebra/Quantum/HighestWeight/WeylFiniteType.lean).
  In R130 the [tensor decomposition and character identity](../../CatLib/HopfAlgebra/Quantum/HighestWeight/SimpleTensor.lean)
  use one list of dominant weights. The [representation ring](../../CatLib/HopfAlgebra/Quantum/HighestWeight/RepresentationRing.lean)
  of finite-dimensional type-one modules is the Weyl-invariant integral group ring
  for finite type over an algebraically closed field of characteristic different from two
  with parameter of infinite order. The coefficients count the
  [simple summands](../../CatLib/HopfAlgebra/Quantum/HighestWeight/SimpleClasses.lean).
  CatLib also [specializes the highest-weight action](../../CatLib/HopfAlgebra/Quantum/HighestWeight/GenericRealization.lean)
  to compare the [two weight categories](../../CatLib/HopfAlgebra/Quantum/HighestWeight/GenericEquivalence.lean).
  In characteristic zero this identifies the divided-power representation ring.
  In [rank one](../../CatLib/Models/SlTwo/GenericClebschGordan.lean) this is the
  [invariant Laurent ring](../../CatLib/Models/SlTwo/GenericCharacters.lean).
* R338 includes the [Temperley–Lieb comparison](../../CatLib/TemperleyLieb/SlTwoRealization.lean)
  and the [level-two quotient](../../CatLib/TemperleyLieb/VerlindeTwo.lean).
  At every positive level, [Weyl modules in the tilting quotient](../../CatLib/Models/SlTwo/QuantumFusion.lean)
  give all the simple objects. The [Jones–Wenzl comparison](../../CatLib/TemperleyLieb/TiltingComparison.lean)
  extends to [finite sums](../../CatLib/TemperleyLieb/AdditiveCompletion.lean).
  The precise parameters admitting a strong monoidal comparison differ for
  [positive-loop Temperley–Lieb](../../CatLib/TemperleyLieb/TiltingMonoidal.lean)
  and [the recoupling model](../../CatLib/Models/SlTwo/QuantumMonoidal.lean).
  R448 uses the [Hecke action](../../CatLib/Models/SlTwo/Hecke.lean).
  R780 identifies the [second highest-weight representation with cover homology](../../CatLib/BraidGroup/LawrenceKrammer/WeightTwo/Homology.lean).
* For R533 and R4614 see [encircling on the handle](../../CatLib/ModularFunctor/HandleEncircling.lean),
  [the odd-level integral sector](../../CatLib/Models/SlTwo/EvenHandle.lean) and
  [fusion operators](../../CatLib/Models/SlTwo/FusionOperators.lean).
  Geometric identification with general skein spaces and mapping cylinders remains open here.
* R1015–1016 compare [module categories and ADE graphs](../../CatLib/Models/SlTwo/ModuleClassification.lean)
  and [connected étale algebras and their action graphs](../../CatLib/Models/SlTwo/ExtensionGraphIso.lean).
  The [E₇ algebra](../../CatLib/Models/SlTwo/E7Extension.lean) at level 16
  and the [connected étale E₈ algebra](../../CatLib/Models/SlTwo/E8Extension.lean)
  at level 28 realize the two exceptional module categories.
  [Module equivalence classes](../../CatLib/Models/SlTwo/ModuleClasses.lean)
  and [algebra isomorphism classes](../../CatLib/Models/SlTwo/ExtensionClasses.lean)
  are classified by their allowed ranks in CatLib’s complex SU(2) model.
  The [module classification](../../CatLib/Models/SlTwo/QuantumModuleClasses.lean)
  and [algebra classification](../../CatLib/Models/SlTwo/QuantumExtensions.lean)
  extend to the principal tilting quotient with its
  [transported ribbon structure](../../CatLib/Models/SlTwo/QuantumRibbon.lean).
