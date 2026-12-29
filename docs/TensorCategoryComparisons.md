# Tensor category comparisons and classifications

The statements below use CatLib’s categories, functors and quotients. The result readers
give short `#check` lists. The links in the proofs lead to individual modules for smaller imports.
The [source register](../LICENSES/quantum-topology/README.md) records the reference proofs and licenses.

## SU(2) module categories and algebras

In the complex recoupling model at level $\ell>0$, take a nonzero indecomposable
finite semisimple module category. Its graph records the action of spin ½ on the
simple classes. [All ADE graphs](../CatLib/Models/SlTwo/ModuleClassification.lean)
of Coxeter number $\ell+2$ occur. An isomorphism of the unrooted graphs
is equivalent to a linear module equivalence. At this fixed level the number of
vertices already determines the graph.

| Graph | Level | Rank | Connected étale algebra |
| --- | --- | --- | --- |
| A | Every positive level | $\ell+1$ | Unit |
| D | Even $\ell\ge 4$ | $\ell/2+2$ | Exactly when $4\mid\ell$ |
| E₆ | 10 | 6 | Yes |
| E₇ | 16 | 7 | No |
| E₈ | 28 | 8 | Yes |

The [E₇ multiplication](../CatLib/Models/SlTwo/E7Multiplication.lean) uses weights 0, 8 and 16.
The resulting [separable algebra](../CatLib/Models/SlTwo/E7Extension.lean) is noncommutative.
The [E₈ construction](../CatLib/Models/SlTwo/E8Extension.lean) has one copy each of
weights 0, 10, 18 and 28. Its [associativity proof](../CatLib/Models/SlTwo/E8Associativity.lean)
reduces the equations to the supported channels. In both cases right modules give the
exceptional graph. For a connected étale algebra, rank counts **all** simple right
modules. It determines the algebra up to isomorphism, including the unit at level zero.

* [Module classes](../CatLib/Models/SlTwo/ModuleClasses.lean) use small representatives.
  Rank defines the class of an action in any universe. Every right-module presentation yields that class.
* [Algebra classes](../CatLib/Models/SlTwo/ExtensionClasses.lean) use `IsExtensionRank`.
  At positive level the map to module classes detects exactly the allowed ranks.
* The [principal quantum model](../CatLib/Models/SlTwo/QuantumModuleClasses.lean)
  satisfies the same classification at positive level, including the
  [product criterion for indecomposability](../CatLib/Models/SlTwo/QuantumModuleProducts.lean).
  Its [algebra classification](../CatLib/Models/SlTwo/QuantumExtensions.lean) uses the
  [transported ribbon structure](../CatLib/Models/SlTwo/QuantumRibbon.lean).
  This structure is positive and modular. The Weyl simples have the Casimir twist
  and the E₈ algebra has trivial twist. Identifying this braiding with a separately
  constructed universal R-matrix would require a further comparison.

See the [ADE reader](../results/ADEModuleGraphs.lean).

## Prescribed lifts and the fourth obstruction

Let $C$ be a Müger-nondegenerate braided fusion category over an algebraically closed
field $k$ of characteristic zero. Fix a finite group $G$ and a monoidal lift
$L\colon G\to\operatorname{Aut}^{\rm br}(C)$, including its tensor constraints.
The [universal theorem](../CatLib/FusionCategory/Grading/PicardExtensionCriterion.lean)
constructs a single class on the monoidal nerve of braided autoequivalences with weak units.
The [sector pentagon](../CatLib/FusionCategory/Grading/PicardFourthObstruction.lean)
characterizes the pullback for every lift. With the short-over-long convention,

$$
O_4(L)=L^*\kappa_4=-\operatorname{sectorObstruction}_4(L)\in H^4(G,k^\times).
$$

A marked crossed extension realizing $L$ exists exactly when this class vanishes.
Equivalences in the fiber preserve both the neutral marking and the comparison with
$L$. The [quotient of extensions](../CatLib/FusionCategory/Grading/LiftedClasses.lean)
then carries the unique $H^3(G,k^\times)$-torsor action specified by
[twisting associators on homogeneous triples](../CatLib/FusionCategory/Grading/LiftedTwist.lean).
For $k=\mathbb C$ this gives the requested complex coefficients. Choosing an extension
as origin gives a bijection with cohomology.

With $k$ in universe `u`, the category has objects in `u+1` and morphisms in `u`.
[Reindexing](../CatLib/FusionCategory/Grading/LiftedUniverse.lean) and
[`fourth_obstruction_classification_ulift`](../CatLib/FusionCategory/Grading/LiftedClassification.lean)
allow a finite group in `max u v` using raised coefficients. The obstruction and the
cocycle test for the torsor action are independent of the small model.
See the [extension reader](../results/FusionExtensions.lean).

## The center on bimodule classes

Take nonzero indecomposable multifusion categories $C,D$ over an algebraically closed
field of characteristic zero. Objects and morphisms of both categories use the same
universe. The field can live in another universe. The source consists of all **nonzero**
finite semisimple bimodules, including decomposable ones. The target records the
[closed pair](../CatLib/FusionCategory/Morita/ClosedCenterPair.lean) from the reversed
braided center of $C$ and the center of $D$. Equivalence compares the specified
functors in the center, so the half-braidings enter the comparison.

1. [Recover the enveloping action](../CatLib/FusionCategory/Morita/EnvelopingRecovery.lean)
   on pure pairs and extend by the Deligne universal property.
   [Recognition](../CatLib/FusionCategory/Morita/BimoduleRecognition.lean) then
   reconstructs a bimodule equivalence.
2. [Realize any closed pair](../CatLib/FusionCategory/Morita/BimoduleRealization.lean)
   by a bimodule and compare its bimodule endofunctors with the target.
3. [`centerPairEquiv`](../CatLib/FusionCategory/Morita/CenterFullyFaithful.lean)
   gives the bijection on equivalence classes. The tensor product on endofunctors
   uses functional composition.

For composition, the [balanced product of endofunctors](../CatLib/TwoCategory/Modules/Relative/EndUniversal.lean)
admits a [strong monoidal comparison](../CatLib/TwoCategory/Modules/Relative/EndUniqueness.lean)
with any compatible realization. It respects both outer center actions.
If the composite bimodule is semisimple, every additive endofunctor of the
realization is [exact](../CatLib/FusionCategory/Morita/RelativeEndExact.lean).
See the [Morita reader](../results/CategoricalMoritaTheory.lean).

## Generic finite-type quantum groups

For finite Cartan type with finite index set, take an algebraically closed field
of characteristic different from two and a parameter of infinite multiplicative order.
In the category of finite-dimensional type-one modules, the
[simple objects](../CatLib/HopfAlgebra/Quantum/HighestWeight/SimpleClasses.lean)
are classified by dominant integral weights. The theorem
[`exists_tensorRep_highestSimple_equiv`](../CatLib/HopfAlgebra/Quantum/HighestWeight/SimpleTensor.lean)
gives a single list of dominant weights $z_j$ satisfying both

$$
L(x)\otimes L(y)\simeq\bigoplus_j L(z_j),\qquad
\chi_x\chi_y=\sum_j\chi_{z_j}.
$$

The intertwining isomorphism and the character identity share multiplicities.
[`FiniteTypeOne.characterRingEquiv`](../CatLib/HopfAlgebra/Quantum/HighestWeight/RepresentationRing.lean)
identifies the Grothendieck ring with $\mathbb Z[P]^W$. The simple classes form
an integral basis, and `finrank_hom_tensor` identifies each coefficient with
$\dim\operatorname{Hom}(L(z),L(x)\otimes L(y))$.
The ring construction uses the same universe for the field and the finite index type.
Commutativity and existence of objectwise tensor-swap isomorphisms follow.
These statements make no choice of a natural braiding.

The [restriction functor](../CatLib/HopfAlgebra/Quantum/HighestWeight/GenericRestriction.lean)
for Lusztig’s divided-power weight modules is fully faithful already at infinite
order. The torus recovers the integral grading and the quantum factorials recover
the divided powers. To lift a simple, the
[specialization proof](../CatLib/HopfAlgebra/Quantum/HighestWeight/GenericRealization.lean)
compares vacuum coefficients of lowering words in the two Verma modules. This
extends the action to the highest-weight quotient. A
[torus eigenbasis](../CatLib/HopfAlgebra/Quantum/HighestWeight/GenericBasis.lean)
then supplies the grading. For finite type under the field hypotheses above,
[`WeightModule.restrict_isEquivalence`](../CatLib/HopfAlgebra/Quantum/HighestWeight/GenericEquivalence.lean)
identifies the two linear categories. The comparison uses no separate hypothesis
that each dominant weight is realizable.

The [divided-power tensor structure](../CatLib/HopfAlgebra/Quantum/WeightMonoidal.lean)
uses characteristic zero and works in any common universe for the field and
the index type. In that setting restriction is
strong monoidal, `WeightModule.tensor_decomposition` gives the simple summands
and the character product together, and `WeightModule.characterRingEquiv`
computes the representation ring. In [rank one over ℂ](../CatLib/Models/SlTwo/GenericClebschGordan.lean),
`Generic.existsUnique_string` proves exhaustion and `Generic.characterRingEquiv`
identifies the whole ring with the inversion-invariant integral Laurent polynomials.
The [Laurent identity](../CatLib/LieTheory/HighestWeight/ClebschGordan.lean) gives
`Generic.tensorStrings`, an isomorphism of the tensor product with the direct sum
of the indicated strings. See the [quantum groups reader](../results/HopfAndQuantumGroups.lean)
and [tests on integral weights](../Tests/QuantumGenericWeights.lean).

## Temperley–Lieb and the tilting quotient

Write $p=\exp(\pi i/(\ell+2))$ and $\delta=p+p^{-1}$ for $\ell>0$.
Take $q$ with $q^2$ of order $\ell+2$.
[The tilting category](../CatLib/HopfAlgebra/Quantum/SL2/Tilting.lean)
uses retracts of finite sums of tensor words in the unit and the standard module.
Morphisms preserve integer weights and intertwine the divided powers.
The [quotient](../CatLib/HopfAlgebra/Quantum/SL2/TiltingQuotient.lean)
uses the radical of the quantum trace. This presentation works directly with the
tensor-generated category and requires no general classification of indecomposable tiltings.

The Weyl module of weight $\ell+1$ vanishes in the quotient.
[The surviving Weyl objects](../CatLib/Models/SlTwo/QuantumFusion.lean)
and the [Jones–Wenzl objects](../CatLib/TemperleyLieb/SlTwo.lean) each give one
simple per label $0,\ldots,\ell$. Label $c$ occurs once in $a\otimes b$ if
$|a-b|\le c\le\min(a+b,2\ell-a-b)$ and $a+b+c$ is even. All other multiplicities vanish.

Over $\mathbb C$ take the Karoubi envelope of the positive-loop diagram category
and quotient by negligible morphisms. The
[Jones–Wenzl functor](../CatLib/TemperleyLieb/TiltingComparison.lean) from this
quotient to the tilting quotient is fully faithful. It sends the surviving
Jones–Wenzl object of each label $0\le a\le\ell$ to its Weyl object.
[Adjoining finite sums](../CatLib/TemperleyLieb/AdditiveCompletion.lean) to the
source gives an idempotent-complete fusion category linearly equivalent to both
the tilting quotient and recoupling SU(2). The label-preserving linear equivalences have
unit and natural binary tensor comparisons. The following table describes existence
of **coherent** strong monoidal structures on the comparisons.

| Comparison | Exact parameter condition |
| --- | --- |
| [Tilting quotient to recoupling SU(2)](../CatLib/Models/SlTwo/QuantumMonoidal.lean) | $q=p$ or $p^{-1}$ |
| [Positive-loop Temperley–Lieb to the tilting quotient](../CatLib/TemperleyLieb/TiltingMonoidal.lean), before and after adjoining sums | $q=-p$ or $(-p)^{-1}$ |
| [Positive-loop Temperley–Lieb to recoupling SU(2)](../CatLib/TemperleyLieb/TiltingObstruction.lean), sending the strand to spin ½ | Impossible at positive level |

The fundamental self-duality loops are $-(q+q^{-1})$ on the quantum module,
$-\delta$ on spin ½ and $+\delta$ on the Temperley–Lieb strand.
[The Pieri criterion](../CatLib/Models/SlTwo/PieriComparison.lean) supplies coherence
when the loops agree. At $-p$ the tensor structures on the two Temperley–Lieb functors
can be chosen compatibly with restriction. The existence statements allow the
tensorator to be chosen anew. See the [Temperley–Lieb reader](../results/TemperleyLieb.lean)
and [quantum sl₂ reader](../results/SlTwo.lean).

## Reusing the proofs

* [`LinearTransport`](../CatLib/CategoryTheory/Linear/MonoidalTransport.lean)
  provides scoped additive and linear instances on transported monoidal categories
  and on both functors of the equivalence.
* [Fusion category transport](../CatLib/FusionCategory/Equivalence.lean)
  lets you keep the given abelian structure and duals, keep just the duals,
  or pull both back. In particular `FusionCategory.ofEquivalenceWithRigid`
  preserves the chosen duals by definitional equality, as checked in the
  [transport tests](../Tests/MultifusionTransport.lean).
  [Local finiteness](../CatLib/CategoryTheory/Abelian/FiniteLength.lean) pulls
  back along faithful exact linear functors. For
  [scalar endomorphisms](../CatLib/CategoryTheory/Linear/EndAlgebraEquivalence.lean)
  a faithful linear functor suffices.
* [`ObjectPresentation`](../CatLib/FusionCategory/ObjectPresentation.lean)
  adds labels to objects and forgets them on morphisms. Labels on tensor
  products and duals can depend on the input labels. Evaluation gives a strict
  tensor equivalence and computes pivotal traces. Both
  [sum frames](../CatLib/FusionCategory/Frobenius/PresentedWords.lean) and
  [marked words](../CatLib/FusionCategory/Frobenius/TargetTags.lean) use this construction.
* [`ClassifiedBy`](../CatLib/Classification/Invariant.lean) separates realization
  of the allowed labels from recognition of the equivalence relation.
  Use [`ofEquiv` or `ofLabels`](../CatLib/Classification/InvariantEquivalence.lean)
  with an existing quotient equivalence. Use `exists_unique_iff` for uniqueness
  up to equivalence and `existsUnique_class_iff` for uniqueness on the quotient.
  The API applies to rank, center pairs, highest weights and fixed-lift twists.
* [`SchurGenerators.simpleClassEquiv`](../CatLib/CategoryTheory/Semisimple/SchurComparison.lean)
  allows independent universes for labels, scalars, objects and morphisms.
  Identifying the simple classes requires no chosen sums. Finite sums give the
  equivalence with graded vector spaces. See the [regression tests](../Tests/SchurGenerators.lean).
