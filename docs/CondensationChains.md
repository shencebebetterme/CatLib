# Condensation in stages

[Lean reader](../results/CondensationChains.lean) ·
[Worked examples](../Tests/CondensationChainsReader.lean) ·
[Local module constructions](../results/AnyonCondensation.lean)

After condensing a connected étale algebra A, which sequences of further
condensations are possible? In a braided fusion category C over an
algebraically closed field k, the answer can be read off from the classes
above A in C. This works for a degenerate braiding and for a nontransparent A.

## What a step records

An [étale algebra](../CatLib/FusionCategory/EtaleComponents.lean) has
dim Hom(𝟙,A) connected factors. Their projections agree up to reindexing and
algebra isomorphisms, and any algebra map to a connected target factors
through exactly one projection.

For connected étale algebras, write x = [A] ≤ y = [B] when there is a
unital algebra map A → B. This is the
[embedding order](../CatLib/FusionCategory/CondensableOrder.lean).
Writing d(x) = FPdim(A), the [index](../CatLib/FusionCategory/CondensableIndex.lean)
of the step is d(y)/d(x). It is the Frobenius–Perron dimension of B viewed as
a local A-algebra, hence an algebraic integer. If both dimensions are
natural numbers, d(x) divides d(y).

For a strict chain from x to y with n steps, the product of the indices
is d(y)/d(x) ≥ 2ⁿ. Equality holds precisely when each step has index 2.
In particular, a strict step of index less than 4 admits no proper
intermediate class. The greatest possible number of steps starting at x
is its coheight h, with 2ʰ d(x) ≤ FPdim(C).
The [chain API](../CatLib/FusionCategory/CondensationChains.lean) uses
`terminalSeries x indices` for a strict chain starting at x and ending at
**any maximal class**, with the specified ordered list of indices.
Such a chain may skip intermediate classes.

## Pointed subalgebras of a fixed algebra

Write H(A) for the subgroup of invertible simple classes occurring in A.
An invertible simple occurs in a connected étale algebra with multiplicity
at most one. For a pointed source this gives a
[unique factorization](../CatLib/FusionCategory/Pointed/AlgebraFactorization.lean)
over A whenever the two supports are nested. Thus this correspondence
keeps track of [actual subobjects in the category of internal monoids](../CatLib/FusionCategory/Pointed/AlgebraSubobjects.lean).
Two inclusions are identified by an algebra isomorphism that commutes
with the inclusions into A.

The pointed connected étale subalgebras of A form the
[subgroup lattice](../CatLib/FusionCategory/Pointed/AlgebraIntervals.lean)
of the largest subgroup of H(A) whose order is nonzero in k. In
characteristic zero this is all of H(A). In characteristic p it consists
of the elements of order prime to p. The dimension of each subalgebra
equals the order of its subgroup. A fully faithful linear braided tensor
functor [transports this lattice](../CatLib/FusionCategory/Pointed/AlgebraTransport.lean)
by its action on invertibles. This transport is independent of the chosen
identification of the ambient algebra.

For A ≤ B with **B pointed**, the [intermediate algebras](../CatLib/FusionCategory/Pointed/AlgebraIndices.lean)
correspond to subgroups of H(B)/H(A). Every ordered factorization of
the index into integers greater than one occurs as the index list of a
[strict chain](../CatLib/FusionCategory/Pointed/AlgebraChains.lean)
with these endpoints. A chain is saturated when no step admits a proper
intermediate algebra. Its indices are precisely the prime factors with
multiplicity, and every permutation occurs.

For the [canonical algebra in a fusion center](../CatLib/FusionCategory/Center/CanonicalIntervals.lean),
the group is the kernel of forgetting the half-braiding on invertible
classes. Equivalently one can use the character group of the universal
grading. Here the underlying fusion category need not be braided.
The center is assumed fusion, and the field is algebraically closed.

## Lifting with a chosen starting point

The [extension equivalence](../CatLib/FusionCategory/EtaleExtensions.lean)
identifies connected étale algebras in the local category C⁰_A with
connected étale algebras B in C equipped with a map A → B. Forgetting this
map gives `LocalModules.ambientClasses`. For each local class b, its entire
upper interval maps onto the upper interval of its image. This allows
one to [lift a strict chain](../CatLib/FusionCategory/LocalExtensionChains.lean)
starting at that image with b fixed as its first term.

* `LocalModules.terminalSeries_iff` identifies the lists attainable from
  [A] in C with those attainable from the tensor unit in C⁰_A.
* `LocalModules.krullDim_condensableClasses` identifies the Krull dimension
  of the local order with the coheight of [A].
* [Maximality of A](../CatLib/FusionCategory/MaximalCondensation.lean) is
  equivalent to complete anisotropy of C⁰_A, meaning that every connected
  étale algebra there is isomorphic to the unit.
* A [linear braided equivalence](../CatLib/FusionCategory/EtaleChainTransport.lean)
  transports the chains themselves by `terminalSeriesEquiv`, preserving
  the full list of indices.

## Dominant functors

### Over arbitrary fields

Let F be a dominant tensor functor from a multitensor category C to a
finite multitensor category D, with a monoidal adjunction F ⊣ R.
[Preservation of separability](../CatLib/TensorCategory/Dominance/Separability.lean)
for all associative algebras reduces to separability of R(𝟙).

For F braided, applying R identifies [commutative extensions](../CatLib/TensorCategory/Dominance/Vacuum.lean)
of B in D with those of R(B) in C. Suppose also that F is linear.
If R(𝟙) is separable, the comparison restricts to extensions with
[connected étale targets](../CatLib/FusionCategory/DominantExtensions.lean).
The base B can be any commutative algebra. The comparison of
[local modules](../CatLib/TensorCategory/Dominance/LocalImage.lean)
over B and R(B) works even without separability of R(𝟙).

### Braided fusion categories

Return to an algebraically closed field k of characteristic zero. Let F from C to D be a
braided tensor functor with a monoidal adjunction F ⊣ R. The two
categories may have different object and morphism universes.
The [lax monoidal right adjoint](../CatLib/FusionCategory/EtaleAdjoint.lean)
preserves étale algebras. If F is k-linear, R also preserves connectedness.
Additivity follows from the adjunction.

For the rest of this section assume F is k-linear. If F is fully faithful,
[F(R(B))](../CatLib/FusionCategory/CondensableAdjunction.lean) represents the
greatest class below [B] in the image of F.

For dominant F, the algebra A = R(𝟙) is transparent and connected étale.
The [comparison](../CatLib/FusionCategory/DominantComparison.lean) gives a
linear braided equivalence from D to C⁰_A identifying R monoidally with
the forgetful functor. This has three consequences.

* [Condensing B in D](../CatLib/FusionCategory/DominantSequential.lean)
  gives a category braided equivalent to condensing R(B) in C, including
  when the étale algebra B is disconnected.
* [Lifting along R](../CatLib/FusionCategory/DominantLifting.lean)
  preserves the attainable lists of indices above a connected étale B.
* [Complete anisotropy of D](../CatLib/FusionCategory/AnisotropicQuotient.lean)
  is equivalent to F sending the carrier of every connected étale
  algebra of C to a sum of tensor units. The first worked example uses
  this to test maximality of R(𝟙) entirely inside C.

## A subgroup tower

Return to arbitrary characteristic. Let a finite group G act by braided
tensor autoequivalences of C and assume |G| is invertible in k.
For H ≤ G, [condensation at functions on G/H](../CatLib/TensorCategory/Equivariantization/SubgroupCondensation.lean)
in Cᴳ gives Cᴴ. The free functor corresponds to restriction by a monoidal
natural isomorphism. The [examples](../Tests/CondensationChainsReader.lean)
show that the lists attainable above this algebra agree with those
attainable from the unit of Cᴴ. If C is completely anisotropic, the
[regular algebra is greatest](../CatLib/TensorCategory/Equivariantization/MaximalCoset.lean)
and every such list has product |H|. Under the same anisotropy hypothesis,
[every connected étale algebra in Cᴳ](../CatLib/TensorCategory/Equivariantization/EtaleDescent.lean)
gives a restriction to some subgroup H.

For H ≤ K ≤ G, [restriction in stages](../CatLib/TensorCategory/Equivariantization/CosetStages.lean)
agrees with direct restriction. Compatibility with the quotient projections
determines the comparison uniquely. The comparisons compose when one changes
the intermediate subgroup, even between incomparable choices. No normality
assumption is needed. In characteristic zero,
[`IsTannakian.restriction_tower`](../CatLib/Models/FiniteGroupRepresentations/TannakianTower.lean)
chooses a single finite group model for an ordinary Tannakian fusion category.
For each A it chooses a subgroup K before treating all extensions A → B
by restriction to subgroups of K.

## Realizing a dominant functor as restriction

Over an algebraically closed field of characteristic zero,
[DMNO, Corollary 3.24](https://arxiv.org/pdf/1009.2117v2#page=14) applies
to any dominant k-linear braided tensor functor F from C to D. Dominance
means that every object in D is a subquotient of an image. In CatLib,
[`exists_restriction_model`](../CatLib/FusionCategory/DominantRestriction.lean)
chooses a finite group G acting by braided tensor autoequivalences on B
and a linear braided equivalence E from C to Bᴳ **before** choosing D
or F. For each F there is a subgroup H ≤ G and a linear braided
equivalence J from D to Bᴴ with a monoidal natural isomorphism

```text
J ∘ F ≅ Resᴳ_H ∘ E.
```

The proof has three steps.

1. Every object mapping nontrivially to an étale algebra in a symmetric
   fusion category has [nonzero symmetric powers](../CatLib/FusionCategory/Symmetric/EtaleParity.lean)
   in every degree. This excludes odd simple constituents. Applied in
   the Müger center, the even part is the
   [largest Tannakian subcategory](../CatLib/FusionCategory/Symmetric/EtaleCenter.lean)
   there and contains every transparent étale algebra.
2. [De-equivariantization](../CatLib/TensorCategory/Deequivariantization/EtaleQuotient.lean)
   by this subcategory produces B and E. Let R be right adjoint to F.
   The transparent connected étale algebra R(𝟙) becomes a sum of units
   after applying E and forgetting equivariance. With equivariance it
   identifies with functions on G/H.
3. Evaluation at the identity coset gives a character after restriction.
   The [comparison criterion](../CatLib/FusionCategory/DominantAugmentation.lean)
   for dominant functors F and T out of C asks for a character of T(R(𝟙))
   and equality of the global dimensions of the targets. These conditions
   are necessary and sufficient for a linear braided equivalence over C.
   [Taking T to be restriction after E](../CatLib/TensorCategory/Equivariantization/RestrictionCriterion.lean)
   yields J and the comparison. Only the internal endomorphism argument
   for preservation of separability uses a
   [change of Hom universe](../CatLib/FusionCategory/BraidedHomResize.lean).

The ratio FPdim(C)/FPdim(D) is [G : H]. The same construction can be
iterated along a chain of dominant braided functors. The key step is that
the presentation of D still sends each transparent étale algebra to a
sum of units after forgetting equivariance. To check this, apply R to the
algebra and use the split epimorphic counit. The next functor then
corresponds to an inclusion K ≤ H in the original group G. The two
comparisons compose to give restriction from G to K.

Forgetting G gives a [weakly terminal quotient](../CatLib/FusionCategory/DominantRestriction.lean)
Q from C to B. For every F there is a dominant linear braided tensor
functor T from D to B and a monoidal natural isomorphism T ∘ F ≅ Q.
The theorem asserts existence of T without requiring uniqueness.
The index of Q is |G|, the largest possible index. The indices of F and
T multiply to |G|, which is at most FPdim(C).

The [examples](../Tests/DominantRestriction.lean) compute the dimension
of every object under R, compare quotients of minimal global dimension,
detect equivalence when FPdim(C) < 2 FPdim(D) and verify the comparison
for two consecutive restrictions.

## Comparing quotients over a fixed source

Over any algebraically closed field, let F ⊣ R be a monoidal adjunction
of braided fusion categories with F braided. For every étale algebra A,
the [number of algebra maps](../CatLib/FusionCategory/EtaleCharacters.lean)
from A to R(𝟙) is bounded by FPdim(A). Equality holds exactly when F(A)
is a sum of tensor units. This also applies to disconnected A.

The following description of comparison arrows works over any field.
A [braided quotient](../CatLib/FusionCategory/BraidedQuotientCategory.lean)
of C is a dominant linear braided tensor functor F from C to D with
a chosen monoidal adjunction F ⊣ R. An arrow from F to G is represented
by a comparison functor U and a specified monoidal isomorphism U ∘ F ≅ G.
The triangle already forces U to be additive, k-linear and braided.
[Descent to retracts](../CatLib/FusionCategory/DominantTriangle.lean)
proves the first two properties from an ordinary natural isomorphism.
Preservation of braidings uses the monoidality of the isomorphism.
Two representatives define the same arrow when a monoidal natural
isomorphism intertwines their comparisons.

A comparison is invertible exactly when its tensor functor is an
equivalence. The existence of *any* arrow back suffices. In fact every
endomorphism is invertible, since its faithful comparison functor fixes
the image objects of F. These objects generate D up to retracts, and
their Hom spaces are finite dimensional. For fixed F,
[quotients of D](../CatLib/FusionCategory/BraidedQuotientTowers.lean)
form the category of quotients under F, retaining the arrow out of F.

Over any field, every algebra map between the induced units
[lifts to a comparison](../CatLib/FusionCategory/BraidedFactors.lean).
The [tensor comparison for extension of scalars](../CatLib/TensorCategory/Condensation/AugmentedTensor.lean)
is an isomorphism on free modules. Every module is a coequalizer of free
modules, so this test suffices without a separability assumption.
The [induced algebra](../CatLib/FusionCategory/DominantCondensation.lean)
then recovers the target and the functor on free modules.
The projection formula reduces [descent of transformations](../CatLib/TensorCategory/Module/TransformationDescent.lean)
to the counit at the tensor unit. Two lifts of the same algebra map
admit a unique compatible monoidal isomorphism. Every comparison is
monic. The source and both targets can have independent object and
Hom universes. The correspondence `BraidedQuotient.homEquiv` respects
composition across those universes.

If Q is [weakly terminal](../CatLib/FusionCategory/BraidedQuotient.lean),
every further dominant linear braided tensor functor is an equivalence.
Any two weakly terminal quotients are linearly braided equivalent over
the source. Both implications work over any field.

Now take k algebraically closed of characteristic zero.
Sending F to R(𝟙) gives an
[equivalence](../CatLib/FusionCategory/TransparentAlgebras.lean) with
the full subcategory of transparent connected étale algebras. The target
object universe can be chosen freely. Its Hom universe must
[contain a copy of the field](../CatLib/FusionCategory/BraidedHomResize.lean),
as witnessed by the endomorphisms of the tensor unit. A weakly terminal
quotient Q exists. Weak terminality is equivalent to Q sending every
transparent étale algebra to a sum of units, and to complete anisotropy
of the Müger center of its target. The induced algebra has greatest
transparent connected étale class. These characterizations apply to
degenerate sources.

The [finite set of arrows](../CatLib/FusionCategory/BraidedQuotientIndex.lean)
from F to Q has size FPdim(C)/FPdim(D). For any chosen arrow F → G with
G landing in E, every comparison F → Q extends along this arrow in
[precisely FPdim(D)/FPdim(E) ways](../CatLib/FusionCategory/BraidedQuotientFibers.lean).
In particular Aut(Q) has order equal to the index of Q and acts transitively
on all comparisons F → Q. In each such choice of target universes, Q is injective and
a coseparator. It is terminal exactly when its index is one.
The [examples](../Tests/BraidedQuotient.lean) also test the difference
between uniqueness for a fixed algebra map and the possible presence
of nontrivial automorphisms.

## Reading Davydov–Müger–Nikshych–Ostrik

The [paper reader](../papers/P2010_DavydovEtAl_WittGroup/Main.lean) uses
the numbering of arXiv:1009.2117v2. The authors work in characteristic zero.

| Passage | Scope of the corresponding Lean checks |
| --- | --- |
| [Remark 3.2(ii)](https://arxiv.org/pdf/1009.2117v2#page=7) | Decomposition into connected factors. CatLib also counts the factors and matches the projections. |
| [§3.6 and Proposition 3.16](https://arxiv.org/pdf/1009.2117v2#page=12) | Testing étaleness of B over A in the local category, with the structure map retained. |
| [Proposition 3.22](https://arxiv.org/pdf/1009.2117v2#page=13) | Transparency of the algebra induced by a surjective braided tensor functor. The Lean proof of transparency also applies without dominance. |
| [Remark 3.23](https://arxiv.org/pdf/1009.2117v2#page=14) | A transparent étale algebra belongs to the largest Tannakian subcategory of the Müger center. For a connected étale algebra in Rep(G), H is determined up to conjugacy. Free modules over functions on G/H give restriction to H. |
| [Corollary 3.24](https://arxiv.org/pdf/1009.2117v2#page=14) | Existence of a presentation by subgroup restriction for every dominant linear braided tensor functor, with both braided equivalences and the monoidal comparison. |
| [Proof of Theorem 5.13](https://arxiv.org/pdf/1009.2117v2#page=24) | The initial maximality criterion extends to arbitrary braidings. The Witt statement concerns nondegenerate categories. |

CatLib additionally proves the uniform choice for every functor out of C,
the subgroup tower, the quotient of greatest index and the results
about comparison arrows. The chain bounds, the results on ordered lists
and the uniqueness of the comparison for condensation in stages are
also CatLib results. For the regular algebra and its
role in de-equivariantization, see
[Tensor Categories, Chapter 8, §8.23](../books/Etingof_Tensor_Categories/Reading/Chapter08.lean).
