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

Assume now that k has characteristic zero and that C and D have their
morphism spaces in the same universe. Let F from C to D be an additive
k-linear braided tensor functor with a monoidal adjunction F ⊣ R.
The [lax monoidal right adjoint](../CatLib/FusionCategory/EtaleAdjoint.lean)
preserves connected étale algebras. If F is fully faithful,
[F(R(B))](../CatLib/FusionCategory/CondensableAdjunction.lean) represents the
greatest class below [B] in the image of F.

For dominant F, the algebra A = R(𝟙) is transparent and connected étale.
The [comparison](../CatLib/FusionCategory/DominantComparison.lean) gives a
linear braided equivalence from D to C⁰_A identifying R monoidally with
the forgetful functor. This has three consequences.

* [Condensing B in D](../CatLib/FusionCategory/DominantSequential.lean)
  gives a category braided equivalent to condensing R(B) in C, for
  **any** étale B, including a disconnected one.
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

## Reading Davydov–Müger–Nikshych–Ostrik

The [paper reader](../papers/P2010_DavydovEtAl_WittGroup/Main.lean) uses
the numbering of arXiv:1009.2117v2. The authors work in characteristic zero.

| Passage | Scope of the corresponding Lean checks |
| --- | --- |
| [Remark 3.2(ii)](https://arxiv.org/pdf/1009.2117v2#page=7) | Decomposition into connected factors. CatLib also counts the factors and matches the projections. |
| [§3.6 and Proposition 3.16](https://arxiv.org/pdf/1009.2117v2#page=12) | Testing étaleness of B over A in the local category, with the structure map retained. |
| [Proposition 3.22](https://arxiv.org/pdf/1009.2117v2#page=13) | Transparency of the algebra induced by a surjective braided tensor functor. The Lean proof of transparency also applies without dominance. |
| [Remark 3.23](https://arxiv.org/pdf/1009.2117v2#page=14) | For a connected étale algebra in Rep(G), H is determined up to conjugacy. Free modules over functions on G/H give restriction to H. |
| [Proof of Corollary 3.24](https://arxiv.org/pdf/1009.2117v2#page=14) | The calculation for a given braided action and subgroup. Constructing such a presentation for an arbitrary surjective braided tensor functor is a separate assertion. |
| [Proof of Theorem 5.13](https://arxiv.org/pdf/1009.2117v2#page=24) | The initial maximality criterion extends to arbitrary braidings. The Witt statement concerns nondegenerate categories. |

The index bounds, ordered lists and uniqueness of the comparison in stages
are additional CatLib results. For the regular algebra and its role in
de-equivariantization, see
[Tensor Categories, Chapter 8, §8.23](../books/Etingof_Tensor_Categories/Reading/Chapter08.lean).
