# Structural theory of fusion 2-categories

[Paper list](README.md) · [Paper catalog](../../papers/README.md) · [Applications](../../Tests/InfluentialStructural.lean) · [Lean guide](../../CatLib/TwoCategory/Structural.md) · [Proof inventory](Proofs.md#structural-theory-of-fusion-2-categories)

The general results explain which objects are recovered from loops and why the dimension is well defined. The classification covers marked multifusion 2-categories, with further rigidity results for scalar pointed models. Years below are first arXiv postings.

```mermaid
flowchart TD
  S["87, 88 · finite semisimplicity and reconstruction"] --> P["105 · condensates and loop algebras"]
  P --> D["105 · component dimensions"]
  P --> C["97, 106 · connected reconstruction"]
  A["93 · modules"] --> C
  G["104 · pointed pentagonators"] --> E["107 · extension obstruction"]
  G --> R["108 · finite representatives and rigidity"]
  E --> H["107, 108 · symmetries under specialization"]
  R --> H
  R --> T["106 · trivializing cover"]
  T --> B["106 · stabilizer block"]
  D --> B
```

<a id="p105"></a>
### 105 · Thibault D. Décoppet, [On the Dualizability of Fusion 2-Categories](https://arxiv.org/abs/2311.16827) (2023)

[Lean reader](../../papers/P20231128_Decoppet_DualizabilityOfFusion2Categories/Main.lean)

**Condensates.** Compare [Lemma 1.1.3](https://arxiv.org/pdf/2311.16827#page=5). Given two condensations from the same object in a locally finite semisimple bicategory with adjoints, [separable replacement](../../CatLib/TwoCategory/Structural/Connected/Separable.lean) constructs separable algebras in its loop category. The [comparison](../../CatLib/TwoCategory/Structural/Connected/Presentation.lean) proves that the targets are equivalent exactly when these algebras have mutually inverse bimodules. This treats the common-source case by presenting the splittings as ordinary module categories. It leaves the construction of the full Morita 4-category and full dualizability open.

**Dimension.** For the numerical invariant we return to [Douglas–Reutter, Definition 1.2.28 and Proposition 1.2.29](https://arxiv.org/pdf/1812.11933#page=20), [paper 87](Higher.md#p87). Over an algebraically closed field of characteristic zero, [linked simples](../../CatLib/TwoCategory/Structural/Connected/Morita.lean) give Morita equivalent fusion categories of loops. Thus a component contributes a single well-defined reciprocal. The [dimension proofs](../../CatLib/TwoCategory/Structural/Dimension/README.md) give total positivity for a nonempty finite component set, a sharp bound and equality criteria. In particular, the dimension of graded 2-vector spaces is the order of the grading group. The dimension of the module bicategory of a pointed fusion category on that group is its reciprocal.

The separability test involving a dimension of an internal rigid algebra in [paper 97, §5](https://arxiv.org/pdf/2211.04917#page=34) requires its own comparison. The reciprocal sum alone does not supply that test.

<a id="p106"></a>
### 106 · Thibault D. Décoppet and Sean Sanford, [Compact Semisimple Tensor 2-Categories are Morita Connected](https://arxiv.org/abs/2412.15019) (2024)

[Lean reader](../../papers/P20241219_Decoppet_Sanford_MoritaConnectedness/Main.lean)

**Main comparison problem.** See [§4.3, Theorem 4.3.1](https://arxiv.org/pdf/2412.15019#page=36) and [Décoppet, Lemma 4.2.1 and Theorem 4.2.2](https://arxiv.org/pdf/2211.04917#page=30), [paper 97](HigherCenters.md#p97). The following parts are formalized.

1. [Unit component](../../CatLib/TwoCategory/Structural/Connected/README.md). In a Gray fusion 2-category the full bicategory of condensates of the unit inherits a connected fusion structure. Over an algebraically closed field of characteristic zero its underlying bicategory is biequivalent to modules over the braided fusion loops. On loops themselves one gets a braided linear equivalence with the endomorphisms of the regular module.
2. [Support criterion](../../CatLib/TwoCategory/Structural/Cover/Connectivity.lean). Assume hom equivalences for a free construction, faithfulness of the forgetful pseudofunctor on endomorphism categories, and simple transposes of identities on free objects over simples. Then connectedness of the target is equivalent to generation by the underlying object of a chosen simple. [Direct-sum inclusions](../../CatLib/TwoCategory/Structural/Cover/Summands.lean) suffice for the simplicity hypothesis.
3. [Finite cover](../../CatLib/TwoCategory/Structural/Cover/Trivialization.lean). Any fourth cocycle of a finite ordinary group with values in the units of an algebraically closed field becomes a coboundary on an explicit finite extension with abelian kernel. This gives a surjective monoidal map of scalar skeletons. The [stabilizer construction](../../CatLib/TwoCategory/Structural/Cover/Block.lean) produces a connected bicategory with a simple diagonal generator. A [linear equivalence in 2Vect](../../CatLib/TwoCategory/Structural/Cover/Neutral.lean) identifies the underlying diagonal category with the neutral fibre. On the full linear action functors it computes the permutations of multiplicity spaces and detects trivial action by the diagonal centralizer condition. Its [dimension](../../CatLib/TwoCategory/Structural/Cover/Comparison.lean) and the [Klein example](../../CatLib/TwoCategory/Structural/Cover/Klein.lean) are computed exactly.
4. [Witt relation](../../CatLib/TwoCategory/Structural/Witt/Relation.lean). For nondegenerate braided fusion inputs the existence of a complete central action of the folded product is equivalent to ordinary Witt equivalence. The quotient is additively isomorphic to the Witt group.

The general theorem requires a separable internal algebra with the required support and a Morita equivalence to its bimodule 2-category. The stabilizer calculation still needs to be identified with this construction in the completed pointed case. The ordinary-group resolution does not address all finite 2-groups. The unit component alone gives no such Morita witness. Relative Witt theory and the classification of invertible fusion 2-categories also remain open here.

<a id="p107"></a>
### 107 · Thibault Didier Décoppet, [Extension Theory and Fermionic Strongly Fusion 2-Categories](https://arxiv.org/abs/2403.03211) (2024)

[Lean reader](../../papers/P20240305_Decoppet_FermionicExtensions/Main.lean)

**Fixed grading sequence.** The general classification in [§3](https://arxiv.org/abs/2403.03211) uses higher Brauer–Picard data. Here a [group extension](../../CatLib/TwoCategory/Structural/Rigidity/Graded.lean) specifies the lower operations. Each sector is biequivalent to the neutral scalar bicategory and the tensor on vertices realizes every required factorization. The [extension obstruction](../../CatLib/TwoCategory/Structural/Rigidity/Restriction.lean) is the image of the neutral fourth class in the cokernel of restriction. Its vanishing is necessary and sufficient. For an inclusion one can require equality on the nose by [strictifying the lift](../../CatLib/TwoCategory/Structural/Rigidity/Extension.lean).

[Marked extensions](../../CatLib/TwoCategory/Structural/Rigidity/Marked.lean) remember a comparison on the neutral piece, and equivalences respect this comparison up to modification. [A split extension of order 32](../../CatLib/TwoCategory/Structural/Rigidity/Wreath.lean) gives a nonzero obstruction by swapping a twisted and an untwisted Klein factor. The [symmetry group](../../CatLib/TwoCategory/Structural/Symmetry.lean) of each scalar skeleton maps onto the degree automorphisms stabilizing its fourth class, with kernel third cohomology. This computes self-biequivalences modulo modifications. Invertible bimodule 2-categories and fermionic strongly fusion models require additional structure.

<a id="p108"></a>
### 108 · Thibault D. Décoppet, Peter Huston, Theo Johnson-Freyd, Dmitri Nikshych, David Penneys, Julia Plavnik, David Reutter and Matthew Yu, [The Classification of Fusion 2-Categories](https://arxiv.org/abs/2411.05907) (2024)

[Lean reader](../../papers/P20241108_DecoppetEtAl_ClassificationOfFusion2Categories/Main.lean)

**Classification with both centres marked.** Over an algebraically closed field of characteristic zero, [the comparison](../../CatLib/TwoCategory/Structural/Classification.lean) identifies the nerve of marked multifusion 2-categories over each faithful dominant symmetric tensor functor π with a homotopy pullback of maps of superspaces. The two maps are postcomposition with the Witt-class map and restriction along Spec π. One pair of Kan models works for every π. The class map is unique up to homotopy on these models.

[Unit loops](../../CatLib/TwoCategory/Structural/CentralLoops.lean) use the original Gray braiding. A loop is transparent exactly when it is a retract of a central loop evaluated at the unit. [A marking](../../CatLib/TwoCategory/Structural/CenterDiagram.lean) gives two equivalences and their compatible square. Restriction of super fibre functors is essentially surjective and faithful. For a fusion input, faithfulness reflects scalar endomorphisms of the unit at both ends of π.

The [source proof](../../CatLib/TwoCategory/Classification/Theorems.lean) uses semistrict Gray models. For the space comparison, the field, objects, 1-cells and 2-cells are in universe u. The two marked symmetric categories have objects in u+1 and morphisms in u. The result concerns the space with specified markings and compatible equivalences.

**Rank and formal deformations.** See [Definition 4.11 and Corollaries 4.12–4.13](https://arxiv.org/pdf/2411.05907#page=46). The [rank proof](../../CatLib/TwoCategory/Structural/Rigidity/Rank.lean) computes the component count times the rank of the unit loop category in the graded bicategory. For scalar pointed presentations this is the group order. [Finite torsion representatives](../../CatLib/TwoCategory/Structural/Rigidity/Torsion.lean) and transport of group laws to finite label sets give finitely many equivalence classes up to any rank bound over an algebraically closed field.

[Formal rigidity](../../CatLib/TwoCategory/Structural/Rigidity/Formal.lean) constructs an identity-degree equivalence reducing to the identity on the closed fibre, for any characteristic-zero field. [Specialization](../../CatLib/TwoCategory/Structural/Rigidity/Specialization.lean) preserves marked classes. Reduction gives a group isomorphism on symmetries preserving degree automorphisms. These vary the scalar pentagonator and its comparisons with the lower operations fixed. The separate statements on formal deformations and rank bounds here remain restricted to the pointed models.
