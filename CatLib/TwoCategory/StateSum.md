# Phase 10 · Four-dimensional state sums

[Import](StateSum.lean) · [Proof guide for papers 109–113](../../docs/papers/StateSum.md) · [Examples and axiom checks](../../Tests/InfluentialStateSum.lean)

The [Douglas–Reutter reader](../../papers/P2018_Douglas_Reutter_Fusion2CategoriesAndStateSums/README.md) tracks the proofs by paper section, including the shortside pentagon composite and Appendix B.

The main reference is Douglas and Reutter, [*Fusion 2-categories and a state-sum invariant for 4-manifolds*](https://arxiv.org/abs/1812.11933). Use `import CatLib.TwoCategory.StateSum` and open `CatLib.TwoCategory.StateSum`.

| Input | Lean expression | What is proved |
|---|---|---|
| Oriented singular combinatorial four-manifold | `h.stateSum S hS hT o` | Invariance under oriented PL homeomorphisms, changes of representatives and dual bases |
| Finite oriented incidence array `K` | `K.partition k S lin` | Normalized categorical 10j contraction and expansion in any local bases |
| Ordered closed simplex list `X : Presentation` | `Incidence.evaluate k S lin X` | Construction of the array, including shared labels, tetrahedron matching and vertex count |
| Finite group, fourth cohomology class `a` and ordered presentation class `x` | `Presentation.ofClass G k a x` | Independence of the cocycle representative and of renaming, compatible adjacent swaps, simplex permutations and bistellar moves |
| Region `C`, pointed model `M`, incoming and outgoing edge lists `p,q` | `Transfer.relative M C p q` | Composition by matrix multiplication and move invariance away from the observed edges |

## From diagrams to a number

```mermaid
flowchart TD
  A[Ambidextrous adjunctions] --> P[Cyclic trace]
  D[Object duals and bending] --> P
  P --> T[Perfect tetrahedron pairings]
  I[Gray interchanger] --> J[Two oriented 10j maps]
  T --> N[Canonical tensor contraction]
  J --> N
  X[Closed oriented simplex list] --> K[Incidence array]
  K --> N
  N --> Z[Normalized sum]
  B[Component and loop dimensions] --> Z
  X --> F[Pointed flat fields]
  H[Pentagon modification] --> F
  F --> Q[Pointed invariant on move classes]
  F --> R[Boundary states and transfer matrices]
  U[Unitary phase model] --> R
```

In the [pivotal calculus](StateSum/Pivotal/README.md), a planar structure chooses two adjunctions with coincident mates. This gives cup sliding and cyclicity. Bending an object to the unit gives a scalar trace with zero pairing radical. The four closures agree if they agree on the identity coupons of simple strands. Cutting through a simple object introduces its sphere dimension. [Proposition 2.2.9](StateSum/Pivotal/SurfaceRibbon.lean) derives cut independence from the open ribbon comparison with coherent object mates and the indicated fold data. [Remark 2.2.12](StateSum/Pivotal/RibbonConverse.lean) recovers the open equation from the back traces. The bridge from raw swallowtail pastings to these coherence hypotheses remains open.

The [categorical 10j construction](StateSum/TenJ/README.md) works over an algebraically closed field of characteristic zero for the normalized sum. It uses a finite **presemisimple** strict bicategory, a Gray monoid with simple unit, a compatible surface structure and linear tensoring. The five factors of a positive simplex have signs `+++--` in pentagon traversal order. Negative simplices traverse the opposite circuit. The trace pairings supply the copairings inserted at tetrahedra.

`Surface.Spherical` permits front and back **source** closures independently. To change the cut to the target as well, [`Geometry.partition_four_closures`](StateSum/TenJ/Closure.lean) tests all four evaluations on identities of simple 1-cells. Given `Surface.PivotalTraceData`, `Geometry.partition_pivotal` derives those equalities and permits a separate cut for every complete state and simplex. The [audit](Audit/Traces.md) distinguishes these trace laws from the full pivotal axioms.

For each skeletal edge and triangle colouring, multiply the contracted network by

$$
D^{-n_0}\prod_{e}
\frac{1}{d(X_e)\,\dim(\operatorname{End}(X_e))\,n(X_e)}
\prod_t d(f_t).
$$

Here $D$ is the [global 2-category dimension](Structural/Dimension/README.md), $n_0$ counts vertices, and $n(X_e)$ counts inequivalent simple objects in the component of the edge colour. The two occurrences of $d$ denote the sphere and strand traces. The proof of `Geometry.weight_ne_zero` separates a vanishing contraction from the normalization.

### Building the incidences

A `Presentation` supplies a finite vertex pool and a list of signed maps from `Fin 5`. Its closure proof pairs the positive and negative ordered tetrahedra with multiplicities. The [labels](StateSum/Incidence/Labels.lean) identify equal ordered edges and triangles, and the [pairing](StateSum/Pointed/Pairing.lean) counts all occurrences separately. [Realization](StateSum/Incidence/Realization.lean) proves that matching tuples give equal incidences on all six edges and four triangles. When each tuple occurs at most once with positive sign the matching is unique. On singular inputs with repeated tuples it uses classical choice. The standard sphere has six active vertices, six 4-simplices and fifteen paired tetrahedra.

### Relating presentations to simplicial complexes

[Complex](StateSum/Incidence/Complex.lean) takes the downward closure of the vertex tuples in Mathlib’s `PreAbstractSimplicialComplex`. Its edges coincide with those used by flat colourings. For a finite linearly ordered vertex set, a strictly increasing tuple is a top cell exactly when its five vertices form a face. A `Triangulation K` specifies distinct top cells, with each incident tetrahedron appearing once at each sign. These hypotheses imply closure and uniqueness of the 10j pairing. They impose no manifold condition on links. Ordered lists giving the same orientation of the same complex define the same pointed presentation class.

[Standard](StateSum/Incidence/Standard.lean) verifies strict order and distinctness on the six facets and on the fifteen tetrahedra of each sign. [Sphere](StateSum/Incidence/Sphere.lean) proves that the complex generated by these facets is the boundary of the abstract simplex on six vertices. The [simplicial client](../../Tests/HigherTriangulation.lean) characterizes its faces by their cardinalities and computes the value for any compatible enumeration and any twist on the order-six permutation group.

## The finite-group calculation

In the scalar pointed case a triangle has a label precisely when its edges satisfy $g_{ij}g_{jk}=g_{ik}$. Evaluate the pentagonator on four consecutive edges and invert it on a negatively oriented simplex. [Fields](StateSum/Pointed/Fields.lean) and [normalization](StateSum/Pointed/Normalization.lean) give

$$
Z_{G,\pi}(C)=|G|^{-|V_{\rm active}|}
\sum_{g\ \rm flat}\ \prod_{c\in C}
\pi(g_{01},g_{12},g_{23},g_{34})^{\epsilon_c}.
$$

The factors are closed surface coupons by [`Skeleton.Z_eq_network`](StateSum/Pivotal/Amplitude.lean). The finite group can be nonabelian. The quotient construction takes a characteristic-zero field and a class in $H^4(G,k^\times)$ with trivial action.

1. [Local replacement](StateSum/Pointed/Surgery.lean) fixes the exterior and expands a proper nonempty subset of the six facets to a common full boundary. For 1–5 a freely summed coordinate of the unused vertex becomes its new edge transport. For 2–4 flatness determines the missing edge. For 3–3 all edges are present.
2. [Pachner invariance](StateSum/Pointed/Pachner.lean) uses the five-object coherence equation on that boundary. The bijection preserves every exterior edge. [Signed boundary counts](StateSum/Pointed/Cycles.lean) show that closedness survives each step.
3. [Stokes](StateSum/Pointed/Stokes.lean) cancels coboundaries on closed inputs. The [adjacent swap](StateSum/Pointed/Order.lean) has its own tetrahedral correction. [Swapping twice](StateSum/Pointed/Swap.lean) and [renaming](StateSum/Pointed/Relabel.lean) preserve the closed input. These results define the [quotient invariant](StateSum/Pointed/Invariant.lean).
4. [Gauge fixing on the sphere](StateSum/Pointed/Sphere.lean) leaves five freely chosen transports. The product of the six weights is one, giving $Z(S^4)=|G|^{-1}$. [Examples](StateSum/Pointed/Examples.lean) evaluate the quotient function for every twist and prove invariance under a monoidal biequivalence of the scalar skeletons.

## Boundary states, defects and symmetry

* [Wavefunctions](StateSum/Pointed/Boundary.lean) sum over flat extensions. [Sewing](StateSum/Pointed/Gluing.lean) identifies a field on a union with a matching pair. [Transfer matrices](StateSum/Pointed/Transfer.lean) omit the incoming gauge volume so the shared vertices are counted exactly once. For empty boundaries the sole entry is $Z$.
* [Changing vertex frames](StateSum/Pointed/Vertex.lean) contributes the transgression prism on the boundary. After cancelling internal tetrahedra, [the gauge projector](StateSum/Pointed/Gauss.lean) acts on all functions of the exposed edges. It kills fields without a flat extension. When a signed cut includes cancelling slots outside the chain, `Gauss.ordinary_iff` requires those slots to be labelled by 1 for an ordinary extension. For cuts supported on actual edges, `Gauss.admits_iff_ordinary` makes the two tests equivalent. Its range is exactly the supported states satisfying the twisted Gauss law. The boundary wavefunction belongs to this range. A nontrivial stabilizer phase forces its coefficient to vanish.
* A [folded wall](StateSum/Pointed/Defect.lean) chooses a subgroup of $G\times H$. A wall cochain exists precisely when the two restricted fourth cohomology classes agree. Its boundary action cancels the ratio of the bulk actions on fields reduced through that subgroup. The single-group formula uses a trivialization of the restricted twist.
* The [unitary theory](StateSum/Unitary/README.md) includes dagger pseudofunctors, C*-norm inequalities, unitary braided loops, and reduction of finite-group complex twists to phases. For compatible fillings with independent interiors, [reflection and gluing](StateSum/Unitary/Sewing.lean) express the partition matrix as a Gram matrix and bound its rank by the number of boundary assignments.

## Scope of the invariant

[Theorem 3.3.13](StateSum/Invariant.lean) compares arbitrary skeletons along oriented bistellar chains and PL homeomorphisms. Its input consists of a [prefusion Gray monoid](Prefusion.lean) and spherical pivotal data for its [tensor actions](Gray/TensorActions.lean). The [open mate and ribbon laws](StateSum/Pivotal/RibbonSpherical.lean) suffice to prove sphericality.

The triangulation formula and the 10j contraction use the same [component dimension](Structural/Dimension/Basic.lean). When all four closures agree, `Gray.IsPrefusion.simpleDim_eq_denominator` identifies their edge factors on each simple representative. Comparing the full contractions and relating them to the finite-group formula remain open.

The ordered presentation quotient does not impose manifold link conditions or identify move equivalence with PL homeomorphism. A proof using arbitrary PL manifolds would need this comparison. The boundary operators and their sewing laws supply part of a finite-group symmetry theory. Constructing a higher bordism functor with units, duals and coherent defect composition remains open.
