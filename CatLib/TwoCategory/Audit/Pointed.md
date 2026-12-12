# Pointed higher categories and the finite-group state sum

The two inputs are separate. Phase 8 constructs a scalar skeleton with a
pentagonator and a bicategory of graded linear categories with untwisted
convolution. Phase 10 evaluates the scalar data directly. Its gauge group
is an **ordinary finite group**. The following symbols are relative to
`CatLib.TwoCategory`, with `Pointed.Pentagon` abbreviated to `Pentagon`.
In the state-sum sections the ambient namespace is `StateSum`.

## Phase 8

### Multiplication, pentagon and equivalence

* [GradedTwoVect](../Pointed/Graded/README.md) has a finite semisimple
  category in each degree, degreewise linear functors and natural
  transformations. For a finite group over an algebraically closed field,
  [rank_convolution](../Pointed/Graded/Convolution.lean) computes
  `rank (convolution X Y) h = ∑ g, rank X g * rank Y (g⁻¹ * h)`.
  This order matters for noncommuting degrees. The summands are Deligne
  products. [simple_iff_invertible](../Pointed/Graded/Rules.lean) asks for
  an equivalence from `convolution X Z` to `delta k 1` for some `Z`.
  [finiteSemisimple_iff](../Pointed/Graded/Condensation.lean) for a nonempty
  finite grading reduces condensation completeness to the ungraded case.
  Coherence of the full twisted convolution remains open. Compare
  [Décoppet, Example 1.3.5](https://arxiv.org/pdf/2208.08722#page=9).
* [Pentagon.Vertex G A](../Pointed/Pentagon/Skeleton.lean) has a single
  1-cell between equal labels, no 1-cell between different labels, and
  2-automorphisms in the abelian group `A` with trivial degree action.
  [Pentagon.Model](../Pointed/Pentagon/Coherence.lean) uses a modification
  `short G A ≅ long G A`. The scalar of its forward component is `π(a,b,c,d)`.
  The two pastings on five labels reduce by `coherent_iff` to
  `π(b,c,d,e) π(a,bc,d,e) π(a,b,c,de) = π(ab,c,d,e) π(a,b,cd,e) π(a,b,c,d)`.
  All four unit slots give 1 by `unital_iff`. This matches the homogeneous
  input of [Décoppet and Yu, p. 9](https://arxiv.org/pdf/2306.08117#page=9).
* [Pentagon.classification](../Pointed/Pentagon/Classification.lean)
  characterizes **existence** of a scalar-preserving monoidal
  biequivalence of these models by a group isomorphism `f` satisfying
  `[π] = f* [ρ]`. An actual lift uses `π = f*ρ · δj` with
  [fourCoboundary](../../GroupTheory/FourCocycle.lean)
  `δj(a,b,c,d) = j(b,c,d) j(a,bc,d) j(a,b,c) / (j(ab,c,d) j(a,b,cd))`.
  The group isomorphism alone does not specify a lift.
  [liftClasses](../Pointed/Pentagon/Fibres.lean) identifies choices
  modulo changes with `H³(G,A)` after one lift is fixed. With degrees fixed,
  `gaugeClasses` identifies model classes with ordinary `H⁴(G,A)`.
  [Décoppet and Yu, Proposition 3.4.1](https://arxiv.org/pdf/2306.08117#page=23)
  further relates Morita equivalence of completed fusion 2-categories to
  that cohomological criterion. The skeleton calculation does not give
  this implication.

### Actions and centralizers

[WeakAction](../Pointed/Rep/Basic.lean) includes actions of skeletal
2-groups with nontrivial coefficient action. Its delooping uses the
monoidal opposite for the left-action convention. The
[intertwiner comparison](../Pointed/Rep/Recover.lean) compares hom
categories including modifications. Essential surjectivity onto arbitrary
actions is a separate issue. See [Elgueta, Definition 4.1](https://arxiv.org/pdf/math/0408120#page=20).

`Pointed.Rep hω` uses left modules over the category of graded spaces with
associator `ω`. For a finite group over an algebraically closed field of
characteristic zero, [Rep.exists_induction](../Pointed/Rep/Induction.lean)
recovers a subgroup and multiplication from a simple module category and
a chosen simple object. [IsSubgroupAlgebraCochain](../../GroupTheory/SubgroupAlgebraCochain.lean)
says `ψ(a,b) ψ(ab,c) = ω(a,b,c) ψ(b,c) ψ(a,bc)`, so the bar differential
starting with `ψ(b,c)` gives `δψ = (ω|H)⁻¹`. Compare the convention in
[Ostrik, Example 2.1](https://arxiv.org/pdf/math/0202130#page=2).
[Rep.conjugate_morita_iff](../Pointed/Rep/Morita.lean) quantifies over a
choice of multiplication on the second subgroup. Conjugacy alone does
not test two prescribed multiplications. `Rep.reconstruction` requires
condensation completeness of `Rep hω`.

[Pointed.transgress_apply](../Pointed/Transgression.lean) at `x,y,z ∈ C_G(g)`
gives `τgπ(x,y,z) = π(g,x,y,z) π(x,y,g,z) / (π(x,g,y,z) π(x,y,z,g))`.
Before restriction the conjugation is `x⁻¹gx`. The signs agree with
[Kong, Tian and Zhou, §3.1.2 and Theorem 3.3](https://arxiv.org/pdf/1905.04644#page=14).
For comparison, [Wang, Li, Hu and Wan, equation (A.2)](https://arxiv.org/pdf/1807.11083#page=18)
start with insertion sign `(−1)^(n−1)` on an `n`-cochain.
For `n = 4` their slant is the inverse of `Pointed.loop`. For
`n = 3` it agrees with [doubleTheta](../../GroupTheory/AssociatorTransgression.lean).

The blocks of Kong, Tian and Zhou are **right** module categories.
[Pointed.HigherDouble](../Pointed/Double.lean) takes the product of
**left** module bicategories, once per conjugacy class, using the same
insertion formula. The comparison between sides, identification with a
completed center and braided fusion between blocks remain open.
`line_equivalence` concerns the ordinary braided center at a **single**
flux for normalized `π` and a finite centralizer. Over ℂ,
[FluxAlgebra.loopsVec](../Pointed/LinearAlgebra.lean) identifies the
regular local loops with finite-dimensional vector spaces.
`FluxAlgebra.biequivalence_iff` still requires connectedness of the local
module bicategory for the conclusion that it is biequivalent to 2Vect.

## Phase 10

### Gauge fields, orientation and normalization

[Douglas and Reutter, §§3.3–3.4.2](https://arxiv.org/pdf/1812.11933#page=68)
treat finite 2-groups in §3.4.2. Here the second homotopy group is
trivial. There is no independent face field. In the ordinary-group case
the simple object and triangle dimensions, the endomorphism fusion
dimensions and the component sizes in Definition 3.3.12 all contribute
1. The total dimension is the group order. The result agrees with the
four-dimensional instance of [Wan, Wang and He, equation (116)](https://arxiv.org/pdf/1409.3216#page=23).

| Check | Lean formulation and finding |
| --- | --- |
| Flatness | [Fields](../StateSum/Pointed/Fields.lean) uses every ordered triple in each cell, including repeats. `gᵢⱼ gⱼₖ = gᵢₖ` forces unit diagonals and inverse labels on active edges. `triangle` is the 1-cell exhibiting the required degree equality. |
| Sign | `weight` takes `π(g₀₁,g₁₂,g₂₃,g₃₄)` for `pos = true` and its inverse otherwise. [boundary_weight](../StateSum/Pointed/Pachner.lean) makes the alternating product around a 5-simplex equal 1. Complex conjugation agrees with inversion only for unitary scalar values. |
| Gauge volume | `Z` uses `#G ^ (−#V)` times the sum over `Color C G`. [separate](../StateSum/Pointed/Normalization.lean) identifies these colorings with `Ordinary C G × (Spare C → G)`. Each unused vertex contributes a free diagonal label. In characteristic zero `normalization` cancels these factors, leaving one inverse group order per active vertex. If the characteristic divides the group order, Lean's totalized inverse of zero cannot be interpreted as division by the gauge volume. |
| Sphere | [Sphere.fields and Sphere.value](../StateSum/Pointed/Sphere.lean) give five independent transports on six vertices and `Z M sphere = (#G)⁻¹` for the boundary of a 5-simplex. This calculation checks the power of the normalization. |
| Moves | [Patch](../StateSum/Pointed/Surgery.lean) requires a nonempty proper facet set, a common root and agreement with the exterior on shared edges. `Bistellar.move` also requires six distinct vertices. [Bistellar.closed_iff](../StateSum/Pointed/Cycles.lean) and [Order.closed_reorder_iff](../StateSum/Pointed/Swap.lean) preserve signed tetrahedral cancellation. The latter assumes `Order.Adjacent` on all incident cells. |

[Presentation.partition](../StateSum/Pointed/Invariant.lean) descends to the
quotient generated by bistellar equivalence, injective relabeling and
compatible adjacent transpositions. `Presentation.ofClass_apply` identifies
its dependence on a fourth cohomology class. [Z_biequivalence](../StateSum/Pointed/Examples.lean)
allows a change of group by a scalar-skeleton biequivalence on closed inputs.
[Closed](../StateSum/Pointed/Stokes.lean)
is equality of signed face lists up to permutation, with multiplicity.
This allows chains with no manifold link conditions. Identifying this
quotient with PL homeomorphism types, or proving
[Douglas–Reutter Theorem 3.3.13](https://arxiv.org/pdf/1812.11933#page=68)
for a general spherical prefusion 2-category, goes beyond this result.

### Boundaries and defects

* [vertex_stokes](../StateSum/Pointed/Vertex.lean) changes a field by
  `g(x,y) ↦ s(x)⁻¹ g(x,y) s(y)` on edges. This differs from
  [gauge_stokes](../StateSum/Pointed/Stokes.lean), which changes
  the pentagonator by a cochain. Both boundary factors cancel on closed
  chains.
* [Wang, Li, Hu and Wan, equation (3.11)](https://arxiv.org/pdf/1807.11083#page=12)
  require `π|S · δα = 1`. [Pentagon.Trivialization](../Pointed/Pentagon/Subgroup.lean)
  uses `δj = π|S`, hence **`α = j⁻¹`**.
  [subgroup_cancellation and wall_cancellation](../StateSum/Pointed/Defect.lean)
  apply the inverse boundary product. The wall equation uses the ratio of
  the two twists restricted to a subgroup of the product. These identities
  are pointwise on flat subgroup fields. The weighted wall kernel by itself
  carries no idempotence claim. [Pointed.Boundary.associative](../Pointed/Boundary.lean)
  gives a separate reduction of the same trivialization to a multiplication
  cochain on `S ∩ C_G(g)` for `g ∈ S`.
* [Gauss.Cut](../StateSum/Pointed/Gauss.lean) fixes the signed difference
  of the two tetrahedron lists. Identical extra terms on both sides can
  introduce slots outside the chain. `Gauss.Admits` only asks for a
  `Flat` extension. The new `Gauss.ordinary_iff` proves that an ordinary
  coloring exists precisely when there is a flat extension and all
  off-chain observations equal 1. The [empty-chain counterexample](../../../Tests/AcademicStatements.lean)
  uses one tetrahedron with both signs. Every nonidentity constant label
  passes the flatness test and fails the ordinary test.
  `Gauss.admits_iff_ordinary` removes the
  second check for supported slots. `Gauss.mem_range` characterizes the
  idempotent's image by support on `Admits` and twisted covariance.
  This image depends on the chosen filling. The proof does not identify
  it with the ground space of the Hamiltonian in
  [Wan, Wang and He, equation (17)](https://arxiv.org/pdf/1409.3216#page=7).
* [transparent](../StateSum/Pointed/Boundary.lean) contracts unnormalized
  waves by equality of colors on **all common edges**. The gauge-normalized
  transfer matrices in [Transfer.gauge_append](../StateSum/Pointed/Transfer.lean)
  require one factor of the group order per shared vertex.
  `Transfer.relative_append` incorporates this correction at incoming
  vertices and proves ordinary matrix composition for supported exterior
  observations.

### Dagger and reflection positivity

[Chen, Hernández Palomares, Jones and Penneys, Definition 2.2 and Remark 2.5](https://arxiv.org/pdf/2105.12010#page=5)
require an antilinear dagger. [DaggerBicategory](../StateSum/Unitary/Basic.lean)
isolates the involution and coherence laws. Antilinearity enters via
`CStarBicategory` and the local [CStarCategory](../../CategoryTheory/Dagger.lean).
CatLib takes complete norms satisfying submultiplicativity and the
C*-identity as data. The paper gives a spectral formula. The positivity
axiom writes `f ≫ dagger f` as `a ≫ dagger a` for an endomorphism of the
source. [norm_horizontal_le](../StateSum/Unitary/Norm.lean) derives a
product norm bound. [Gray.IsFusion.unitaryBraidedOmega](../StateSum/Unitary/Braided.lean)
requires a strict bicategory, Gray fusion data, local C*-structure and
a dagger tensor pseudofunctor. It yields unitary braided loops.

[Unitary.polar_gauge](../StateSum/Unitary/Pentagon.lean) gives an
identity-degree gauge to a circle-valued model for finite groups.
[Z_line](../StateSum/Unitary/Evaluation.lean) realizes inverse phases as
daggers of scalar 2-cells. [Z_opposite](../StateSum/Unitary/Reflection.lean)
uses closedness for an arbitrary complex twist. The bound `norm_Z_le`
is the normalized count of legal fields, which need not be 1.

[paired_positive](../StateSum/Unitary/Gram.lean) identifies every common
edge, including internal edges. [Boundary.positive_of_fills](../StateSum/Unitary/Sewing.lean)
uses two disjoint copies of the interior vertices. `Fits` requires
all active ordered seam pairs, including diagonals. `Fills` requires a
common signed tetrahedral boundary up to cancellation. The sewn kernel
is the Gram matrix of boundary waves divided once by the gauge volume
of the seam, with each row divided by its own interior gauge volume.
`Boundary.rank_eq` identifies its rank with that of the normalized wave
matrix. `Boundary.rank_le` bounds this by `#G ^ #I` for observation index
set `I`. This gives positive semidefiniteness, allowing null vectors.
No fully extended unitary TQFT is constructed here.
