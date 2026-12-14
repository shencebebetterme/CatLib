# The categorical 10j symbol and normalized state sum

Import `CatLib.TwoCategory.StateSum`. The namespace is `CatLib.TwoCategory.StateSum.TenJ`. [HigherTenJ.lean](../../../../Tests/HigherTenJ.lean) is a standalone Lean client with axiom checks.

The reference is Douglas–Reutter, [*Fusion 2-categories and a state-sum invariant for 4-manifolds*](https://arxiv.org/abs/1812.11933). The local construction uses [§3.3, Definitions 3.3.6–10 and Figure 1](https://arxiv.org/pdf/1812.11933#page=64). The normalization follows [Definitions 3.3.11–12](https://arxiv.org/pdf/1812.11933#page=68).

## Evaluating a finite diagram

For `K : Geometry T ι σ`, use `K.partition k S h`. Here `G` is a Gray monoid on a strict bicategory `B`, `S : Surface G` specifies planar adjunctions and compatible duality data, and `h : Gray.TensorLinear k G`. The normalized sum uses [finite presemisimplicity](../../Prefusion.lean) of `B`, simplicity of the tensor unit, and an algebraically closed field `k` of characteristic zero. Each object has a simple decomposition. The sum requires neither arbitrary finite sums of objects nor splittings of condensation monads. Given `p : Gray.IsPrefusion k G`, install `letI := p.finite` and `letI := p.simple` and use `K.partition k S p.linear`. The converse [`S.isPrefusion h`](Partition.lean) obtains the object duals from `S`.

The front-closure expression is defined before imposing `S.Spherical`. The theorem `Geometry.partition_expansion` uses that extra condition to allow a different choice of front or back **source** closure at every 4-simplex for each colouring. To change both the cut and the side, use [`Geometry.partition_four_closures`](Closure.lean). It assumes all four traces agree on the identity 2-cells of simple 1-morphisms. That expansion uses dual bases for the front pairing. [Back](Back.lean) constructs both canonical tensors and proves the mixed contraction formula. [RibbonPartition](RibbonPartition.lean) permits either pairing independently at every tetrahedron, either trace at every 4-simplex, and arbitrary cuts of the dimension factors. `Surface.fourClosures_iff_spherical_and_cut` separates the two comparisons. Given [`S.PivotalTraceData`](../Pivotal/Automatic.lean), `Geometry.partition_pivotal` derives the trace tests and permits the cut to depend on the complete state, including its basis indices.

A finite incidence array supplies the following data.

* `E` indexes edges. For each triple `(a,b,c)`, `T (a,b,c)` indexes the oriented triangles with short edges `a,b` and long edge `c`. Distinct triangles may have identical boundary data.
* `ι` indexes tetrahedra. Each `Wall T` identifies six edges and its four oriented triangles.
* `σ` indexes 4-simplices. Each `Top T` identifies ten edges and ten triangles. The array supplies the orientation of each 4-simplex and a bijection `(Σ _ : σ, Slot) ≃ ι ⊕ ι`. Its compatibility equation checks that the two occurrences of every tetrahedron match on all edges and triangles with opposite boundary signs.
* The number of vertices enters via `K.vertices`. The array does not encode vertex incidences or enforce link conditions for a manifold.

The sum enumerates `Coloring G T`. Its first coordinate assigns one `Edge B` to every edge, using the quotient of simple objects by adjoint equivalence. The second coordinate independently chooses one `SimpleClass` of the correct hom category for every triangle. An empty hom colour set excludes that edge assignment automatically. The resulting `K.network G x f` uses the chosen representatives.

Each term is the scalar contraction of the network multiplied by three kinds of factors.

| Cell | Contribution |
|---|---|
| Vertex | `(dimension k B)⁻¹` |
| Edge of colour `X` | `(sphere(X) * loopDim(X) * count(X))⁻¹` |
| Triangle of colour `f` | `tr f (𝟙 f)` |

Here `sphere(X)` is the surface trace on the identity 1-cell of the chosen object, `loopDim` is the categorical global dimension of its fusion category of loops, and `count` is the number of inequivalent simple objects in its connected component. The ambient `dimension` sums inverse loop dimensions once per component.

* `Edge.weighted_spheres` proves that summing the sphere times its edge weight gives exactly `dimension k B`. The fibre cardinality cancels the component multiplicity.
* `Geometry.weight_ne_zero` and `Geometry.term_eq_zero_iff` show that a summand vanishes exactly when its contracted amplitude vanishes.
* `Geometry.partition_factor` evaluates the triangle extensions of each edge assignment first. `Geometry.partition_expansion` is the full sum in arbitrary local bases over the 2-skeleton colours and tetrahedron indices.
* `Geometry.partition_unit_dimensions` specializes to rank-one loop categories at simple objects and unit dimensions of simple strands. The normalization then reduces to the inverse number of edge colours raised to the number of vertices.

## How the scalar contraction works

For `q : Tetra G`, `q.left` and `q.right` are the two three-edge composites. The space `q.Pos` consists of 2-cells from left to right and `q.Neg` reverses them. The local diagram exists for arbitrary triangle labels and arbitrary face vectors. The symbols are genuine linear maps on the following ordered tensor products.

| Orientation | Five factors in traversal order |
|---|---|
| Positive | `0123⁺ 0134⁺ 1234⁺ 0124⁻ 0234⁻` |
| Negative | `0234⁺ 0124⁺ 1234⁻ 0134⁻ 0123⁻` |

`Simplex.exchange` uses the Gray interchanger for the disjoint contractions of `012` and `234`. The functors in `Arc` tensor the outer faces and whisker their 2-cells. `Simplex.zPos_apply` and `Simplex.zNeg_apply` evaluate the resulting endomorphisms by a cyclic trace. For invertible inputs, orientation reversal with inverted coupons gives the inverse endomorphism. For a Gray algebra acting on a left module, `module_circuit` identifies these pastings with the two sides of its module pentagon. Thus both symbols evaluate to the same identity trace by `module_zPos` and `module_zNeg`.

`CyclicTrace.perfect` converts vanishing trace radicals into perfect pairings. `resolve_cup` and `resolve_flip_cup` prove the two triangle identities. `CyclicTrace.copairing_congr` handles changes of endpoints by isomorphisms. The front surface trace supplies the perfect pairing in `Tetra.perfect` by bending the input to the tensor unit. No separate numerical pairing is supplied by the caller.

`Network.state` uses the duality of finite dependent tensor products to construct the canonical state. `productCup_eq_sum` identifies it with the expansion in any product of local bases and their trace duals. `Network.reorder` sends its factors to the signed boundary occurrences. `Network.action_apply` proves that the action on decomposable vectors is exactly the product of local 10j symbols. `Network.amplitude_eq_sum` gives its scalar evaluation after gluing.

## Changes of labels and pentagon maps

For [Lemma 4.1.4](https://arxiv.org/pdf/1812.11933#page=72), keep the edges fixed. [TransportInvariance](TransportInvariance.lean) takes isomorphisms of the triangles with matching choices on glued faces. `Simplex.Change.form_invariance` compares the oriented multilinear forms. `Network.Change.action_comp_boundary` compares their actions on the full tensor product, and `Network.Change.frontValue` compares the contracted numbers. The [five arc comparisons](TransportLift.lean) are proved from the Gray laws.

For an incidence array, [`Geometry.change`](Representatives.lean) proves the matching condition from a single assignment of isomorphisms to triangles. `Geometry.partition_change` evaluates the weights and contraction using new triangle representatives for every colouring and proves equality with the original normalized sum.

For [Lemma 4.3.7](https://arxiv.org/pdf/1812.11933#page=90), fix the external labels. [Short](Short.lean) gives a linear equivalence from the sum of the two-face channels through triangle `024` to the common boundary space. Its proof uses [reassociation](ShortGeometry.lean), the [mate of interchange](ExchangeMate.lean) and [composition through simples](ShortSquare.lean). [ShortInverse](ShortInverse.lean) computes the inverse by bending, inserting the trace copairing weighted by each simple strand dimension and undoing the bends.

[PentagonMaps](PentagonMaps.lean) sums three-face composites over the edge `13` and triangles `013, 123, 134`. The unique expansion on the short path has the same sewn boundary. Theorems `reassociate_zPos` and `shortSide_zNeg` connect these maps to the original 10j symbols. The dimension-weighted inverse in bent coordinates still needs comparison with the transpose of the negative shortside map for the original face pairings.

For arbitrary channels, [Sewing](Sewing.lean) proves trace adjointness of cutting and composition. [Resolution](Resolution.lean) uses the weights of the normalized sum to give a right inverse when a strand factors through two simple strands and a simple region. Identifying this operation inside the full longside diagram of Lemma 4.3.8 remains open.

## Examples and limits

`partition_empty` computes one. `Double.complex` gives the two orientations of a 4-simplex with five vertices, ten edges, ten triangles and five tetrahedra. `Simplex.double_apply` computes the two traced factors with the correct placements of dual vectors. `Top.double_network` and `Double.partition_eq` connect that example to the normalized sum.

The categorical results use a fixed ordered incidence array with chosen edge objects and duality data. The hypotheses that make an array a triangulated manifold, independence of the edge choices, general bistellar relations and PL invariance in Theorem 3.3.13 remain open. The separate pointed development treats cocycles and changes of triangulation in that setting.

## Local dependencies

```text
Basic → Arc → Pentagon
Pentagon, Duality → Symbol → Face
Duality → Product
Face, Product → Global → Double → Geometry
Symbol → Module
Global, Pivotal.Front → Front
Front, Module, Pivotal.Surface → Spherical
Spherical, Structural.Dimension.Presemisimple → Colors
Colors, Geometry → Partition → Expansion
Partition, Structural.Dimension.Bounds, Local.TrivialComponent → RankOne
Expansion, Pivotal.Automatic → Closure
Expansion, RankOne → Examples
Transport → TransportFace → TransportNetwork
TransportStrand → TransportLift → TransportInvariance
TransportInvariance, Partition, Pivotal.DimensionPairing → Representatives
Bubble → Sewing, Factor
Sewing, Factor, Pivotal.Dimension → Resolution
Resolution, Pivotal.DimensionPivotal → Factorization
ShortGeometry, ExchangeMate, ShortSquare → Short
Short, Resolution → ShortInverse
Short, Colors → PentagonMaps
```
