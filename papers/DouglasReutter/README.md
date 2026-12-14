# Douglas–Reutter in CatLib

[Paper](https://arxiv.org/abs/1812.11933) · [Lean reader](../DouglasReutter.lean) · [Standalone client](../../Tests/DouglasReutter.lean) · [State-sum guide](../../CatLib/TwoCategory/StateSum.md)

The library computes the normalized categorical sum on fixed ordered incidence data. It proves triangle isomorphism invariance at fixed edges, invertibility of the positive shortside composite and the dimension formulas in Appendix B. **Theorem 3.3.13 remains open.**

Run `lake build papers.DouglasReutter` and `lake env lean Tests/DouglasReutter.lean`. The reader lists declarations in paper order. In Lean, `h ≫ g` means the paper's `g ∘ h`. Objects of hom categories are 1-morphisms and their arrows are 2-morphisms.

## §§1–2 and Appendix A

| Paper | Lean coverage | Scope |
| --- | --- | --- |
| §§1.1–1.2 | [Finite semisimplicity](../../CatLib/TwoCategory/Semisimple.lean), [components](../../CatLib/TwoCategory/Components.lean), [dimension](../../CatLib/TwoCategory/Structural/Dimension/README.md) | Object decompositions are explicit. Simplicity means the identity strand is simple. Nonzero strands compose nontrivially through a simple object. Loop dimensions are constant on linked simple objects. |
| §§1.3–1.4 and Appendix A | [Condensation](../../CatLib/TwoCategory/Condensation.lean), [module finiteness](../../CatLib/TwoCategory/Modules/Finiteness.lean), [reconstruction](../../CatLib/TwoCategory/Reconstruction.lean) | `Comparison.exists_reconstruction` gives the underlying biequivalence in matched universes. The module model still needs general separable splittings for full completeness. The universal extension result A.6.4 is outside these checks. |
| §2.1 | [Gray monoids](../../CatLib/TwoCategory/Gray/Monoid.lean) and [prefusion](../../CatLib/TwoCategory/Prefusion.lean) | The underlying bicategory is strict. `Surface.isPrefusion` obtains object duals from the surface data. The nonvanishing theorem uses the simple unit and finite presemisimplicity. |
| §§2.2–2.3 | [Pivotal calculus](../../CatLib/TwoCategory/StateSum/Pivotal/README.md) and [trace audit](../../CatLib/TwoCategory/Audit/Traces.md) | The chosen ambidextrous adjunctions, fold data and trace laws support the calculations. The full derivation of the circular cut laws from the swallowtail and surface ribbon axioms is open. |

## §§3–4

* [Definitions 3.3.8–12](https://arxiv.org/pdf/1812.11933#page=65). [The two 10j symbols](../../CatLib/TwoCategory/StateSum/TenJ/Symbol.lean) are linear maps on five actual face spaces. [Partition](../../CatLib/TwoCategory/StateSum/TenJ/Partition.lean) contracts them and incorporates all three normalization factors. [Closure](../../CatLib/TwoCategory/StateSum/TenJ/Closure.lean) derives independence of the four cuts from pivotal trace data, allowing the cut to depend on the full state.
* [Lemma 4.1.4](https://arxiv.org/pdf/1812.11933#page=72). [Triangle transport](../../CatLib/TwoCategory/StateSum/TenJ/TransportInvariance.lean) compares the multilinear forms and the network contraction. [`Geometry.partition_change`](../../CatLib/TwoCategory/StateSum/TenJ/Representatives.lean) deduces compatibility on shared faces and equality of the normalized sums for arbitrary isomorphic choices of triangle labels. The edge objects stay fixed.
* [Lemma 4.3.7](https://arxiv.org/pdf/1812.11933#page=90). [Short](../../CatLib/TwoCategory/StateSum/TenJ/Short.lean) constructs the equivalence from the two faces through triangle `024` to all 2-morphisms between the common boundary composites. [ShortInverse](../../CatLib/TwoCategory/StateSum/TenJ/ShortInverse.lean) computes its inverse using a dimension-weighted trace copairing after bending. [PentagonMaps](../../CatLib/TwoCategory/StateSum/TenJ/PentagonMaps.lean) constructs the positive longside map, uniquely expands it on the short path and recovers the two original oriented evaluations.
* To finish the paper's formula for the inverse, transport the original face trace pairings across the bends of Figure 13 and identify the result with the transpose of the negative composite. For Lemma 4.3.8 the remaining step is to implement both stages of the longside diagram and identify their weighted transpose using B.7. The section proved in [Resolution](../../CatLib/TwoCategory/StateSum/TenJ/Resolution.lean) is for composition in a hom category.

For [Theorem 3.3.13](https://arxiv.org/pdf/1812.11933#page=68), remaining work includes edge equivalences, ordering, general bistellar identities and the passage from combinatorial moves to oriented singular PL manifolds. The separate finite-group move theorems have a different input type.

## Appendix B

Let `d(X) = dim(𝟙 X) * loopDim(X) * n(X)`, where `n(X)` counts simple classes in the component. [Edge.denominator](../../CatLib/TwoCategory/StateSum/Pivotal/DimensionPivotal.lean) is nonzero and its inverse is the edge weight used in the state sum.

| Result | Lean declaration | Key step |
| --- | --- | --- |
| [B.1](https://arxiv.org/pdf/1812.11933#page=105) | [`Surface.dim_comp`](../../CatLib/TwoCategory/StateSum/Pivotal/Horizontal.lean) | Cut at the simple intermediate object and divide by its nonzero sphere dimension. |
| B.2 | [`Surface.dim_additive`](../../CatLib/TwoCategory/StateSum/Pivotal/Additive.lean) | Compute the identity trace from the multiplicities in the hom category. |
| [B.3–4](https://arxiv.org/pdf/1812.11933#page=106) | [`Circular.precomposition`, `Circular.incoming`](../../CatLib/TwoCategory/StateSum/Pivotal/Dimension.lean) | Sum over linked simples, cancel the component count and resolve arbitrary targets. |
| [B.5](https://arxiv.org/pdf/1812.11933#page=107) | [`InvolutiveFolds.fusion`](../../CatLib/TwoCategory/StateSum/Pivotal/DimensionFusion.lean) | Bend one tensor input. The pivotal version uses the C7 convention for double duals and opposite evaluation folds. The undivided identity also works for arbitrary targets. |
| B.6 | [`PivotalTraceData.factor_dimension`](../../CatLib/TwoCategory/StateSum/TenJ/Factorization.lean) | Move the outgoing strand to its adjoint. Apply B.2 and B.3 to the resulting sums. |
| [B.7](https://arxiv.org/pdf/1812.11933#page=108) | [`PivotalTraceData.total_factorization`](../../CatLib/TwoCategory/StateSum/TenJ/Factorization.lean) | Test the weighted sum of dual basis composites against any endomorphism. The ordinary trace of postcomposition and B.6 identify this pairing with the original trace. Nondegeneracy recovers the identity. |

B.3–4 and B.6–7 already follow from the circular trace laws under the stated prefusion hypotheses. B.5 additionally uses nesting, equality of surface evaluations and the opposite-fold convention. The [pivotal statements](../../CatLib/TwoCategory/StateSum/Pivotal/DimensionPivotal.lean) obtain equality of surface evaluations from the [automatic sphericality theorem](../../CatLib/TwoCategory/StateSum/Pivotal/Automatic.lean).
