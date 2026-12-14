# Pivotal and spherical structures on fusion 2-categories

Quan Chen, [Hexagon 2612.01769v1](https://hexagonmath.org/pdf/2612.01769v1).
Import `papers.PivotalFusionTwoCategories` and open `CatLib.Chen`.
The [standalone client](../../Tests/PivotalFusionTwoCategories.lean) applies
the results and prints their axiom dependencies.

## Reading the paper in Lean

| Source | Lean declaration | Scope |
| --- | --- | --- |
| Theorem A, first implication | [`theorem_A_planar`](Bimodules.lean) | A planar pivot on the bimodule bicategory induces a pivot on the fusion category. |
| Theorem A, second implication | [`theorem_A_pivotal`, `theorem_A_presentation`](Bimodules.lean) | A pivotal Gray tensor induces a spherical pivot. The second version works on any biequivalent strict presentation. |
| Theorem A, examples | [`theorem_A_obstruction`, `theorem_A_of_charge`, `no_pivotal_of_no_spherical`](Bimodules.lean) | Conditional on a nonpivotal input, a suitable center, or a category without spherical structure. |
| Lemma 2.1 | [`lemma_2_1`](Automatic.lean) | Nonvanishing of both spheres and trace sphericality of the pivot on loops at a simple object. |
| Corollary 3.1 | [`corollary_3_1`, `obstructions_of_unique_charge`](Completion.lean) | Conditional obstruction for the regular condensation embedding of the center delooping, together with Witt triviality. |
| §4, invariance | [`ratio_linked`](Automatic.lean) | A nonzero 1-cell between simple objects suffices. |
| Lemma 4.1 | [`lemma_4_1`](Automatic.lean) | The two folds have one common nonzero loop scalar. |
| Proposition 4.2 | [`proposition_4_2`](Automatic.lean) | The sphere ratio is a quotient of two totally positive dimensions. |
| Lemma 4.3 | [`lemma_4_3`, `ratio_tensor`](Automatic.lean) | Proportionality on every identity-strand coupon at the product and multiplicativity on simple summands. |
| Theorem B | [`theorem_B`, `theorem_B_trace`](Automatic.lean) | Sphericality and equality of the back and front traces of every 2-endomorphism. |

## The pivotal hypotheses

[Prefusion](../../CatLib/TwoCategory/Prefusion.lean) follows Douglas and
Reutter, [Definitions 1.2.7–8 and 2.1.6](https://arxiv.org/abs/1812.11933).
A Gray monoid has finite semisimple linear hom categories, adjoints,
finite simple decompositions, finitely many equivalence classes of simple
objects, a linear tensor, duals and a simple unit. Theorem B works over an
algebraically closed field of characteristic zero. It uses no splitting of
condensation monads.

CatLib's `Surface` chooses planar adjunctions, their comparisons under
composition and tensoring, two folds and the cusps. For `S : Surface G`,
[`S.PivotalTraceData`](../../CatLib/TwoCategory/StateSum/Pivotal/Automatic.lean)
adds the following laws used in Chen's argument.

* `S.Circular` identifies source and target cuts separately for each
  orientation. This is the input from Douglas–Reutter Proposition 2.2.9
  and Chen (1). [Circular](../../CatLib/TwoCategory/StateSum/Pivotal/Circular.lean)
  proves the nested forms. With coherent object mates and the opposite folds,
  [SurfaceRibbon](../../CatLib/TwoCategory/StateSum/Pivotal/SurfaceRibbon.lean)
  derives circularity from the open twists. The comparison with the raw
  swallowtail and C8 pastings remains separate.
* `S.FoldAdjoints` identifies the adjoint of each evaluation with the
  opposite coevaluation, as in C5.
* `S.Nested` identifies the dual of a tensor product with the reversed
  product of duals and the evaluations with the two nested folds, as in C2–C3.

Each circular identity preserves the orientation of the sphere.
[`Gray.IsPrefusion.spherical`](../../CatLib/TwoCategory/StateSum/Pivotal/Automatic.lean)
proves their equality. `Surface.PivotalTraceData.fourClosures` gives all
four evaluations on arbitrary coupons. The [pointed example](../../CatLib/TwoCategory/StateSum/Pivotal/PointedFolds.lean)
checks the geometric laws on a group skeleton before linear completion.

## Reusing the proofs

* [Restriction](../../CatLib/TensorCategory/Pivotal/Restriction.lean) pulls a pivot
  back along any fully faithful strong monoidal functor. The trace comparisons
  use conjugation by the monoidal unit constraint.
* [Enveloping](../../CatLib/TwoCategory/Modules/Enveloping.lean) uses the standard
  presentation `BimCat k C = ModCat k (C ⊠ Cᴹᵒᵖ)`. In diagrammatic composition
  the embedding into endofunctors of the regular module acts by right tensoring
  with `X ⊠ 𝟙`. The reader specializes to complex categories with objects in
  `Type 1` and morphisms in `Type`. The library results allow larger universes.
* [Cusp](../../CatLib/TwoCategory/StateSum/Pivotal/Cusp.lean) uses a factorization
  through the one-dimensional space of cusp coupons. Cyclicity compares the
  scalars directly, without choosing their common simple summand.
* [Gram](../../CatLib/TwoCategory/StateSum/Pivotal/Gram.lean) proves that for
  any strand `u` with simple target, the nonzero right dimension of `u* ≫ u`
  is a totally positive algebraic integer. The matrix is computed from
  postcomposition on the actual hom categories.
* [Folds](../../CatLib/TwoCategory/StateSum/Pivotal/Folds.lean) compares mixed
  closures using the Gray interchanger. [Ratio](../../CatLib/TwoCategory/StateSum/Pivotal/Ratio.lean)
  resolves an arbitrary coupon by transferring it to each simple summand
  and back. This handles repeated and empty sums.

## Where the existence arguments stop

[Lin–Wang–Zheng, Theorem 2.1](https://hexagonmath.org/pdf/2612.01691v2)
supplies the paper's example. [PivotalObstruction](../../CatLib/FusionCategory/Center/PivotalObstruction.lean)
proves their charge-one criterion in both braiding conventions.
`obstructions_of_unique_charge` takes a braided equivalence with a center
model whose unique pivot is spherical and has charge `-1`. It proves both
obstructions from those data. The WZW construction and the existence of
such an equivalence are still open here.

The free bimodule argument proves connectedness and finite presemisimplicity.
It does not construct the relative Deligne tensor as a Gray monoid on all
bimodules, or split every nonunital condensation monad.
[DeloopingSurface](../../CatLib/TwoCategory/StateSum/Pivotal/DeloopingSurface.lean)
computes the four closures with the braided tensor pseudofunctor and
unitors on the one-object bicategory. Their agreement is equivalent to
trace sphericality of the pivot on the braided category.
[CenterCompletion](../../CatLib/TwoCategory/Modules/CenterCompletion.lean)
combines this weak monoidal presentation with the regular embedding and
generation by condensations.
[MoritaLoops](../../CatLib/TwoCategory/Modules/MoritaLoops.lean) rules out
a compatible planar pivot on the target through the Morita partner of the
center. `center_related_vec` realizes the Witt equivalence with vector
spaces through a [complete central action](../../CatLib/TwoCategory/Structural/Witt/Relation.lean).
Identifying the target by a full completion universal property and
constructing the higher Morita equivalence with `2Vect` remain open.

## Check the reader

```powershell
lake build papers.PivotalFusionTwoCategories
lake env lean -DautoImplicit=false Tests/PivotalFusionTwoCategories.lean
```
