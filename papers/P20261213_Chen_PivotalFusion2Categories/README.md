# Pivotal and spherical structures on fusion 2-categories

Quan Chen, [Hexagon 2612.01769v1](https://hexagonmath.org/pdf/2612.01769v1).
Import `papers.P20261213_Chen_PivotalFusion2Categories.Main` and open `CatLib.Chen`.
The [standalone client](../../Tests/PivotalFusionTwoCategories.lean) applies
the results and prints their axiom dependencies.

## Reading the paper in Lean

| Source | Lean declaration | Scope |
| --- | --- | --- |
| Theorem A, first implication | [`theorem_A_1`, `theorem_A_planar`](Impl/Bimodules.lean) | A planar pivot on the bimodule bicategory induces a pivot on the fusion category. |
| Theorem A, second implication | [`theorem_A_2`, `theorem_A_2_obstruction`](Impl/Bimodules.lean) | Pivotality for the relative Deligne tensor gives a spherical pivot on the original fusion category. The second declaration is the contrapositive. |
| Other presentations of A.2 | [`theorem_A_pivotal`, `theorem_A_presentation`, `theorem_A_weak`](Impl/Bimodules.lean) | The enveloping model, a biequivalent strict presentation, or just the two tensor translations at a cap. |
| Theorem A, examples | [`theorem_A_obstruction`, `theorem_A_of_charge`, `no_pivotal_of_no_spherical`](Impl/Bimodules.lean) | Conditional on a nonpivotal input, a suitable center, or a category without spherical structure. |
| Equation (1) | [`equation_1`](Impl/Automatic.lean) | Each scalar trace equals the evaluation of the right trace at the target and of the left trace at the source. |
| Lemma 2.1 | [`lemma_2_1`](Impl/Automatic.lean) | Nonvanishing of both spheres and trace sphericality of the pivot on loops at a simple object. |
| Corollary 3.1 | [`corollary_3_1`, `obstructions_of_unique_charge`](Impl/Completion.lean) | Conditional obstruction for the regular condensation embedding of the center delooping, together with Witt triviality. |
| §4, invariance | [`ratio_linked`](Impl/Automatic.lean) | A nonzero 1-cell between simple objects suffices. |
| Lemma 4.1 | [`lemma_4_1`](Impl/Automatic.lean) | The two folds have one common nonzero loop scalar. |
| Proposition 4.2 | [`proposition_4_2`](Impl/Automatic.lean) | The sphere ratio is a quotient of two totally positive dimensions. |
| Lemma 4.3 | [`lemma_4_3`, `ratio_tensor`](Impl/Automatic.lean) | Proportionality on every identity-strand coupon at the product and multiplicativity on simple summands. |
| Theorem B | [`theorem_B`, `theorem_B_trace`, `theorem_B_scalar`](Impl/Automatic.lean) | Sphericality and equality of the back and front traces of every 2-endomorphism, both in `End(𝟙 I)` and in `k`. |

## The relative tensor in A.2

[`Bimodules.monoidal k C`](../../CatLib/TwoCategory/Modules/Relative.lean)
is a [monoidal bicategory](../../CatLib/TwoCategory/Monoidal.lean) with
strict composition. Objects carry commuting left and right actions.
The tensor is the relative Deligne product, with the regular bimodule
as unit. The associator and unitors are pseudonatural equivalences.
The pentagonator and three triangles are invertible modifications.
The two pastings at five objects and the two mixed unit equations
are checked in the same structure. Its laws follow
[Schommer-Pries, Appendix C.1](https://arxiv.org/pdf/1112.1000#page=299).

`theorem_A_2` uses the [open pivotal laws on loops](../../CatLib/TwoCategory/StateSum/Pivotal/WeakRibbon.lean).
The planar adjunctions are compatible with composition and preserved
by tensoring on either side. Capping from either side of a dual pair
is an equivalence on loops. The mate, its product comparison, and
naturality are constructed using those equivalences.
[`LoopPivotal.ofCoherent`](../../CatLib/TwoCategory/StateSum/Pivotal/WeakMateCoherence.lean)
takes the two unitor equations, associativity of the mate comparison
and the open ribbon equation. It derives the bent triangle used in
the proof. No closed trace equation is assumed.

The [free action](../../CatLib/TwoCategory/Modules/Relative/FreeEmbedding.lean)
embeds `C` fully faithfully and monoidally into the loops at the free
bimodule. At the [regular bimodule](../../CatLib/TwoCategory/Modules/Relative/RegularSplit.lean),
the equivalence with the center gives a section of every nonzero
2-cell into the identity. [Split trace descent](../../CatLib/TwoCategory/StateSum/Pivotal/SplitLoop.lean)
then proves equality of the two traces for every endomorphism of the
[restricted pivot](../../CatLib/TwoCategory/Modules/Relative/Pivotal.lean).
Only the open laws at the free bimodule enter this last step.

## The pivotal hypotheses for Theorem B

[Prefusion](../../CatLib/TwoCategory/Prefusion.lean) follows Douglas and
Reutter, [Definitions 1.2.7–8 and 2.1.6](https://arxiv.org/abs/1812.11933).
A Gray monoid has finite semisimple linear hom categories, adjoints,
finite simple decompositions, finitely many equivalence classes of simple
objects, a linear tensor, duals and a simple unit. Theorem B works over an
algebraically closed field of characteristic zero. It uses no splitting of
condensation monads.

For `h : Gray.IsPrefusion k G` and `p : S.PivotalData`, use
`Chen.theorem_B p k h` or `Chen.theorem_B_trace p k h α`.
[PivotalData](../../CatLib/TwoCategory/StateSum/Pivotal/RibbonSpherical.lean)
contains only open diagram laws. The proof obtains both rows of Chen (1)
before comparing the orientations.

1. [RightDuals](../../CatLib/TwoCategory/StateSum/Pivotal/InvolutiveSurface.lean)
   starts with the planar and tensor comparisons, a right dual pair at
   each object and object involutivity (C7). It constructs the negative
   pair at `X` from the positive pair at `X#`. Use `d.pivotalData n a m r`
   for this choice. For a surface with two independently chosen pairs,
   `S.InvolutiveFolds` also compares their evaluations after transport.
2. The positive tensor laws `n` (C2–C3) and the adjoint comparison `a`
   (C5) suffice. [OppositeNesting](../../CatLib/TwoCategory/StateSum/Pivotal/OppositeNesting.lean)
   applies the positive law to `Y#` and `X#` in reverse order.
   [OppositeAdjoints](../../CatLib/TwoCategory/StateSum/Pivotal/OppositeAdjoints.lean)
   identifies the cups by uniqueness for a fixed evaluation.
3. With the unit and composition laws `m` for the object mate and the
   open ribbon equation `r` (C8 in adjoint coordinates),
   [Douglas–Reutter Proposition 2.2.9](../../CatLib/TwoCategory/StateSum/Pivotal/SurfaceRibbon.lean)
   and its front counterpart give `S.Circular`. These identities preserve
   orientation. The intermediate lemmas above accept `p.traceData`.
4. In [Automatic](../../CatLib/TwoCategory/StateSum/Pivotal/Automatic.lean),
   `PivotalTraceData.ratio_isOfFinOrder` proves the root of unity step
   in arbitrary characteristic. Total positivity then forces each ratio
   to be one in characteristic zero. The result
   `h.fourClosures_of_pivotal p` compares both cuts on every strand.

The [pointed example](../../CatLib/TwoCategory/StateSum/Pivotal/PointedRibbon.lean)
checks the open laws before linear completion. As in CatLib's formulation
of Proposition 2.2.9, deriving the object mate laws from the raw swallowtail
pastings and matching the expanded C8 drawing to the adjoint formulas
remain open.

## Reusing the proofs

* [Restriction](../../CatLib/TensorCategory/Pivotal/Restriction.lean) pulls a pivot
  back along any fully faithful strong monoidal functor. The trace comparisons
  use conjugation by the monoidal unit constraint.
* [Enveloping](../../CatLib/TwoCategory/Modules/Enveloping.lean) uses the standard
  presentation `BimCat k C = ModCat k (C ⊠ Cᴹᵒᵖ)`. In diagrammatic composition
  the embedding into endofunctors of the regular module acts by right tensoring
  with `X ⊠ 𝟙`. The reader specializes to complex categories with objects in
  `Type 1` and morphisms in `Type`. The library results allow larger universes.
* [WeakLoop](../../CatLib/TwoCategory/StateSum/Pivotal/WeakLoop.lean) proves
  equality of the two planar traces at the free bimodule. The ribbon law
  cancels the twists after bending the loop through evaluation. Bending is
  an equivalence, so the identity of the simple free bimodule goes to a
  simple cap. Its right trace detects equality. This argument uses neither
  simplicity of the tensor unit nor a closed trace hypothesis.
  [WeakRestriction](../../CatLib/TwoCategory/Modules/WeakRestriction.lean)
  then restricts the spherical pivot to the embedded copy of `C`.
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
obstructions from those data. The [proof of Theorem 2.1](../P20261213_Lin_Wang_Zheng_PivotalAndSpherical/Impl/Symplectic.lean)
now constructs the WZW example and proves that such a center equivalence
exists. See [the adjoint algebra construction](../P20261213_Lin_Wang_Zheng_PivotalAndSpherical/README.md#constructing-the-adjoint-algebra)
for the existence argument.

The enveloping model gives connectedness and finite presemisimplicity.
The direct model in A.2 uses weak monoidal constraints throughout.
A Gray strictification and the splitting of arbitrary nonunital
condensation monads are separate questions.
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
lake build papers.P20261213_Chen_PivotalFusion2Categories.Main
lake env lean -DautoImplicit=false Tests/RelativeBimodules.lean
lake env lean -DautoImplicit=false Tests/PivotalFusionTwoCategories.lean
```
