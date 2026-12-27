# Evaluating closed 2-cells

Import `CatLib.TwoCategory.StateSum` for the full collection.
The conventions are those of Douglas and Reutter,
[*Fusion 2-categories and a state-sum invariant for 4-manifolds*](https://arxiv.org/abs/1812.11933),
Sections 2.2–2.3 and Appendix B. In Lean, `f ≫ g` means first `f` and then `g`.

## From adjunctions to pairings

* [Planar](Planar.lean) chooses `f ⊣ f*` and `f* ⊣ f` with coincident mates.
  It proves the two cup and cap sliding rules and cyclicity at either end of the strand.
  [Composition](Composition.lean) compares the choices with those obtained by
  reversing, composing and mapping adjunctions, allowing isomorphisms of duals.
* [Pairing](Pairing.lean) opens a nonzero coupon to a nonzero cap. For a
  simple source that cap splits. Its section bends into a return coupon with
  trace the identity. [Bending](Bending.lean) proves the equivalence
  `Hom(X,Y) ≌ Hom(I,D ⊗ Y)` by using both cusps and recognition on simples.
* [Front](Front.lean) combines the two arguments for arbitrary boundaries.
  For `P : Planar B`, `lin : Gray.TensorLinear k G` and `d : G.DualPair X D`,
  use `P.front k lin d Y` and `P.radical_front k lin d f g`. They give
  a cyclic scalar trace and a zero pairing radical. The field is algebraically
  closed and the local categories finite semisimple. The tensor unit is simple.
  The results include nonvanishing for simple strands and simple spheres
  (DR Proposition 2.3.11, Corollary 2.3.12 and Proposition 2.3.14).

For a strict planar pivot `P`, [`Planar.ofStrict P`](Composition.lean)
uses its chosen biadjunction and retains both traces. With monoidal pivotal
data `V`, [`Surface.ofStrict V`](InvolutiveSurface.lean) identifies the
two target closures with the front and back traces used by the
[triangulation invariant](../Invariant.lean).

## Changing the closure

[Surface](Surface.lean) proves the sphericality test on identity strands
suffices for agreement of the two source closures. [Caps](Caps.lean) adds
the two target closures and proves that agreement of all four reduces to
identities of simples. [Horizontal](Horizontal.lean) proves
`Tr(horizontal u v) * dim(Y) = Tr(u) * Tr(v)` at a simple intermediate
object `Y`. [Additive](Additive.lean) counts simple multiplicities via
Hom dimensions. These give Appendix B.1–B.2, with the target trace
formula in `Surface.dim_comp_right` requiring the comparison with the
target cap.

## Circularity from open twists

[Proposition 2.2.9](https://arxiv.org/pdf/1812.11933#page=53) compares
two cuts of a sphere. For `d : S.FoldAdjoints`, `m : S.MateCoherence`
and `r : d.SurfaceRibbon`, use `r.trace_eq m u` for
`S.backCap u = S.back u`. The coupon `u : f ⟶ f` is arbitrary.
The equality lives in `End(𝟙 I)` and needs no field or finiteness.

* [ObjectMate](ObjectMate.lean) and [LeftObjectMate](LeftObjectMate.lean)
  construct both ways to turn a strand. [MateCoherence](MateCoherence.lean)
  transports adjunctions across reversal of composition.
* [SurfaceRibbon](SurfaceRibbon.lean) compares the two open twists
  `#f ⟶ f#` in adjoint coordinates. [CircularWrinkle](CircularWrinkle.lean)
  proves the rotation of a decorated loop. [TraceEquality](TraceEquality.lean)
  closes the loop and also gives the front comparison with
  `w : S.InvolutiveFolds`. [PointedRibbon](PointedRibbon.lean) verifies
  the open equations on group degrees.
* For [Remark 2.2.12](https://arxiv.org/pdf/1812.11933#page=54),
  [TwistDefect](TwistDefect.lean) expresses the change of cut by a coupon.
  [ObjectMateFull](ObjectMateFull.lean) lifts it to the original strand.
  [BackRadical](BackRadical.lean) proves that pairing against every coupon
  detects this lift, even for a nonsimple tensor unit. In
  [RibbonConverse](RibbonConverse.lean), `d.surfaceRibbon_iff_simple k lin m`
  reduces the test to the identities of the simple strands over an
  algebraically closed field with finite semisimple homs and linear tensoring.

This formulation takes the two unit laws and associativity for the concrete
object mate as hypotheses. Deriving them from the raw swallowtail pastings
and comparing the expanded C8 drawing with the adjoint formulas remain
open. [PivotalEquivalence](PivotalEquivalence.lean) treats the compatibility
of a chosen equivalence with both planar adjunctions (Remark 2.3.9).

The scalar `Surface.dim` of a strand or sphere depends on these choices.
The dimension of the whole 2-category in [Structural/Dimension](../../Structural/Dimension)
uses global dimensions of loop categories and requires no such choices.

## Automatic sphericality

Import [RibbonSpherical](RibbonSpherical.lean) for
[Chen, Theorem B](https://hexagonmath.org/pdf/2612.01769v1).
For `h : Gray.IsPrefusion k G` and `p : S.PivotalData`, use
`h.spherical_of_pivotal p` or `h.fourClosures_of_pivotal p` over an
algebraically closed field of characteristic zero.

* [InvolutiveSurface](InvolutiveSurface.lean) builds the opposite dual
  pairs from a single family of right duals. [OppositeNesting](OppositeNesting.lean)
  extends positive nesting to both orientations. [OppositeAdjoints](OppositeAdjoints.lean)
  uses the uniqueness of coevaluation to derive the other adjoint law.
* `p.traceData` uses Proposition 2.2.9 to supply both cut identities.
  If the open ribbon equation is unknown, `h.fourClosures_iff_simple_back`
  reduces all four comparisons to just `S.backCap (𝟙 f) = S.back (𝟙 f)`
  on simple strands, given the other geometric laws.

* [Circular](Circular.lean) compares source and target cuts separately
  for each orientation. [LoopRestriction](LoopRestriction.lean) uses
  this to construct a spherical pivot on the loops of a simple object.
* [SimpleFolds](SimpleFolds.lean) proves simplicity of the folds via
  bending and adjunctions. [FoldScalar](FoldScalar.lean) compares the two
  left-loop scalars using the cusp. [Gram](Gram.lean) proves total
  positivity of a nonzero dimension of `u* ≫ u` at a simple target.
* [TraceTransfer](TraceTransfer.lean) transports endomorphisms of identity
  strands. [Folds](Folds.lean) proves that closing disjoint ends commutes.
  [NestedFolds](NestedFolds.lean) computes the ratio on tensor products.
* [Ratio](Ratio.lean) resolves each coupon through a direct sum of objects.
  Simple ratios form a finite multiplicatively closed set.
  `PivotalTraceData.ratio_isOfFinOrder` gives torsion in any characteristic.
  In characteristic zero, [total positivity](../../../NumberTheory/TotalPositivityQuotient.lean)
  makes every ratio one.

If `t : S.PivotalTraceData` is already available, [Automatic](Automatic.lean)
provides `h.spherical t` and `h.fourClosures t`. The older fusion interface
also supports `Gray.IsFusion.spherical`. See the
[paper reader](../../../../papers/P20261213_Chen_PivotalFusion2Categories/README.md)
for the precise correspondence.

## Appendix B of Douglas–Reutter

[`Surface.dim_comp`](Horizontal.lean) and [`Surface.dim_additive`](Additive.lean) give B.1–2. [DimensionPairing](DimensionPairing.lean) computes the sum of squared loop dimensions. [DimensionLinked](DimensionLinked.lean) moves this calculation between linked simple objects. [Dimension](Dimension.lean) then sums over the component and handles arbitrary source and target, giving B.3–4 under `Circular`.

[DimensionFusion](DimensionFusion.lean) bends one input of the tensor product in B.5. Its `InvolutiveFolds` records double duality on objects and the comparison of opposite evaluations after transport. [DimensionPivotal](DimensionPivotal.lean) gives the three formulas with the denominators inside the sums. [Factorization](../TenJ/Factorization.lean) completes B.6–7 using trace-dual tensors in the hom categories.

## Concrete checks

[Delooping](Delooping.lean) constructs both adjunctions from any ordinary
pivotal structure and recovers both ordinary traces. [Pointed](Pointed.lean)
and [Examples](Examples.lean) verify all four closures for the scalar
2-groupoid of group degrees. [Amplitude](Amplitude.lean) inserts the given
pentagon modification or its inverse as a coupon. `Skeleton.Z_eq_network`
identifies the pointed sum with a normalized sum over colourings of these
closed diagrams. This calculation uses the untwisted Gray skeleton and
distinguished tetrahedral basis vectors. It gives no extension of that
structure to the semisimple completion with a twisted pentagonator.

The standalone [client](../../../../Tests/HigherPivotal.lean) checks the
interfaces and audits axioms.
