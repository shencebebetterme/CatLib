# Evaluating closed 2-cells

Import `CatLib.TwoCategory.StateSum.Pivotal.Examples` for the collection.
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

`Surface` records the compatibility needed for these evaluations. It omits
the swallowtail and surface ribbon axioms of a full DR pivotal structure.
The equivalence of source and target cuts in Proposition 2.2.9 is tested
on simples here. Its general deduction from the surface ribbon axiom is
open. The scalar `Surface.dim` of a strand or sphere depends on these choices.
The dimension of the whole 2-category in [Structural/Dimension](../../Structural/Dimension)
uses global dimensions of loop categories and requires no such choices.

## Automatic sphericality

Import [Automatic](Automatic.lean) for the result of
[Chen, Theorem B](https://hexagonmath.org/pdf/2612.01769v1).
For `h : Gray.IsPrefusion k G` and `t : S.PivotalTraceData`, use
`h.spherical t` over an algebraically closed field of characteristic zero.
`Gray.IsFusion.spherical` works with the older fusion interface.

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
  Simple ratios form a finite multiplicatively closed set and total
  positivity makes them all one.

The three inputs beyond `Surface` are `Circular`, `FoldAdjoints` and
`Nested`. In particular, `Circular` supplies the two cut identities of
DR Proposition 2.2.9. The proof does not assume `S.Spherical` or
`S.FourClosures`. See the [paper reader](../../../../papers/PivotalFusionTwoCategories/README.md)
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
