# The pivotal cover and Frobenius-Schur indicators

Kenichi Shimizu · [arXiv:1309.4539v4](https://arxiv.org/abs/1309.4539v4) · [Lean](Main.lean) · [Axiom checks](../../Tests/PivotalCover.lean)

## Pivotal cover

An object of the [cover](../../CatLib/TensorCategory/Pivotal/Cover/Basic.lean) is a pair (V, φ) with an isomorphism φ from V to its double dual. Morphisms intertwine the chosen maps. Mathlib calls the dual with cup 1 → V ⊗ V* a right dual. This is the paper’s left dual.

* Theorems 4.2 and 4.3 give the tautological pivot and [unique lift](../../CatLib/TensorCategory/Pivotal/Cover/Universal.lean) of a strong monoidal functor from a pivotal category. `Over F` fixes the underlying functor and its constraints. `Over.preserves_iff` checks preservation using the actual double-dual comparison in the cover.
* The construction on [strong monoidal functors](../../CatLib/TensorCategory/Pivotal/Cover/Functor.lean) preserves pivots and takes equivalences to equivalences (Corollary 4.7). Theorem 4.10 constructs [both lifted adjunctions](../../CatLib/TensorCategory/Pivotal/Cover/Lift.lean). The mates are invertible because both double duals are fully faithful and every source object is a double dual.

## Indicators

[Rotation](../../CatLib/TensorCategory/Pivotal/Cover/Rotation.lean) uses the two cups of a pivotal object. It acts on invariant tensors in the original category. A morphism from the unit need not intertwine the chosen components. No ambient pivot is required.

* [Definition 5.1](../../CatLib/TensorCategory/Pivotal/Cover/AllDegrees.lean) includes all integer degrees and windings. The zero-degree case traces multiplication on the endomorphisms of the unit. The two conventions for left and right dimension are interchanged between the paper and CatLib.
* [Rescaling](../../CatLib/TensorCategory/Pivotal/Cover/Scaling.lean) by a unit c multiplies the indicator by c to the power −r (5.2). For a global pivot the operator agrees with [CatLib’s pivotal cyclic rotation](../../CatLib/FusionCategory/Indicators/PivotalCover.lean) (5.3).
* [Theorem 5.2](../../CatLib/TensorCategory/Pivotal/Cover/Words.lean) intertwines rotation under a strong monoidal functor. Theorem 5.3 compares traces for a fully faithful linear tensor functor. The product in §5.3 is independent of the lift for objects with scalar endomorphisms and is preserved by the same functors (Theorem 5.6).
* [The adjoint object](../../CatLib/FusionCategory/Indicators/AdjointObject.lean) comes from central coinduction of the unit. Theorem 6.1 identifies its lift for any pivot. [Theorem 6.2](../../CatLib/FusionCategory/Indicators/AdjointTransport.lean) transports the pivotal pair through a tensor equivalence. The pivotal case of Theorem 6.7 gives a period equal to the word length.

The reader does not package the full 2-functor of Theorem 4.6. The Hopf algebra comparisons and examples, the operator on endomorphisms of iterated tensor products, and the general nonpivotal period bound remain open.
