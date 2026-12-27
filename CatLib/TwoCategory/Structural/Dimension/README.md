# Dimension of semisimple 2-categories

The invariant `CatLib.TwoCategory.dimension k B` follows
[Douglas–Reutter, §1.2, Proposition 1.2.27, Definition 1.2.28 and
Proposition 1.2.29](https://arxiv.org/pdf/1812.11933#page=20).
Each connected component of simple objects contributes once. If a
simple `X` belongs to that component, its contribution is
`(loopDim k X)⁻¹`, the reciprocal of the intrinsic categorical global
dimension of its fusion category of endomorphisms.

[Décoppet, Definition 5.2.5 and Remark 5.2.7](https://arxiv.org/pdf/2211.04917#page=36)
also defines a dimension using the regular algebra of a fusion 2-category
and its monoidal structure. The results here concern the Douglas–Reutter
invariant of the underlying bicategory. They give no general comparison
with the regular algebra definition.

The assumptions are an algebraically closed field of characteristic
zero, local finite semisimplicity, adjoints and a finite component set.
The last condition already follows from `FinitePresemisimple k B`.
No pivotal structure is chosen. The empty component set gives zero.
For every nonempty component set the result is a totally positive
algebraic number, even when the ground field has no embedding into
the complex numbers.

## Proof dependencies

1. [Loop](Loop.lean) computes the bicategorical squared norm of a simple
   loop using the duality in its fusion category. Thus `homDim k X X`
   agrees with `loopDim k X` for every simple `X`.
2. [Basic](Basic.lean) uses [Morita invariance](../Connected/Morita.lean)
   to show that this value is constant on linked simples. It therefore
   computes the [bicategorical component dimension](../../../CategoryTheory/Bicategory/Linear/Presemisimple.lean)
   used by the state sum. For finite presemisimple 2-categories,
   [`homDim_eq_of_sameComponent`](../../../CategoryTheory/Bicategory/Presemisimple/HomDimUniform.lean)
   gives the off-diagonal formula of Proposition 1.2.27 as well.
3. `Invariance` transports the component set along a biequivalence.
   Linearity on the loop categories of simple objects suffices to
   preserve the sum.
4. `Bounds` proves that each complex conjugate of the invariant is
   at most the number of components. Equality holds precisely when
   every simple object has just one simple endomorphism up to isomorphism.
   In `Components`, each summand is the dimension of the actual full
   bicategory of condensates of a representative. In the universes of
   the 2Vect recognition theorem, with finite sums and simple
   decompositions, equality is equivalent to every such bicategory
   being biequivalent to 2Vect.
5. `Translate` gives a biequivalence by left tensoring with a two-sided
   invertible object. `Fusion` makes the resulting equivalence on loops
   monoidal and linear. When each component contains an invertible
   object, the dimension is the component count divided by the loop
   dimension of the tensor unit. In the bosonic strongly fusion case
   this denominator is one. Existence of invertible representatives in
   general strongly fusion 2-categories is a separate theorem. For
   connected fusion Gray monoids, dimension one is equivalent to
   bosonic strong fusion with no condition about representatives.

## Calculations

| Bicategory | Dimension | Lean theorem |
| --- | --- | --- |
| Ordinary 2-vector spaces | `1` | `TwoVect.dimension_eq` |
| Finite graded 2-vector spaces | `Nat.card G` | `GradedTwoVect.dimension_eq` |
| Modules over a fusion category `C` | `(FusionCategory.intrinsicDim k C)⁻¹` | `ModCat.dimension_eq` |
| Modules over the Drinfeld center of `C` | `(ModCat.regularDimension k C) ^ 2` | `ModCat.dimension_center` |
| Modules over the twisted category `Vec_G^ω` | `(Nat.card G : k)⁻¹` | `ModCat.dimension_twisted` |

The last calculation permits every associator three-cocycle. It concerns
the ordinary fusion category inside `ModCat`. The two reciprocal values
for finite groups compare numerical invariants alone.

The [standalone client](../../../../Tests/HigherDimension.lean) checks
the abstract theorems and examples for the empty grading, the Klein
four group, the symmetric group on three letters and arbitrary twists
of the parity grading. Import `Dimension.Components`, `Dimension.Fusion`
and `Dimension.Pointed` under `CatLib.TwoCategory.Structural` for all
the results in this directory.
