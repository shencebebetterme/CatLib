# Central Exact Sequences of Tensor Categories, Equivariantization and Applications

Alain Bruguières and Sonia Natale, [arXiv:1112.3135v1](https://arxiv.org/abs/1112.3135v1) · [Lean reader](Main.lean) · [axiom audit](../../Tests/CentralExactSequences.lean)

## Centrality

For a normal tensor functor F from a finite tensor category C to D, write L and R for its left and right adjoints. [The kernel lift](../../CatLib/TensorCategory/ExactSequence/Centrality/Kernel.lean) is a full tensor subcategory of the center of C which contains the canonical lift of R(1) and maps fully and essentially surjectively onto the kernel under the forgetful functor. Faithfulness is automatic. This formulation uses the image of the lift, so the choice of a presentation for the kernel does not enter the criterion.

[Theorem 3.6](../../CatLib/TensorCategory/ExactSequence/Centrality/Cocommutative.lean) identifies this condition with cocommutativity of the Hopf monad FL. It works over an arbitrary field in CatLib’s tensor category conventions and does not need dominance. The proof lifts both adjunctions to the relative center. Normality there detects the lift, and the projections of the central coalgebra test the two Hopf operators as in Lemma 3.1. Proposition 4.1 follows by comparing the adjoint crossing with the given braiding.

## The induced group scheme in Theorem 3.5

[Commutative](../../CatLib/TensorCategory/ExactSequence/Centrality/Scheme/Commutative.lean) proves that the actual coend Hopf algebra H of the kernel fiber functor is commutative whenever the sequence is central. A lift of the flip suffices to commute arbitrary matrix coefficients. No splitting or characteristic assumption enters this argument.

[Coordinates](../../CatLib/TensorCategory/ExactSequence/Centrality/Scheme/Coordinates.lean) identifies the coefficient of a row and a column with the row pulled back along the adjoint of the column. In these coordinates H is the space of maps from T(1) to the unit. [Multiplication](../../CatLib/TensorCategory/ExactSequence/Centrality/Scheme/Multiplication.lean) proves that its multiplication and unit are convolution and the opmonoidal counit. [Coproduct](../../CatLib/TensorCategory/ExactSequence/Centrality/Scheme/Coproduct.lean) computes the coproduct from monad multiplication using a single resolution of T(1) by copies of the unit. Its counit is evaluation on the monad unit.

## Equivariantization

[Theorem 3.5, finite group case](../../CatLib/TensorCategory/ExactSequence/Centrality/Equivariant.lean) assumes an algebraically closed field of characteristic zero and a normal dominant tensor functor. Source and target have the same morphism universe. Semisimplicity is unnecessary. The comparison uses linear strong monoidal equivalences from C and D to Eᴳ and E, with a monoidal isomorphism of the two composites. In the forward construction E consists of right modules over R(1).

* [Lifting the flip](../../CatLib/TensorCategory/ExactSequence/Centrality/Flip.lean) gives the [regular basis](../../CatLib/TensorCategory/ExactSequence/Centrality/Regular.lean) for tensor automorphisms of the kernel fiber functor. This is where the characteristic and field hypotheses enter the reconstruction.
* [Translation](../../CatLib/TensorCategory/ExactSequence/Centrality/Characters.lean) acts on R(1) by central algebra automorphisms. The [Galois isomorphism](../../CatLib/TensorCategory/ExactSequence/Centrality/Galois.lean) gives a [bimodule splitting](../../CatLib/TensorCategory/ExactSequence/Centrality/Separable.lean) of multiplication. [Averaging](../../CatLib/TensorCategory/ExactSequence/Centrality/Split.lean) splits the unit.
* [Separability implies exactness of R](../../CatLib/TensorCategory/ExactSequence/Centrality/Perfect.lean). [Tensor descent](../../CatLib/TensorCategory/ExactSequence/Centrality/Descent.lean) produces the group action and the equivalences. For the reverse implication the [canonical crossing](../../CatLib/TensorCategory/ExactSequence/Centrality/Swap.lean) is equivariant and [transports](../../CatLib/TensorCategory/ExactSequence/Centrality/Transport.lean) along the comparison square. The two adjoints of any finite group equivariantization are isomorphic.

## Small index

[Theorem 6.1](../../CatLib/TensorCategory/ExactSequence/Centrality/Gap.lean) gives a cyclic action of order two without an integrality assumption. [Theorem 6.2](../../CatLib/TensorCategory/ExactSequence/Centrality/Prime.lean) gives a cyclic group of order p when the index p is prime and no smaller prime divides the integral global FP dimension. The second result uses a field in `Type` and categories in `Type 1` with small morphisms, as required by the transfer of simple dimension divisibility to characteristic zero. Both proofs use a gap in the dimensions of simple objects of the center. Every simple summand of the central algebra then maps to the unit in the relative center.

The general finite group scheme action in positive characteristic or over a nonsplit field, the modularization diagram of Proposition 4.2, and the examples in §6.3 are outside this reader.
