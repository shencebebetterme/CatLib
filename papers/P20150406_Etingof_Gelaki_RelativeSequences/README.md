# Exact sequences of tensor categories with respect to a module category

Pavel Etingof and Shlomo Gelaki · [arXiv:1504.01300v1](https://arxiv.org/abs/1504.01300v1) · [Lean reader](Main.lean) · [Axiom checks](../../Tests/RelativeSequences.lean)

## The action presentation

Work over an algebraically closed field with finite tensor categories A, B, C and a nonzero indecomposable exact A-module M. Write N = C ⊠ M and J(m) = 𝟙 ⊠ m. The [library entry point](../../CatLib/TensorCategory/RelativeSequence.lean) uses the B-action on N. In (5) the value of F(X) at m is X ⊙ J(m). The source and target categories use a common universe for morphisms.

* [Extends](../../CatLib/TensorCategory/RelativeSequence/Action.lean) records restriction along the tensor embedding i and commuting right translations on N. Induction also uses the coherent A-linearity of J.
* [Surjective](../../CatLib/TensorCategory/RelativeSequence/Dominance.lean) asks for an epimorphism from some F(X) onto each right exact linear functor M → N. The file also proves equivalence with subquotient dominance given enough projectives which are injective.
* The kernel preserves the slice J(M). Normality uses the quotient version of Definition 3.1, tested on maps X ⊙ J(m) → J(n). A single quotient of X must work for every m and n. This gives a direct action formulation. The comparison of these tests with a separately constructed largest quotient in the category of endofunctors is outside this reader.

## Checked results

1. **Theorems 2.9 and 2.11.** Surjectivity gives transitivity and exactness on N and on [base change](../../CatLib/TensorCategory/RelativeSequence/BaseChange.lean) to L ⊠ M for any indecomposable exact C-module L. [Normalization](../../CatLib/TensorCategory/Module/Dimension/Normalization.lean) and the [internal Hom ratio](../../CatLib/TensorCategory/RelativeSequence/Ratio.lean) compare the two action dimensions without square roots.
2. **Theorem 3.4.** [The dimension criterion](../../CatLib/TensorCategory/RelativeSequence/Dimension.lean) proves FPdim B ≥ FPdim A · FPdim C. Under surjectivity equality is equivalent to normality and equality of the kernel with the image of i. A key step identifies these two conditions with closure of all slice internal Homs in the image.
3. **Theorem 3.6(i)–(ii).** [Induction](../../CatLib/TensorCategory/RelativeSequence/Induction.lean) makes (X,m) ↦ X ⊙ J(m) a relative Deligne product B ⊠ₐ M for arbitrary abelian targets. The comparison with any other such product is an equivalence. Conversely, [three tests](../../CatLib/TensorCategory/RelativeSequence/Recognition.lean) suffice. Use equivalences on restriction for targets B and N and faithfulness for vector spaces. [Action coefficients](../../CatLib/TensorCategory/Module/ActionCoefficients.lean) turn generation at a simple into surjectivity on right exact functors. This direction does not assume dominance.
4. **Theorem 3.8.** If A and C are fusion, [B is fusion](../../CatLib/TensorCategory/RelativeSequence/Semisimple.lean). Take a nonzero projective in M. Its internal end in the unit slice is projective over B and lies in A, where the unit splits off.
5. **Proposition 2.12 and Theorem 4.1.** [Dual exactness](../../CatLib/TensorCategory/RelativeSequence/Duality.lean) is proved in the tensor models of (8) described below. [Bidual recovery](../../CatLib/TensorCategory/RelativeSequence/Bidual.lean) identifies each twice-dualized arrow with the original action on the common module, including the monoidal comparison and the lineator against every module endofunctor. This calculation allows a nonrigid target.
6. **Proposition 2.16.** [Algebraic integrality](../../CatLib/TensorCategory/RelativeSequence/DualRatio.lean) uses (8) for the regular C-module. Under the tensor models, restriction comparison and extension structure described below, transitivity of the original actions suffices. The proof needs neither normality nor the kernel criterion. In the dual diagram, [evaluation at the tensor unit](../../CatLib/TensorCategory/RelativeSequence/RegularEvaluation.lean) gives a fully faithful orbit. The [relative dimension ratio](../../CatLib/TensorCategory/RelativeSequence/IntegralRatio.lean) is the FP dimension of a slice internal end in E, hence an algebraic integer.

## A single test for exactness

[The finite vector criterion](../../CatLib/TensorCategory/RelativeSequence/VectorCriterion.lean) proves that exactness is equivalent to restriction along the pairing inducing an equivalence from right exact linear functors N → Vec to balanced right exact bilinear functors B × M → Vec. Here Vec uses only finite-dimensional values. In the forward direction every object of N is a quotient of a pure tensor, so extensions have finite-dimensional values.

For the converse, faithfulness on [finite probes](../../CatLib/TensorCategory/Module/FiniteProbes.lean) gives transitivity. [Projective Hom spaces](../../CatLib/TensorCategory/Module/VectorContraction.lean) recover the contraction formula when the first variable is projective. Applying it to an epimorphism from a projective onto a slice internal Hom [exhibits that internal Hom as a quotient](../../CatLib/TensorCategory/RelativeSequence/VectorRecognition.lean) of an object in the image of i. This proves the kernel condition and normality.

For a finite rigid linear abelian category D with field and Hom spaces in the same universe, [scalar duality](../../CatLib/TensorCategory/ScalarEquivalence.lean) identifies D with its finite vector dual. The pairing sends (b,X) to Hom(b ⊗ X,𝟙)⁎. [Representability](../../CatLib/CategoryTheory/Abelian/DualRepresentable.lean) uses a projective generator and finite-dimensional biduality. [Evaluation at a right dual](../../CatLib/TensorCategory/ScalarPairing.lean) recovers the morphisms.

## Functor categories in Theorem 3.6(iii)

[Ordinary scalar kernels](../../CatLib/TensorCategory/ScalarFunctors.lean) identify right exact linear functors M → C with finite tests on N. [Balanced scalar kernels](../../CatLib/TensorCategory/Module/BalancedScalarKernel.lean) identify right exact A-module functors M → B with finite balanced tests on B × M. The second identification recovers the [module structure](../../CatLib/TensorCategory/Module/BalancedLift.lean) from the balancing and [checks equivariance of transformations](../../CatLib/TensorCategory/Module/BalancedSubstitution.lean).

[Pullback](../../CatLib/TensorCategory/RelativeSequence/FunctorCriterion.lean) along the action pairing therefore gives a functor Rex(M,C) → Funₐ(M,B). The theorem `exact_iff_pullback` proves that this functor is an equivalence exactly for exact sequences. The [forward comparison](../../CatLib/TensorCategory/RelativeSequence/ForwardComparison.lean) goes from Funₐ(M,B) to Rex(M,C) by right extension of scalar kernels. The theorem `exact_iff_forward` proves the criterion in that direction too.

The proof constructs this right adjoint before imposing dominance or exactness. [Dualized representables](../../CatLib/CategoryTheory/Abelian/VectorDualEquivalence.lean) identify the finite vector dual of N with Nᵒᵖ. Evaluation on a pair of generators proves [finiteness of balanced transformations](../../CatLib/TensorCategory/Module/BalancedFiniteHom.lean). Pointwise colimits and [representability](../../CatLib/CategoryTheory/Abelian/OppositeAdjoint.lean) then give [right extension](../../CatLib/TensorCategory/Module/BalancedVectorAdjoint.lean). For any finite relative product, [every object is a quotient of a pure tensor](../../CatLib/TensorCategory/Module/RelativeVectorDual.lean).

## What the duality theorem takes as input

Choose tensor models D ≃ C*ₗ, E ≃ B*ₗ⊠ₘ and Q ≃ A*ₘ, with L acted on by evaluation. Use the candidate dual diagram j : D → E acting on U = Q ⊠ L. Supply the action of B on L ⊠ M and its base-change comparisons, the dual action and its restriction and right translations. Two identifications express how the arrows are obtained.

* [EmbeddingModel](../../CatLib/TensorCategory/RelativeSequence/DualEmbedding.lean) identifies restriction of the E-action to the slice along j with evaluation of C-module endofunctors.
* [RestrictionModel](../../CatLib/TensorCategory/RelativeSequence/DualRestriction.lean) identifies U with the category of right exact A-module functors M → L ⊠ M. The slice at x is exterior product with x. Acting on it by E is postcomposition with the restricted B-module endofunctor.

The proof derives fullness of j, dual surjectivity, the kernel and normality. [Mixed dual dominance](../../CatLib/TensorCategory/Module/MixedComparison.lean) avoids assuming that L ⊠ M is exact over A. The construction of all the displayed models from a bare functor into C ⊠ End(M), the displayed forward composite of Theorem 3.6(iii) and the classification of extension classes remain outside this formalization.
