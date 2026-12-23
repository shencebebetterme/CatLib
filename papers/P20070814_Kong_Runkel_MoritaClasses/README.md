# Morita classes of algebras in modular tensor categories

Liang Kong and Ingo Runkel · [arXiv:0708.1897v2](https://arxiv.org/abs/0708.1897v2) · [Lean reader](Main.lean) · [axiom checks](../../Tests/FullCenterCriterion.lean)

## Main theorem

[FullCenterCriterion](../../CatLib/FusionCategory/Center/FullCenterCriterion.lean) proves **Theorem 1.1** for simple algebra objects in any complex fusion category. Simplicity means that the regular bimodule is simple. Morita equivalence requires two actual bimodules whose two relative tensor products give the regular bimodules. Two such algebras are Morita equivalent exactly when their full centers are isomorphic as commutative algebras in the Drinfeld center. Even an algebra isomorphism after forgetting both half-braidings suffices.

The proof needs no trace-pairing hypothesis. A simple algebra has an exact module category. Over a fusion category this gives semisimplicity, and the simple unit of the dual forces indecomposability.

## Extension to finite tensor categories

[FiniteFullCenter](../../CatLib/TensorCategory/Center/FiniteFullCenter.lean) proves the same criterion for simple algebra objects in **any finite tensor category over an algebraically closed field**. The theorem `FullCenter.finite_morita_iff_fullCenter` uses the canonical equalizer construction. The versions `finite_morita_iff` and `finite_morita_iff_underlying` work for arbitrary choices of full centers. The latter only asks for an isomorphism of the two algebras after forgetting their half-braidings.

The proof identifies the full center with the adjoint algebra of the category of right modules using the [universal property of the induced algebra](../../CatLib/TensorCategory/Module/InducedUnitTransport.lean). Simplicity gives an exact indecomposable module. The [finite-length reconstruction argument](../P20180108_Shimizu_ModuleClassFunctions/README.md#application-to-reconstruction) recovers its equivalence class. As in the fusion case, the conclusion uses two actual bimodules and their relative tensor products.

## Trace pairings and normalized Frobenius algebras

[Equation (1.1)](https://arxiv.org/pdf/0708.1897v2#page=3) takes the transpose of multiplication followed by the trace of right multiplication. The [left loop](../../CatLib/TensorCategory/Module/TraceForm/RightAction.lean) and [right loop](../../CatLib/TensorCategory/Module/TraceForm/Regular.lean) both give symmetric pairings. Their [functionals agree](../../CatLib/TensorCategory/Module/TraceForm/Reflection.lean) if either pairing is invertible. This proves the reflection assertion without assuming sphericity.

**Lemma 2.3.** In a pivotal category, an invertible trace pairing gives a [canonical symmetric Frobenius algebra](../../CatLib/TensorCategory/Module/TraceForm/Canonical.lean). The coproduct inserts the inverse pairing in multiplication. The counit is the transpose followed by the mate of the unit. The product after coproduct is the identity, so the algebra is separable. The counit on the unit is the pivotal dimension. When the tensor unit has scalar endomorphisms and this dimension is nonzero, both normalization factors are invertible.

Conversely, for any symmetric Frobenius structure, [normalization](../../CatLib/TensorCategory/Module/TraceForm/Normalization.lean) holds exactly when the counit is the regular trace. This gives an invertible trace pairing. [Algebra isomorphisms](../../CatLib/TensorCategory/Module/TraceForm/Isomorphism.lean) preserve the trace, nondegeneracy and both canonical coalgebra maps.

**Nonvanishing in §2.1 and Proposition 4.10.** For a simple nondegenerate algebra in a spherical fusion category the [dimension of the algebra](../../CatLib/TensorCategory/Module/TraceForm/Dimension.lean) is nonzero. For [simple right modules](../../CatLib/TensorCategory/Module/TraceForm/SimpleModule.lean) the dimension is nonzero even without sphericity or simplicity of the algebra. Both proofs average an endomorphism with nonzero trace to a scalar endomorphism while preserving the trace.

## Comparison with the paper

For a braided category we work in the Drinfeld center as the doubled category. The positive embedding represents the first copy. The canonical algebra $R$ is central induction of the unit. [InducedLeftCenter](../../CatLib/FusionCategory/Center/InducedLeftCenter.lean) constructs $(A ⊠ 1) ⊗ R$ with the inverse crossing of §2.3, then proves the universal full center is its positive left center. [MoritaLeftCenter](../../CatLib/FusionCategory/Center/MoritaLeftCenter.lean) gives the criterion for any two such left centers. The proof uses the universal property in §1. It does not compute the Frobenius idempotent (2.10) or the basis expansion of $R$ in (2.8).

[Proposition 2.7(i)](../../CatLib/FusionCategory/Center/FullCenterFactors.lean) gives the exact multiplier $d=\dim\operatorname{Hom}(1,Z(A))$ in $\dim Z(A)=d\,\mathrm{Dim}(C)$. The [simple factors](../../CatLib/FusionCategory/SeparableFactors.lean) of the regular bimodule induce [direct factors of the full center](../../CatLib/TensorCategory/Module/TraceForm/CenterFactor.lean). Their inverse trace pairings assemble into a perfect pairing, giving the canonical symmetric Frobenius structure. The integer $d$ is positive exactly when $A$ is nonzero. The [paper's proof](https://arxiv.org/pdf/0708.1897v2#page=10) uses the identity of $A$ as a nonzero map. If the unital algebra convention admits the zero algebra, `zero_exception` verifies that its pairing is invertible and no positive multiplier works.

[Proposition 2.7(ii)](../../CatLib/FusionCategory/Center/FullCenterDimension.lean) includes haploidity, commutativity, nondegeneracy, the normalized special Frobenius structure and the categorical dimension formula. In a complex spherical fusion category the [sum of squared dimensions](../../CatLib/FusionCategory/Center/FullCenterNonzero.lean) over internal Homs gives nonvanishing for the full center. Its pivotal dimension therefore agrees with its [Drinfeld trace](../../CatLib/FusionCategory/Center/FullCenterTrace.lean). Central translation identifies the latter with the intrinsic global dimension of the dual category, which equals the global dimension of the original category. The Frobenius–Perron dimension formula holds separately.

## Nondegenerate representatives

[Proposition 4.10](../../CatLib/FusionCategory/Center/NondegenerateRepresentative.lean) holds in a complex spherical fusion category. Part (i) uses the internal end of a right module $J$ of nonzero dimension. [Reconstruction](../../CatLib/FusionCategory/Morita/EndAlgebra.lean) gives simplicity and Morita equivalence for every nonzero module. The [spherical dimension identity](../../CatLib/FusionCategory/Dimension/InternalHom.lean) applied to the internal Hom functor and to the forgetful functor shows that $[J,J]$ has nonzero dimension. The [radical of a symmetric form](../../CatLib/TensorCategory/Module/TraceForm/Radical.lean) is a two-sided ideal, so the regular trace pairing is perfect. Part (ii) follows by choosing a simple module. The identification with the explicit relative product of Lemma 4.2 is separate from this argument.

## Recovering the module category in the fusion case

1. A central operation on right modules evaluates at each simple $m$ as an algebra map into the internal End $[m,m]$. These are the factors of Proposition 4.3 in the right-module convention.
2. [FullCenterJoint](../../CatLib/FusionCategory/Center/FullCenterJoint.lean) proves joint injectivity. The common kernel is stable under the half-braiding and acts trivially on every module. The universal property then forces it to vanish.
3. Each factor has dimension $d(m)^2$ for the normalized module dimension vector. Their sum equals the global dimension, which also equals the dimension of the full center. Hence the [joint map](../../CatLib/FusionCategory/Center/FullCenterBlocks.lean) is invertible. [FullCenterProjections](../../CatLib/FusionCategory/Center/FullCenterProjections.lean) checks the algebra projections, their sections, orthogonality and completeness.
4. [FactorProjection](../../CatLib/FusionCategory/FactorProjection.lean) identifies any two connected factors with nonzero overlap. Thus every connected factor of the underlying full center recovers an internal End of a simple. [Reconstruction](../../CatLib/FusionCategory/Center/FullCenterReconstruction.lean) gives back the entire module category, and the [bimodule criterion](../../CatLib/TensorCategory/Module/AlgebraMorita.lean) produces the two inverse bimodules. The forward implication uses [Morita invariance](../../CatLib/TensorCategory/Module/FullCenterMorita.lean).
