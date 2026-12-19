# Exact factorizations and extensions of fusion categories

Shlomo Gelaki · [arXiv:1603.01568v2](https://arxiv.org/abs/1603.01568v2) · [Lean reader](Main.lean) · [Tests](../../Tests/ExactFactorization.lean)

## Section 3

Let A and C be fusion subcategories of B. The ordered product AC is the full abelian subcategory supported on simple constituents of X ⊗ Y for X in A and Y in C. It need not be closed under tensor products.

* **Lemma 3.2 and Corollary 3.3.** [Ordered products](../../CatLib/FusionCategory/Dimension/OrderedProduct.lean) satisfy FPdim(AC) FPdim(A ∩ C) = FPdim(A) FPdim(C). Left multiplication by the regular element of A commutes with right multiplication by that of C. The support of their product on the unit gives AC. The dimension bound is an equality exactly when AC fills B.
* **Definition 3.4 and Remark 3.5.** Exactness means AC fills B and the unit is the only common simple. The dimension criterion shows that reversing the order preserves factorization and exactness.
* **Lemma 3.7 and Theorem 3.8.** [Tensor adjunctions](../../CatLib/FusionCategory/SubcategoryProduct.lean) give the Hom formula for arbitrary objects of the two factors. With trivial intersection every mixed product of simples is simple. The [characterization](../../CatLib/FusionCategory/ExactFactorization.lean) proves both implications between exactness and unique factorization of simples up to isomorphism. It constructs the bijection of labels. These results hold without a braiding.
* **Corollary 3.9.** In a braided ambient category, the factors projectively centralize one another. [Multiplication](../../CatLib/FusionCategory/Deligne/ExactFactorization.lean) gives a linear tensor equivalence A ⊠ C ≃ B, using the [monoidal lift](../../CatLib/FusionCategory/Deligne/TensorExtension.lean) for the componentwise product. The equivalence is stated in the universe of CatLib’s fusion Deligne product. No triviality of the mixed monodromy scalar is assumed.

## Theorem 4.1

The two directions use the action presentation of [relative exact sequences](../P20150406_Etingof_Gelaki_RelativeSequences/README.md).

* **From extensions to factorizations.** For a regular module with base point m, the [orbit](../../CatLib/TensorCategory/RelativeSequence/RegularOrbit.lean) of 𝟙 ⊠ m is an equivalence. Its full faithfulness follows from the balanced contraction formula with internal end 𝟙. [Transport of right translations](../../CatLib/TensorCategory/RelativeSequence/Translation.lean) constructs the other tensor embedding. The two images have [trivial intersection and every simple is a product](../../CatLib/FusionCategory/Deligne/RegularFactorization.lean). Applying this to the dual sequence gives `dual_factorization`.
* **From factorizations to extensions.** For S • T in B, [ordered multiplication](../../CatLib/FusionCategory/Deligne/FactorProduct.lean) makes B the linear Deligne product T ⊠ S with (Y,X) ↦ X ⊗ Y. The [regular extension](../../CatLib/FusionCategory/Deligne/FactorExtension.lean) has kernel S and quotient T. Its construction uses only the factorization. Applying duality with any nonzero exact indecomposable T-module L gives `dual_extension`, including semisimplicity of the middle term. Reversing the factors exchanges their roles.

**Theorem 4.1(i) from the original extension.** [exists_fusion_dual_factorization](../../CatLib/FusionCategory/Deligne/FromTranslations.lean) takes an exact sequence in the action presentation over an algebraically closed field of characteristic zero, with the field and morphisms in the same universe. The original A-module M is nonzero and transitive. [ExteriorTranslations](../../CatLib/TensorCategory/RelativeSequence/RegularDualOrbit.lean) specifies a monoidal family of B-linear right translations by C on C ⊠ M. Its values on the unit slice are exterior products, naturally in C. The translation of x ⊠ (−) by Y must agree with (x ⊗ Y) ⊠ (−) as A-module functors. These hypotheses concern only the original action.

Lean constructs all three tensor duals, the auxiliary Deligne product and both fully faithful tensor embeddings. It proves that the dual of B on C ⊠ M factors exactly into the regular dual of C and the dual of A on M. The proof derives semisimplicity of the duals from exactness of the module categories. The key step is the equivalence of the orbit at the tensor unit, obtained from the FP dimension of its internal end.

**Theorem 4.1(ii) from an exact factorization.** [exists_dual_extension](../../CatLib/FusionCategory/Deligne/FromFactorization.lean) starts with B = S • T and a nonzero exact indecomposable T-module L. It constructs the relative exact sequence whose kernel is the dual of T on L and whose quotient is the regular dual of S. The middle category is the dual of B on S ⊠ L. The three duals are fusion categories in characteristic zero.

Choose an algebra R presenting L. If j includes T in B, the category of right j(R)-modules in B [realizes S ⊠ L](../../CatLib/TensorCategory/Factorization/ModuleProduct.lean). The proof checks the exterior Hom formula on projective generators built from free modules. [Transitivity](../../CatLib/TensorCategory/Factorization/InducedModule.lean) follows by taking a simple quotient and cancelling a nonzero translate using rigidity.

[Change of base on bimodules](../../CatLib/TensorCategory/Factorization/InducedDual.lean) gives the tensor embedding of the kernel. The comparison of [relative tensor products](../../CatLib/TensorCategory/Module/ImageRelativeTensor.lean) is natural in both arguments. This lets Lean [return to L](../../CatLib/TensorCategory/RelativeSequence/DualTransport.lean) and prove [surjectivity, normality and the kernel identity](../../CatLib/TensorCategory/Factorization/InducedAction.lean) for the induced action. The dimension identity comes from the original regular extension.

The regular dual has reversed tensor order via [right translation](../../CatLib/TensorCategory/Module/RegularDual.lean). The reverse construction uses a field and morphisms in universe u and an ambient category in u+1. The group-theoretical applications in Section 4 remain open.
