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

[Both dual applications](../../CatLib/FusionCategory/Deligne/ExtensionDuality.lean) use the tensor models and comparison data in the Etingof–Gelaki reader. The forward direction also uses the coherent right translations on the dual product. CatLib uses ordinary composition in the dual, so the regular dual is the tensor reverse via [right translation](../../CatLib/TensorCategory/Module/RegularDual.lean). The theorem keeps this factor as a tensor model of the regular dual. The direct construction uses a field in universe u and a category in u+1 with morphisms in u. Constructing the general dual comparison data and the group-theoretical applications in Section 4 remain open.
