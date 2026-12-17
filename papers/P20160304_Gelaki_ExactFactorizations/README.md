# Exact factorizations and extensions of fusion categories

Shlomo Gelaki · [arXiv:1603.01568v2](https://arxiv.org/abs/1603.01568v2) · [Lean reader](Main.lean) · [Tests](../../Tests/ExactFactorization.lean)

## Section 3

Let A and C be fusion subcategories of B. The ordered product AC is the full abelian subcategory supported on simple constituents of X ⊗ Y for X in A and Y in C. It need not be closed under tensor products.

* **Lemma 3.2 and Corollary 3.3.** [Ordered products](../../CatLib/FusionCategory/Dimension/OrderedProduct.lean) satisfy FPdim(AC) FPdim(A ∩ C) = FPdim(A) FPdim(C). Left multiplication by the regular element of A commutes with right multiplication by that of C. The support of their product on the unit gives AC. The dimension bound is an equality exactly when AC fills B.
* **Definition 3.4 and Remark 3.5.** Exactness means AC fills B and the unit is the only common simple. The dimension criterion shows that reversing the order preserves factorization and exactness.
* **Lemma 3.7 and Theorem 3.8.** [Tensor adjunctions](../../CatLib/FusionCategory/SubcategoryProduct.lean) give the Hom formula for arbitrary objects of the two factors. With trivial intersection every mixed product of simples is simple. The [characterization](../../CatLib/FusionCategory/ExactFactorization.lean) proves both implications between exactness and unique factorization of simples up to isomorphism. It constructs the bijection of labels. These results hold without a braiding.
* **Corollary 3.9.** In a braided ambient category, the factors projectively centralize one another. [Multiplication](../../CatLib/FusionCategory/Deligne/ExactFactorization.lean) gives a linear tensor equivalence A ⊠ C ≃ B, using the [monoidal lift](../../CatLib/FusionCategory/Deligne/TensorExtension.lean) for the componentwise product. The equivalence is stated in the universe of CatLib’s fusion Deligne product. No triviality of the mixed monodromy scalar is assumed.

## Open dependency

Theorem 4.1 relates factorizations to extensions relative to a module category. Its proof needs the dimension criterion and duality for relative exact sequences from [Etingof–Gelaki](https://arxiv.org/abs/1504.01300), paper 26 in the [expansion plan](../../docs/papers/Expansion.md). That correspondence and its group-theoretical applications remain open.
