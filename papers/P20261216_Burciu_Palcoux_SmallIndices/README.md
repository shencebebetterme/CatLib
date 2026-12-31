# Small indices and conjugacy classes in fusion categories

[Burciu and Palcoux, v1](https://hexagonmath.org/2612.02929v1) · [Lean reader](Main.lean) · [Client checks](../../Tests/SmallIndices.lean)

This is a **partial formalization**. It covers component masses, double cosets, small indices and the individual squared-norm application. The classification of conjugacy classes and the Galois-ratio results in §§7–11 remain outside this reader.

The original theorem names follow [Frobenius divisibility v3](../P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/V3.md). Both readers use the same CatLib proofs. The companion reader can be imported independently.

| Current statement | Lean results and scope |
| --- | --- |
| §2 and Proposition 3.1 | `LocalBlock.restricted_transport_of_column` compares squared norms. `Local.proposition10_1` compares normalized dimensions on the entire component. |
| Proposition 3.3 | `Local.proposition10_3` constructs the simple functor and proves the categorical mass and equivalence criteria. |
| Theorem 3.5 | `Linking.Induction.corollary10_4` gives the FP formula and the equality cases. `Local.corollary10_4_sum` gives (3.7), also allowing repetitions. |
| Corollary 4.1 | `Local.corollary10_6` and `Local.corollary10_6_fp` treat either denominator. |
| Proposition 4.2 | `Local.corollary10_7_mass` and `doubleCoset_product_index` give the two quotients in (4.1). `Local.corollary10_7_intersection` gives (4.2). |
| Proposition 5.2 and Corollary 5.3 | `Local.proposition10_8` gives Galois conjugacy for sums through four. `Local.corollary10_9_categorical` and `Local.corollary10_9_fp_iff` cover subcategory indices through five. |
| Theorem 6.1 | `theorem12_1` handles connected Frobenius algebras. `index_of_semisimple_regular` needs only the two regular modules to be semisimple. Both use the same restriction matrix and allow any unital algebra map. `theorem12_1_realization` realizes every value below four. |
| Corollary 6.2 | `corollary12_2` gives well-ordering and the topological conclusions for subsets of the common index set. |
| Corollary 12.1 | `Linking.Induction.equation10_6` gives the equality. The [GLN applications](../../integrations/gln/ModuleCategories.lean) `Gln.equation10_6_integral` and `Gln.corollary10_7_simple` give the integrality statements without extra hypotheses. |

For example, the FP quotient of Proposition 4.2 is the normalized mass of one component for the two-sided action. Summing the squares of the simple dimensions identifies the squared normalization factor at the unit with the global FP dimension. The general mass theorem then gives integrality and the restriction below four simultaneously.

```sh
lake build papers.P20261216_Burciu_Palcoux_SmallIndices.Main
lake env lean -DautoImplicit=false Tests/SmallIndices.lean
```
