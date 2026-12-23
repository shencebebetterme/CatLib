# Faithful simple objects, orders and gradings of fusion categories

Sonia Natale, [arXiv:1110.1686v1](https://arxiv.org/abs/1110.1686v1), 8 October 2011. [Lean reader](Main.lean) · [Independent client and axiom audit](../../Tests/FaithfulSimple.lean)

In a braided nilpotent fusion category, a simple object generates the category exactly when its universal degree generates the group. In particular, a faithful simple exists exactly when the universal group is cyclic. The proof works over an algebraically closed field with the CatLib fusion category hypotheses.

| Source | Lean statements and scope |
| --- | --- |
| Theorem 2.1 | [Commutator and generation lemmas](../../CatLib/FusionRing/Grading/Generators.lean) prove the result by induction on the upper central series. [`IsTensorSubcategory.eq_top_of_meets_degrees`](../../CatLib/FusionCategory/Grading/FaithfulSimple.lean) uses a simple representative in each component. Semisimplicity makes this equivalent to a nonzero intersection. |
| Definition 3.1 | [`simpleTensorOrder_spec`](../../CatLib/FusionCategory/Grading/TensorOrder.lean) uses the least **positive** return of the tensor unit. The preprint says nonnegative, but the zeroth power is always the unit. Positivity agrees with the examples immediately following the definition. |
| Proposition 3.5 | [Right kernels](../../CatLib/HopfAlgebra/FiniteModuleRep/RightKernel/Basic.lean) satisfy the displayed coproduct equation. The [right center](../../CatLib/HopfAlgebra/FiniteModuleRep/RightKernel/Center.lean) contains a right coideal subalgebra A exactly when A acts by scalars. For a nonzero module the scalar function is a linear character. An injective action map forces A into the scalar line. |
| Corollary 3.6 and [published Corollary 3.4](https://msp.org/agt/2013/13-3/agt-v13-n3-p07-p.pdf#page=9) | [Grading](../../CatLib/HopfAlgebra/FiniteModuleRep/RightKernel/Grading.lean) embeds the functions on any finite faithful grading group as a central Hopf subalgebra. [Intersection](../../CatLib/HopfAlgebra/FiniteModuleRep/RightKernel/Intersection.lean) identifies the image for the universal grading with the entire intersection of the right centers of the irreducibles. The proof works over an algebraically closed field of arbitrary characteristic for a finite-dimensional semisimple Hopf algebra. |
| Theorem 4.1 | `FusionGrading.degree_order_dvd` works for any grading. `TensorGenerates.closure_degrees` applies to any set of simple classes. For one faithful simple, `zpowers_degree`, `universalCard_dvd` and `card_of_selfDual` give generation, divisibility and the self-dual case. |
| Example 4.2 | [FaithfulCenter](../../CatLib/HopfAlgebra/FiniteModuleRep/LeftKernel/FaithfulCenter.lean) gives the largest central Hopf subalgebra of a finite-dimensional semisimple Hopf algebra with a faithful irreducible representation. A [Fourier equivalence](../../CatLib/HopfAlgebra/Functions/Fourier.lean) presents it as functions on the cyclic group of order m, where m divides the tensor order. The proof tests all central bialgebra maps into H. |
| Corollary 4.3 | [NilpotentOrder](../../CatLib/FusionCategory/Grading/NilpotentOrder.lean) proves that even a nonminimal return coprime to the dimension forces the unit. A simple of order pᵃ with a positive forces divisibility by p. The parity consequence requires a **nonunit** self-dual simple. The unit in Vec is self-dual and the category has dimension one. |
| Corollary 4.4(i) | `universalExponent_dvd` bounds the exponent by every common multiple of simple orders. |
| Corollary 4.4(ii) | `IsNilpotentFusion.primePower_of_tensorOrders` proves the prime-power dimension formula. The exponent is positive exactly for a nontrivial category. Allowing zero for Vec corrects the printed lower bound. The proof works in any characteristic by descending along neutral components. |
| Lemma 4.5 | `FusionGrading.tensorOrder_two_of_rank_one` uses duality to prove self-duality and order two in any rank-one component of degree of order two. Neither nilpotence nor a bound on its class is needed. |
| Lemma 4.6 | [Deligne generators](../../CatLib/FusionCategory/Deligne/Generators.lean) proves an equivalence. A simple pair is faithful exactly when both factors are faithful and the universal group orders are coprime. Goursat’s lemma for the support of the generated subcategory removes the nilpotence and commutativity hypotheses. The converse uses the product grading. |
| Theorem 4.7 | `exists_simple_tensorGenerator_iff_isCyclic` lifts any generator of the universal group to a simple object. Theorem 2.1 then applies directly, without a Sylow decomposition. |
| Proposition 4.8 | `TensorGenerates.exponent_dvd_lcm` and `exponent_dvd_two` apply to braided categories. The latter gives the elementary abelian conclusion in exponent form. |
| Corollary 4.9 | [Invertible generators](../../CatLib/FusionCategory/Grading/InvertibleGenerators.lean) combines monodromy and finite abelian duality. For nondegenerate braided fusion categories in characteristic zero, a faithful simple forces the invertible group to be cyclic of order dividing its tensor order. Under nilpotence, cyclicity suffices. |

The categorical definition of faithfulness uses the full tensor Serre subcategory generated by the object. The equivalence with based-ring generation is proved in `tensorGenerates_iff_generated`.

## Generalized Tambara–Yamagami rules

* [Fusion rules](../../CatLib/FusionCategory/Grading/GeneralizedTambaraYamagami.lean) give the two-step upper central series, both transitive actions in Lemma 5.1(i) and equality of noninvertible dimensions.
* [Stabilizers](../../CatLib/FusionCategory/Grading/SimpleStabilizer.lean) identify the common stabilizer with the adjoint category and prove that a universal component containing a noninvertible simple has rank one.
* [Dimensions](../../CatLib/FusionCategory/Grading/TambaraYamagamiDimension.lean) give the squared dimension formula of Lemma 5.1(ii), the group order formula of Proposition 5.3(ii), and squared dimension two for noninvertible simples in a nondegenerate braided category in characteristic zero.
* [The neutral pair](../../CatLib/FusionCategory/Grading/TambaraYamagamiFermion.lean) gives Lemma 5.4(i). The unique nontrivial neutral simple has negative self-braiding. Over any algebraically closed field of characteristic zero, [normalization on integral simples](../../CatLib/FusionCategory/Dimension/IntegralSimpleRibbon.lean) gives the required dimension one on invertibles. A [client](../../Tests/GeneralizedTambaraYamagami.lean) checks that this fermion fixes every noninvertible simple.
* [Lemma 5.4(ii)](../../CatLib/FusionCategory/Grading/TambaraYamagamiOrder.lean) follows from the pointed splitting. The unit occurs in the square of every simple in the dimension-four nonpointed factor. Choosing a noninvertible one rules out a return in degree one.
* [Theorem 5.5](../../CatLib/FusionCategory/Grading/TambaraYamagamiClassification.lean) is proved for nondegenerate braided fusion categories over an algebraically closed field of characteristic zero, with field and Hom spaces in `Type` and objects in `Type 1`. A [character detecting the fermion](../../CatLib/FusionCategory/Pointed/FermionComplement.lean) gives a nondegenerate pointed factor. Its centralizer is nonpointed of dimension four, hence Ising by `FusionGrading.braidedIsing_of_four_nonpointed_over`. The [splitting](../../CatLib/FusionCategory/Grading/TambaraYamagamiSplitting.lean) respects any given ribbon structure. The converse applies to any braided presentation as such a product.

Proposition 5.3(iv) in v1 gives rank two on the invertible side. The neutral component already has rank equal to the stabilizer order, which need not be two before imposing nondegeneracy. We use the rank-one assertion on the noninvertible side.

## Modularization

[Theorem 6.5](../../CatLib/FusionCategory/Grading/TambaraYamagamiModularization.lean) takes a dominant additive braided tensor functor into a nondegenerate fusion category in characteristic zero. This form applies to any such functor.

1. Integrality of the source is equivalent to pointedness of the target, even for generalized rules. The [descent argument](../../CatLib/FusionCategory/Grading/TambaraYamagamiImage.lean) and the proof of `integral_iff_of_dominant` work without a braiding.
2. For ordinary rules and a faithful functor, a nonintegral source gives a nonpointed target of dimension four. `FusionGrading.braidedIsing_of_four_nonpointed_over` equips a cyclic order-two model with a braiding and supplies a linear braided equivalence. A primitive eighth root in the ground field specifies the parameter. The complex specialization also gives the sign parameter. The [standalone client](../../Tests/GeneralizedTambaraYamagami.lean) composes the two proofs.

For nonsymmetric braided Tambara–Yamagami categories over the same general field, [`exists_modularization_over`](../../CatLib/FusionCategory/Grading/TambaraYamagamiQuotient.lean) constructs the functor and its target. The proof uses the following ingredients.

* [Lemma 6.1](../../CatLib/FusionCategory/Grading/TambaraYamagamiKernel.lean) identifies the transparent simples as invertibles with identity self-braiding, the intrinsic form of χ(g,g) = 1. Their full subcategory is Tannakian.
* [Modularization](../../CatLib/TensorCategory/Deequivariantization/TransparentQuotient.lean) works for any Tannakian Müger center in characteristic zero. The [free module calculation](../../CatLib/TensorCategory/Deequivariantization/FreeMonodromy.lean) identifies monodromy under the adjunction and gives [nondegeneracy](../../CatLib/TensorCategory/Deequivariantization/Modularization.lean) of the category of modules.
* [Proposition 6.3](../../CatLib/TensorCategory/Deequivariantization/BraidedRecovery.lean) gives a [braided action](../../CatLib/TensorCategory/Deequivariantization/TranslationBraiding.lean) and a linear braided equivalence to the equivariantization. Its composite with the forgetful functor is monoidally isomorphic to the modularization. The [acting group](../../CatLib/FusionCategory/Grading/TambaraYamagamiAction.lean) is isomorphic to the subgroup of transparent invertibles via [finite abelian duality](../../CatLib/Models/FiniteGroupRepresentations/PointedDual.lean). The choice of isomorphism is noncanonical. The formulation specifies compatibility with the forgetful functor and the kernel, without a separately chosen comparison of embeddings of Rep(T).
* [Remark 6.2](../../CatLib/FusionCategory/Grading/TambaraYamagamiQuotient.lean) excludes trivial self-braiding on nonidentity invertibles in the nondegenerate case. If all invertibles have trivial self-braiding, the nonsymmetric case gives a pointed quotient of dimension two.
* [Lemma 6.4](../../CatLib/FusionCategory/Grading/TambaraYamagamiUnits.lean) identifies the group of invertible classes in a nonpointed target with the quotient by that kernel and with the cyclic group of order two.

The [parity criterion](../../CatLib/FusionCategory/Grading/TambaraYamagamiParity.lean) after Theorem 6.5 first characterizes integrality by the order of the invertible group being a square. If this order is 2ʳ, integrality is equivalent to r being even. This last statement takes the cardinality formula as a hypothesis.

## Remaining coverage

The reader covers the main results above. It omits secondary statements including some of the examples in §3. The injectivity hypothesis in the last part of Proposition 3.5 is algebra faithfulness. The separate tensor generator reading is not used here.

## Check

```sh
lake build papers.P20111008_Natale_FaithfulSimpleObjects.Main
lake env lean -DautoImplicit=false Tests/FaithfulSimple.lean
lake env lean -DautoImplicit=false Tests/GeneralizedTambaraYamagami.lean
```
