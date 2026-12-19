# Categorical Morita equivalence for group-theoretical categories

Deepak Naidu, [arXiv:math/0605530v2](https://arxiv.org/abs/math/0605530v2). [Lean reader](Main.lean) · [Axiom checks](../../Tests/PointedMorita.lean)

The field is algebraically closed of characteristic zero. CatLib uses left module categories, so the dual is presented by subgroup bimodules with the relative tensor product. Both finite groups and the field lie in universe u.

## Recognizing a pointed dual

[Theorem 3.4](../../CatLib/FusionCategory/Pointed/DualPointed.lean) follows by counting invertibles. Let U be the group of invertible simple classes, N the normalizer of H, and B the subgroup of N/H realized by invertibles. Then

$$
|G| = |U|\, |[H,H]|\, [G:N]\, [N/H:B].
$$

This uses [the character count](../../CatLib/GroupTheory/CharacterCount.lean) and [Gelaki–Naidu’s extension](../P20070927_Gelaki_Naidu_GroupTheoretical/README.md). The dual is pointed exactly when all three factors after |U| are one. Thus H must be abelian and normal, and every translate must preserve the multiplication cochain up to a coboundary. [The translation test](../../CatLib/FusionCategory/Pointed/ModuleConjugacy.lean) uses the internal endomorphism algebra of the translated regular module. [Natale’s scalar criterion](../P20160815_Natale_ModuleEquivalence/README.md) now gives a version entirely in group cochains, `pointed_dual_iff_scalar`.

## Building the partner

* Corollary 4.3 and Theorem 4.5. A section of [the extension by the characters of H](../../CatLib/FusionCategory/Pointed/DualExtension.lean) produces the two-cocycle of the crossed product with G/H. The [based ring isomorphism](../../CatLib/FusionCategory/Pointed/DualGroup.lean) identifies each basis vector with the corresponding simple bimodule.
* Theorem 4.9. A [general construction for categorified group rings](../../CatLib/FusionCategory/Pointed/GroupRingAssociator.lean) extracts the associator as the scalar ratio between the two maps from the simple of degree abc to the triple tensor product. It proves the cocycle equation and gives a tensor equivalence preserving the prescribed labels.
* [Theorem 5.8](../../CatLib/FusionCategory/Pointed/MoritaCriterion.lean) tests whether some admissible subgroup datum yields a group isomorphic to the second group with matching third cohomology class. The same test detects braided equivalence of the twisted doubles.

## Coset coordinates in §4

[Transport from the fiber product](../../CatLib/GroupTheory/Naidu/FiberProduct.lean) converts multiplication constants over the common quotient into the coset cochain μ and the scalar maps of the dual action. The restriction to the stabilizer is the inverse of the multiplication cochain, in accordance with the two coboundary conventions. The [change of representatives](../../CatLib/GroupTheory/Naidu/Transport.lean) includes the correction from the original associator.

[Scalar functors](../../CatLib/GroupTheory/Naidu/ScalarFunctors.lean) give the cocycle on the quotient. For a perfect commutator pairing, [the coordinates](../../CatLib/GroupTheory/Naidu/Labels.lean) are bijective with multiplication (21). [The associator (24)](../../CatLib/GroupTheory/Naidu/CrossedProduct.lean) is gauge equivalent to the input dual cocycle.

[Homogeneous generators](../../CatLib/FusionCategory/Pointed/BimoduleGenerators.lean) of invertible bimodules give nonzero products in every compatible degree. This uses the [free generator isomorphism](../../CatLib/TensorCategory/Module/BalancedProducts.lean) for relative tensor products. [Comparing the two bracketings](../../CatLib/FusionCategory/Pointed/FiberConstants.lean) constructs [the required multiplication constants](../../CatLib/FusionCategory/Pointed/DualGenerators.lean) for the bimodules above.

For normalized ω the [mixed commutator](../../CatLib/FusionCategory/Pointed/DualCommutator.lean) gives the inverse of the twisting character, up to a constant removed by normalization. Thus [the pairing is perfect](../../CatLib/FusionCategory/Pointed/DualPairing.lean). The [coset presentation](../../CatLib/FusionCategory/Pointed/CosetPresentation.lean) identifies the restriction of μ with ψ⁻¹ up to coboundary, proves (21) on the actual labels and gives the tensor equivalence for (24). The proof works for any sections and any normalization of the dual associator. The existence of a normalization follows from [the cocycle equation](../../CatLib/GroupTheory/AssociatorNormalization.lean).

## Testing two given groups

[Theorem 5.8 in group cochains](../../CatLib/FusionCategory/Pointed/CosetCriterion.lean) holds for normalized ω. Choose a normal abelian H, a section of G → G/H and [cochains μ and η](../../CatLib/GroupTheory/Naidu/Input.lean) satisfying the module equation and (18). The test asks for a multiplicative bijection from the second group to (21) under which (24) represents its prescribed third cohomology class. All inputs on this side of the theorem are group data.

The reverse implication is independent of how these cochains were found. [Conjugation](../../CatLib/GroupTheory/Naidu/Conjugation.lean) proves the scalar pointedness obstruction vanishes for the algebra with multiplication μ(1,−,−)⁻¹ on H. [Restriction](../../CatLib/GroupTheory/Naidu/Restriction.lean) extends a change of basis on H to a change of the module cochain. Perfectness then [realizes the prescribed η](../../CatLib/GroupTheory/Naidu/Realization.lean) by a choice of section of the dual extension. [Recognition](../../CatLib/GroupTheory/Naidu/Recognition.lean) compares the resulting product and cocycle with those of the target.

[Corollary 5.9](../../CatLib/FusionCategory/Pointed/GroupCriterion.lean) takes both associators trivial. It uses a coset cochain representing the invariant class on H and asks that (24) be a coboundary. The same file proves the braided equivalence criterion for twisted doubles. The family of examples in §6 is outside this reader.
