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

These proofs use bimodule representatives and their multiplication maps. Comparing these choices explicitly with Naidu’s coset cochains in (21) and (24), the group-only formulation of Corollary 5.9 and the examples of §6 remain open.
