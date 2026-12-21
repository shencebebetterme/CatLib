# Lagrangian subcategories and braided tensor equivalences of twisted quantum doubles of finite groups

Deepak Naidu and Dmitri Nikshych · [arXiv:0705.0665v2](https://arxiv.org/abs/0705.0665v2) · [Lean](Main.lean) · [Axiom checks](../../Tests/LagrangianSubcategories.lean)

## Theorems 1.1 and 1.2

The [ribbon calculation](../../CatLib/Models/GradedVec/Twist/LagrangianSubcategories.lean) works over an arbitrary algebraically closed field of characteristic zero, with a finite group and a normalized associator. The [pointed spherical structure](../../CatLib/FusionCategory/Pointed/Spherical.lean) gives every homogeneous line dimension one. The [induced center ribbon](../../CatLib/Models/GradedVec/Twist/DoubleRibbon.lean) and [twist on each degree](../../CatLib/Models/GradedVec/Twist/DoubleTMatrix.lean) are computed over that same field. The [Naidu–Nikshych–Witherspoon classification](../P2009_Naidu_Nikshych_Witherspoon_TwistedQuantumDoubles/Main.lean) assigns a triple $(K,H,B)$ to a fusion subcategory. Its centralizer interchanges the subgroups and inverts the transpose of $B$. Self-centralization therefore gives a single normal abelian subgroup with a skew pairing. The canonical twist acts on degree $a$ by the action of $a$. The regular object realizes every allowed degree, so triviality of the twist is exactly $B(a,a)=1$.

The [classification for right modules](../../CatLib/Models/GradedVec/Twist/DoubleLagrangianSubcategories.lean) is an equivalence of types. It includes the untwisted case by taking $ω=1$. The dimension criterion identifies the Lagrangians with the symmetric subcategories of FP dimension $|G|$ and trivial twist. The proof uses the categorical twist on the graded center through the braided equivalence.

## Intersection with the canonical Lagrangian

The [intersection formula on page 2](https://arxiv.org/pdf/0705.0665v2#page=2) holds for every triple (K,H,B) in the second slot. The common objects are [supported at the identity](../../CatLib/Models/GradedVec/Twist/FluxSubcategory.lean), and H acts trivially on them. The [quotient grading](../../CatLib/Models/GradedVec/Twist/QuotientFluxGrading.lean) gives a fully faithful braided tensor functor from Rep(G/H). Its [centralizer](../../CatLib/Models/GradedVec/Twist/QuotientRepresentations.lean) detects support in H, which identifies the image. The [right-module theorem](../../CatLib/Models/GradedVec/Twist/LagrangianIntersection.lean) proves that this image equals the intersection on all objects.

## Theorem 1.3

The [cochain calculation](../../CatLib/GroupTheory/AlternatingCochain.lean) also proves that the restriction of the associator is cohomologically trivial. The projective character equations are the two hexagons. The abelian trace theorem turns the trivial diagonal into a trivialization $ψ$, with $B(a,b)=ψ(a,b)/ψ(b,a)$ in CatLib’s convention. Divisibility of the coefficient group shows that changing the trivialization without changing $B$ amounts to a coboundary.

[Natale’s conjugation formula](../P20160815_Natale_ModuleEquivalence/README.md) identifies [invariance of the pairing](../../CatLib/FusionCategory/Pointed/CommutatorPairing.lean) with the translation test for a pointed dual. [Admissible data](../../CatLib/FusionCategory/Pointed/AlternatingParameters.lean) yield the same triple precisely when the modules are equivalent. [Pointedness of the dual](../../CatLib/FusionCategory/Finiteness/PointedDual.lean) is intrinsic to the module class. Thus [the bijection on module classes](../../CatLib/FusionCategory/Pointed/PointedDualClasses.lean) gives the categorical correspondence.

## Theorem 1.4 and Corollary 1.5

The [center criterion](../../CatLib/FusionCategory/Center/MoritaCriterion.lean) applies to all fusion categories in this setting. Transferring it along the two center equivalences gives the [criterion for braided equivalence of doubles](../../CatLib/Models/GradedVec/Twist/DoubleEquivalenceCriterion.lean). [Naidu’s formulas](../P20060518_Naidu_PointedMorita/README.md) identify the intrinsic extension and associator with (21) and (24). The [group-cochain version of Corollary 1.5](../../CatLib/FusionCategory/Pointed/GroupCriterion.lean) tests the two supplied groups directly. The worked examples remain outside this reader.
