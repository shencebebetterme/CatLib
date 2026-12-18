# On the braid group representations coming from weakly group-theoretical fusion categories

Jason Green and Dmitri Nikshych · [arXiv:1911.02633](https://arxiv.org/abs/1911.02633) · [Main.lean](Main.lean) · [axiom checks](../../Tests/GreenNikshychBraidImages.lean)

## Theorem 7.2

[IsWeaklyGroupTheoreticalFusion.propertyF](../../CatLib/FusionCategory/Braid/WeaklyGroupTheoretical.lean) proves that for every object X and every n the image of the Artin braid group on X to the n-th tensor power is finite. The base field is algebraically closed of characteristic zero. The field and Hom types live in the same universe, with objects one universe higher. The center version requires no braiding on the original fusion category.

## Proof route

1. [Diagonal descent](../../CatLib/FusionCategory/Braid/Diagonal.lean) detects the braid action on the diagonal summands of an exterior tensor square. The map taking a vector to its tensor square has fibers of size at most two. [Restriction to supported summands](../../CatLib/FusionCategory/Braid/CenterDescent.lean) makes this argument work for centers. The [integral part of the square](../../CatLib/FusionCategory/Braid/IntegralDescent.lean) contains each diagonal simple pair, by weak integrality.
2. For an integral center, choose a Tannakian subcategory of largest dimension and de-equivariantize. The [integral case of Natale’s result](../../CatLib/FusionCategory/Grading/IntegralCore.lean) would give a nontrivial characteristic Tannakian subcategory of any nonpointed neutral component. [Lifting it](../../CatLib/FusionCategory/Grading/LiftCore.lean) would contradict maximality. The proof of this step includes [descent along a nilpotent tower](../../CatLib/FusionCategory/Grading/PerfectTower.lean).
3. Two [central lifts](../../CatLib/FusionCategory/Braid/CrossedCenter.lean) provide [projectors indexed by pairs of neutral simples](../../CatLib/FusionCategory/Braid/CrossedBlocks.lean). Their double braiding has distinct rows. A sufficiently large invariant isotropic family of these projectors implies [group-theoreticality](../../CatLib/FusionCategory/Braid/StableBlocks.lean).
4. Take [eight equal-degree copies](../../CatLib/FusionCategory/Braid/EightCopies.lean). A [four-square identity](../../CatLib/GroupTheory/FourSquaresPairing.lean) gives an isotropic graph invariant under every simultaneous automorphism of the labels. The group-theoretical case of [Etingof, Rowell and Witherspoon](../P20070309_Etingof_Rowell_Witherspoon_BraidImages/README.md) applies. Three diagonal descents give finiteness on the original center, then the [reversed central lift](../../CatLib/FusionCategory/Braid/Gauging.lean) gives finiteness on the gauging.

This proof uses Proposition 3.10’s reduction only for the integral case. It bypasses the separate statements of Propositions 6.4 and 7.1 and the determinant argument for the scalar kernel. The explicit Tambara–Yamagami matrices in §8 are outside the reader.
