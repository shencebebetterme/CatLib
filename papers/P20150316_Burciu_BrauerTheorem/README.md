# On an analogue of a Brauer theorem for fusion categories

Sebastian Burciu, [arXiv:1503.04601v1](https://arxiv.org/abs/1503.04601v1), 16 March 2015. [Lean reader](Main.lean) · [Independent client](../../Tests/BrauerCriterion.lean)

## Definition 3.7 and Theorem 3.9

An object has trivial character kernel when the Frobenius–Perron character is the only complex ring character taking the Frobenius–Perron value on it. Assume the Grothendieck ring is commutative.

* [Based rings](../../CatLib/FusionRing/BrauerCriterion.lean). The proof isolates the weight of the dimension character in the coefficient formula by subtracting successive moments. Each basis element occurs in a power of degree strictly less than the number of distinct character values on the generator.
* [Fusion categories](../../CatLib/FusionCategory/Grading/BrauerCriterion.lean). Every simple object embeds in a tensor power of degree below the rank. This implies generation as a tensor subcategory. The input object may be reducible.

Theorem 3.9 in v1 says “any other object”. Its proof tests simple constituents. For example, an invertible generator of a pointed cyclic category has simple powers, so two copies of the unit cannot embed in any one power. For arbitrary objects, `embeds_sum` gives a monomorphism into a finite direct sum of bounded powers, with repetitions allowed.

## Proposition 3.14 and Section 4

* [Powers and generators](../../CatLib/FusionCategory/Grading/GeneratorIndex.lean). Generating the tensor subcategory is equivalent to reaching all simple objects by ordinary powers. Proposition 3.14 follows for arbitrary generators without commutativity. Combined with Theorem 3.9 this gives `trivialKernel_iff_tensorGenerator`.
* [Spectrum](../../CatLib/FusionRing/Grading/PeripheralSpectrum.lean). `tensorIndex` counts distinct complex eigenvalues of left multiplication on the spectral circle. A maximizing eigenfunctional achieves the dimension bound at the unit and hence on all [constituents of powers](../../CatLib/FusionRing/Grading/PowerSupport.lean).
* [Imprimitivity](../../CatLib/FusionRing/Grading/ImprimitivityIndex.lean). For a generating basis element, peripheral phases are exactly the roots of unity of order dividing the order of its universal degree. This counts the eigenvalues and proves the congruence for powers with a common constituent.
* [Theorems 4.1 and 4.2, Corollary 4.4](../../CatLib/FusionCategory/Grading/GeneratorIndex.lean). For a faithful simple object, `indexEquiv` identifies the cyclic group of order the spectral index with the universal group. It sends the standard generator to the degree of the object. The index divides the least positive tensor return.

The index results use the faithful simple case in the abstract. For a simple object generating a proper subcategory they apply inside that subcategory. This reader does not compare spectra across the inclusion or cover the center of an object and the Hopf algebra applications.

## Check

```sh
lake build papers.P20150316_Burciu_BrauerTheorem.Main
lake env lean -DautoImplicit=false Tests/BrauerCriterion.lean
```
