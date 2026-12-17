# On an analogue of a Brauer theorem for fusion categories

Sebastian Burciu, [arXiv:1503.04601v1](https://arxiv.org/abs/1503.04601v1), 16 March 2015. [Lean reader](Main.lean) · [Independent client](../../Tests/BrauerCriterion.lean)

## Definition 3.7 and Theorem 3.9

An object has trivial character kernel when the Frobenius–Perron character is the only complex ring character taking the Frobenius–Perron value on it. Assume the Grothendieck ring is commutative.

* [Based rings](../../CatLib/FusionRing/BrauerCriterion.lean). The proof isolates the weight of the dimension character in the coefficient formula by subtracting successive moments. Each basis element occurs in a power of degree strictly less than the number of distinct character values on the generator.
* [Fusion categories](../../CatLib/FusionCategory/Grading/BrauerCriterion.lean). Every simple object embeds in a tensor power of degree below the rank. This implies generation as a tensor subcategory. The input object may be reducible.

Theorem 3.9 in v1 says “any other object”. Its proof tests simple constituents. For example, an invertible generator of a pointed cyclic category has simple powers, so two copies of the unit cannot embed in any one power. For arbitrary objects, `embeds_sum` gives a monomorphism into a finite direct sum of bounded powers, with repetitions allowed.

## Remaining coverage

The index and universal grading results in Section 4 are in progress.

## Check

```sh
lake build papers.P20150316_Burciu_BrauerTheorem.Main
lake env lean -DautoImplicit=false Tests/BrauerCriterion.lean
```
