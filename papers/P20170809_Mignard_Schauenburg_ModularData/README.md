# Modular categories are not determined by their modular data

Michaël Mignard and Peter Schauenburg, [arXiv:1708.02796](https://arxiv.org/abs/1708.02796).
The [Lean reader](Main.lean) collects the statements. The
[regression tests](../../Tests/MignardSchauenburg.lean) apply the resulting comparisons.

## Results

* [`exists_order55`](../../CatLib/Modular/MignardSchauenburg.lean)
  uses the semidirect product of the cyclic groups of orders 11 and 5.
  Its action is multiplication by 3. Two normalized associators give twisted
  doubles of rank 49. A single permutation preserves the two matrices, yet
  there is no complex-linear braided equivalence between the representation
  categories.
* [`exists_family`](../../CatLib/Modular/MignardSchauenburg.lean) produces
  any prescribed finite number of such examples for one group, with
  pairwise matching modular data and pairwise inequivalence. The group
  can vary with the requested family size.
* [`finite_fiber`](../../CatLib/FusionCategory/Finiteness/ModularDataFiber.lean)
  follows from braided rank finiteness. The
  [application to the examples](../../CatLib/FusionCategory/Finiteness/ModularDataMultiplicity.lean)
  proves that the map on positive braided classes fails to be injective
  at rank 49 and that the finite fiber sizes are unbounded as rank varies.

## Proof and conventions

The [matrix calculation](../../upstream/quantum-topology/Canon/Lemmas/TensorCat/MignardSchauenburg/OrderFiftyFive.lean)
and [family construction](../../upstream/quantum-topology/Canon/TensorCat/SameModularData/Proofs.lean)
are adapted from quantum-topology R1102–1103. In the family the cocycles
are inflated from a cyclic quotient with exponents `(i + 1)²`.
The category on homogeneous basis vectors is compared with CatLib's
[twisted graded spaces](../../CatLib/QuantumTopology/VecG.lean) by checking
the associator on three degree lines. This retains the original cocycle.
[Positivity](../../CatLib/QuantumTopology/TwistedCenter.lean) identifies
the twists after passing to the centers.

CatLib's [categorical comparison](../../CatLib/Modular/DataEquiv.lean) uses
the unnormalized positive Hopf link, the twist scalar and a marked vacuum.
The vacuum is forced by positivity and orthogonality. The
[twisted-double label comparison](../../CatLib/Models/GradedVec/Twist/DoubleData.lean)
uses the projective character formulas with S divided by the group order.
It recovers dimensions, right-module tensor multiplicities and the
Verlinde sums under the same permutation. Through `SMatrixEquiv.rules`
and `SMatrixEquiv.centralizer` one can also compare fusion subcategories
and their Müger centralizers.
