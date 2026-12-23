# The core of a weakly group-theoretical braided fusion category

Sonia Natale · [arXiv:1704.03523](https://arxiv.org/abs/1704.03523) · [Main.lean](Main.lean) · [axiom checks](../../Tests/NataleCore.lean)

## Theorem 1.1

[core_classification](../../CatLib/FusionCategory/Core/Core.lean) starts with any maximal Tannakian subcategory presented by a fully faithful braided tensor functor from Rep(G). It constructs the crossed grading on the de-equivariantization, identifies the objects of the neutral component with the local modules, and supplies a braided equivalence from the original category to the equivariantization. Maximality is by inclusion. [present](../../CatLib/FusionCategory/Core/Solvability.lean) supplies a presentation of any Tannakian subcategory.

Over any algebraically closed field of characteristic zero the neutral component is pointed or splits as the Deligne product of a pointed weakly anisotropic factor and an Ising factor. The pointed alternative absorbs the unit factor Vec. [IsingSplittingOver](../../CatLib/FusionCategory/Core/Classification.lean) puts the pointed factor first and specifies the nondegenerate Ising factor by dimension four and nonpointedness. For the nonintegral case the field and Hom spaces are small and objects live in Type 1. See the [Ising recognition theorem](../../CatLib/FusionCategory/Grading/TambaraYamagamiClassification.lean).

[core](../../CatLib/FusionCategory/Core/Recovery.lean) proves weak anisotropy, weak group-theoreticality and pointedness in the integral case over any algebraically closed field of characteristic zero. The field, finite group and Hom types share a universe and the objects live one universe higher.

### The pointed factor in Theorem 4.2

The [opening paragraph of the proof](https://arxiv.org/pdf/1704.03523#page=15) identifies the pointed factor D with the centralizer of the pointed part of the Ising factor I. That centralizer also contains the Ising fermion, since it centralizes itself. The identification therefore does not justify invariance of D.

The [Lean proof](../../CatLib/FusionCategory/Core/FermionAnisotropy.lean) allows symmetries to move D. Projecting along the fermion preserves the monodromy pairing. For a nontrivial characteristic Tannakian subgroup in D, the [metric group argument](../../CatLib/GroupTheory/IsotropicOrbit.lean) gives a nonidentity label whose projected orbit stays in that subgroup. Self-braiding detects any extra fermion, so the entire ambient orbit stays there as well. [Intersecting all translates](../../CatLib/FusionCategory/Core/WholeOrbit.lean) then contradicts weak anisotropy.

## Other results

- [Theorem 5.1](../../CatLib/FusionCategory/Core/Solvability.lean) gives the equivalence between solvability of the category, solvability of some maximal Tannakian subcategory, and solvability of every Tannakian subcategory. [Corollary 5.2](../../CatLib/FusionCategory/Core/Condensation.lean) applies the group-order criterion to square divisors of the global Frobenius–Perron dimension. [Corollary 5.4](../../CatLib/FusionCategory/PrimeDegrees/Burnside.lean) proves solvability for a product of two prime powers and a square-free factor.
- [Proposition 5.3](../../CatLib/FusionCategory/PrimeDegrees/Burnside.lean) proves solvability for a nondegenerate weakly integral category when each integral simple has dimension pᵃqᵇ. The exponents can vary with the simple. [Corollary 5.5](../../CatLib/FusionCategory/Core/PointedCore.lean) gives a pointed weakly anisotropic core at every maximal Tannakian subcategory under the integral and global dimension hypotheses.
- [Theorem 5.6](../../CatLib/FusionCategory/Core/SMatrix.lean) transfers solvability from D to a weakly group-theoretical braided C given a unit-preserving bijection matching the S-matrices of their centers. The spherical structures witnessing the comparison may be arbitrary. [SMatrixEquiv](../../CatLib/Modular/SMatrixEquiv.lean) recovers tensor multiplicities by invertibility and tests the centralizer against a whole fusion subcategory. The proof lifts a maximal Tannakian subcategory of C into its center and transfers it to a symmetric subcategory of the solvable center of D.
- [Solvability from representation rules](../../CatLib/Models/FiniteGroupRepresentations/RulesSolvable.lean) supplies the finite-group step in Theorem 5.6. For a minimal normal subgroup N of a nontrivial solvable group H, transfer Rep(H/N) to the other representation category. [Inflation](../../CatLib/Models/FiniteGroupRepresentations/Inflation.lean) identifies the transferred subcategory with Rep(G/K) for its common kernel K. The dimensions give |K| = |N|, a prime power, and the quotient categories have matching fusion rules. Induction gives solvability of G/K.
- [Theorem 1.2](../../CatLib/FusionCategory/Core/SmallDimensions.lean) proves that an integral nondegenerate braided category with all simple dimensions at most two is group-theoretical. A common stabilizer and the Drinfeld trace first give nilpotence.

These results use algebraically closed fields of characteristic zero. The degree argument in Proposition 5.3 uses small fields and Hom spaces, with objects in Type 1. Theorem 5.6 allows the field and Hom spaces to share any universe, with objects one universe higher.

## The finite-group step in Proposition 5.3

The [paper](https://arxiv.org/pdf/1704.03523#page=18) invokes Itô–Michler. The Lean argument uses the grading after de-equivariantization by Rep(G). In any faithful grading of a weakly integral category, [the degrees supporting integral simples](../../CatLib/FusionCategory/PrimeDegrees/IntegralSupport.lean) form a subgroup containing all squares and hence the derived subgroup. For a simple of degree x, [equivariance makes the multiplicities in each conjugate degree add up to the same number](../../CatLib/FusionCategory/PrimeDegrees/Conjugacy.lean). Thus the class size of x divides an integral simple dimension upstairs whenever x belongs to the derived subgroup.

[Counting fixed points](../../CatLib/GroupTheory/ConjugacyPrimes.lean) on Sylow subgroups now shows that the derived subgroup modulo its center has order divisible only by p and q. Burnside’s two-prime theorem gives solvability of G. The [local modules inherit the degree restriction](../../CatLib/FusionCategory/PrimeDegrees/SupportReduction.lean), so induction applies after condensation.
