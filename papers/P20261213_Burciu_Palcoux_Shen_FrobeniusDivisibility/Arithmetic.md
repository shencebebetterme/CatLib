# Configuration spaces and the companion argument in §4

[Lean reader](Main.lean) · [Main proof guide](README.md) · [Esnault–Groechenig, §§2–3](https://arxiv.org/pdf/1711.06436)

The entry point is `Palcoux.theorem11_standard_of_finite_fields`.
It proves the same universally quantified divisibility statement as
`theorem11_standard_of_remaining`. Its arithmetic hypothesis is
[`Sphere.PeriodicFiniteFields`](../../CatLib/FusionCategory/Frobenius/FiniteFieldReduction.lean).
The three other hypotheses on center braid blocks, the pentagon and
higher boundary restrictions are unchanged. The general theorem remains conditional.

## From configurations to disk words

For a coloring of the labels, quotient the injective tuples in the complex
plane by the permutations preserving the coloring. Both maps in the tower
from ordered to colored to unordered configurations are
[coverings](../../CatLib/BraidGroup/Configuration/Intermediate.lean).
The [fundamental group calculation](../../CatLib/BraidGroup/Configuration/IntermediateGroup.lean)
identifies the colored group with the inverse image of the color permutations
under the endpoint map. This gives [a classifying space](../../CatLib/FusionCategory/Frobenius/ColoredConfiguration.lean)
for the paper's stabilizer. The equivalence `configurationBraids` uses path
multiplication from left to right. The ordinary fundamental group equivalence
`monodromyBraids` includes inversion.

For a consecutive interval of labels the counterclockwise half turn has the
[positive reversal word](../../CatLib/BraidGroup/Configuration/BlockReversal.lean).
Its square is the [recursive interval twist](../../CatLib/FusionCategory/Frobenius/IntervalGarside.lean).
A continuous [motion of the center and points](../../CatLib/BraidGroup/Configuration/ClusterTransport.lean)
takes any separated cluster to this case. Thus
[`Motion.disk_iff_round`](../../CatLib/FusionCategory/Frobenius/ConfigurationTwists.lean)
identifies the disk twists after forgetting labels, allowing every base path.
Only the cluster size and the permutation of the connecting braid are
needed to cover the colored conjugacy classes. In particular a representation
periodic on individual twists has one common period.

The cluster construction adapts [two arguments from constantterm/gln](../../LICENSES/gln/README.md).
CatLib checks the resulting statements in its own Artin presentation.

## A finite family of characters

Fix a finitely generated group, a complex vector space of finite dimension,
a set of peripheral elements and a positive exponent for each. A representation
is parabolically rigid if an endomorphism cocycle that is a coboundary at
each peripheral element is a global coboundary.

[`External.rigidCharacters_finite`](../../CatLib/FusionCategory/Frobenius/FiniteRigidCharacters.lean)
proves that only finitely many such characters satisfy the prescribed power
relations. This statement allows infinitely many peripheral elements.

1. Suppose infinitely many distinct characters occur. Choose representations
   and take the algebra of their matrix entries as functions on the family.
   A finite set of group generators gives a finite set of algebra generators.
2. Choose an infinite subfamily with [maximal vanishing ideal](../../CatLib/FusionCategory/Frobenius/IrreducibleFamily.lean).
   Its coordinate algebra is a domain. A nonconstant function admits a
   nonzero derivative in the function field. [Clearing denominators](../../CatLib/FusionCategory/Frobenius/CharacterDerivations.lean)
   on the algebra generators gives a derivation on the coordinate ring.
3. Differentiate the [matrix identities](../../CatLib/FusionCategory/Frobenius/CharacterFamily.lean)
   and evaluate at each representation. The logarithmic derivative is a
   [cocycle](../../CatLib/FusionCategory/Frobenius/CharacterTangent.lean) whose
   periods vanish on the prescribed powers. Rigidity makes every matrix
   variation a commutator. All traces therefore have zero derivative,
   contradicting distinctness.

## Choosing the coefficient fields

Every finite place of the trace field is [realized](../../CatLib/FusionCategory/Frobenius/AdicEmbeddings.lean)
by an isomorphism from ℂ to an algebraic closure of ℚₚ. First lift the place
to a finite normal closure. Conjugate the prime picked out by an arbitrary
p-adic embedding to the lifted prime. Then [extend the embedding](../../CatLib/FusionCategory/Frobenius/PadicCoefficients.lean)
over the trace field using transcendence bases. The p-adic unit ball cuts
out precisely the valuation ring in the trace field.

At the source [every sufficiently large prime](../../CatLib/FusionCategory/Frobenius/AdicFamily.lean)
works for every admissible representation simultaneously. The denominator
bound on a character works for all its traces, and there are only finitely
many characters. At the target, `integral_of_padic` needs specialization
only at rational primes dividing the chosen denominator.

## From the discrete group to arithmetic monodromy

Impose the common power relation on the peripheral elements and take the
[profinite completion](../../CatLib/FusionCategory/Frobenius/PowerCompletion.lean).
An admissible representation at a good auxiliary prime extends continuously
to that group. The proof uses the trace pairing to bound its coefficients
and encloses the image in a [compact matrix group](../../CatLib/FusionCategory/Frobenius/CompactMatrices.lean)
over a finite extension of the coefficient field.

Choose an arbitrarily large reduction characteristic q. The input includes
a continuous quotient onto a profinite group B with an automorphism
representing Frobenius. On an open subgroup containing the kernel, every
continuous map to a finite group of order prime to q must factor through
the quotient. This is the [comparison on covers](../../CatLib/FusionCategory/Frobenius/CoverComparison.lean).
Two consequences enter the proof.

* All finitely many source characters [descend](../../CatLib/FusionCategory/Frobenius/ReductionDescent.lean)
  once q avoids their residual primes. Frobenius permutes a finite family
  of geometric characters. The [factorial of the family size](../../CatLib/FusionCategory/Frobenius/FrobeniusPeriod.lean)
  gives a common iterate fixing each one. An intertwiner of determinant one
  has [bounded powers](../../CatLib/FusionCategory/Frobenius/BoundedNormalizer.lean)
  and extends to the profinite completion of ℤ. This constructs the
  [arithmetic representations](../../CatLib/FusionCategory/Frobenius/ArithmeticDescent.lean).
* For either coefficient prime different from q, pullback gives an
  [isomorphism](../../CatLib/FusionCategory/Frobenius/AdicCohomology.lean)
  between continuous first cohomology of B and the parabolic kernel on
  the original group. The commutant is preserved by density.

## From curves to a companion

Suppose curves through each pair of forward Frobenius tests surject on
the arithmetic group, and traces at the target place are uniformly close
to the rank on tests sufficiently near the identity. On each curve use
the [function-field statement](../../CatLib/FusionCategory/Frobenius/CurvePlaces.lean)
for Frobenius roots and purity. The [matrix conversion](../../CatLib/FusionCategory/Frobenius/AdicMatrices.lean)
and [common coefficient field](../../CatLib/FusionCategory/Frobenius/ArithmeticCoefficients.lean)
verify the hypotheses on the source. The conversion uses the inverse of
the arithmetic Frobenius element and covers every positive power.

[Drinfeld's gluing argument, §§3–4](https://arxiv.org/pdf/1007.4004)
uses two kinds of control. The congruences force the semisimplification
on one curve to kill the kernel. A [uniform trace estimate](../../CatLib/FusionCategory/Frobenius/UniformCosetTrace.lean)
then compares different lifts of two nearby tests. CatLib proves
[descent and agreement](../../CatLib/FusionCategory/Frobenius/CurveCompanions.lean)
on the entire set of tests. Agreement of all positive power traces gives
[equal characteristic polynomials](../../CatLib/FusionCategory/Frobenius/PowerCharacters.lean)
and hence inverse traces and finite determinant. The restriction to the
geometric group is [semisimple](../../CatLib/FusionCategory/Frobenius/GeometricRestriction.lean).

The congruence near the identity also follows from a
[tower of projections](../../CatLib/FusionCategory/Frobenius/FiberTower.lean).
Assume a companion at the base, lifts on each curve fiber comparing a
point to the section, and a number field containing the forward traces.
[Each fiber](../../CatLib/FusionCategory/Frobenius/FiberCongruence.lean)
gives a bound on its traces. The number field puts them in one compact
ball. At most the square of the rank many translates suffice to
[test a trace congruence](../../CatLib/FusionCategory/Frobenius/TraceNeighborhood.lean).
The resulting bound on the index and finite generation of the geometric
fiber yield one neighborhood valid on all fibers. Induction along the
sections gives the required congruence.

### One number field for the traces

[Absolute purity](../../CatLib/FusionCategory/Frobenius/CurvePlaces.lean)
bounds the complex conjugates of each Frobenius root under all field
automorphisms. This gives algebraicity. Assume the finite point lists
see every forward test up to conjugation. To obtain a
[common number field](../../CatLib/FusionCategory/Frobenius/ForwardTraceField.lean),
it suffices to show that a conjugate trace function cannot first differ
from the original in arbitrarily large degree. This uses the bounded
degree argument of [Esnault and Kerz, §6](https://arxiv.org/pdf/1208.0128).

For a point of degree m+b take a curve also passing through an auxiliary
point of fixed degree b with nonzero trace. Compare the
[Rankin–Selberg moments](../../CatLib/FusionCategory/Frobenius/RankinMoments.lean)
of the system paired with its dual, before and after conjugating the
first factor. Their degree m sums agree. The diagonal poles contribute
at least q^m in absolute value. If the number of reciprocal zeros grows
at most linearly in m and their norms are at most √q, the mixed sum must
also have a pole. Its twist is trivial both in degree b and in degree m,
so the two traces agree in degree m+b. `FiberTests.of_estimates` combines
these estimates with the tower of curve lifts.

## From weights to integrality

The [weight input](../../CatLib/FusionCategory/Frobenius/ArithmeticWeights.lean)
is required only for semisimple, pure systems of weight zero with finite
determinant on the arithmetic group. It concerns continuous cohomology of B.
The previous comparison turns it into a statement about the discrete group.

The [trace formula input](../../CatLib/FusionCategory/Frobenius/CompanionWeights.lean)
for each place describes the point sums for the endomorphism system. The
highest two radii have opposite signs and multiplicities given by
[the commutant and the parabolic cohomology](../../CatLib/FusionCategory/Frobenius/LowWeightSpaces.lean).
For a smooth variety of dimension d over a field with q elements the
intended radii are q^d and q^(d−1/2). Lower terms can cancel.
[Interpolation](../../CatLib/FusionCategory/Frobenius/FrobeniusSums.lean) proves equality
of the two multiplicities from the positive moments. This proves geometric
irreducibility and rigidity of the companion.

[Separation](../../CatLib/FusionCategory/Frobenius/CharacterSeparation.lean) uses the
distinction between the geometric subgroup and the arithmetic group. Equal
geometric characters give an intertwiner that works on the topological
closure of the image. The possible scalar discrepancies on the
arithmetic group form a finite set by Schur's lemma and finite determinant.
Excluding the closed sets for nonidentity scalars gives an open neighborhood
of the geometric image where traces agree. Density transfers equality back
to the source, using each coefficient topology separately.

The resulting injection on the finite character set is a permutation.
[Compactness](../../CatLib/FusionCategory/Frobenius/CharacterCounting.lean) gives a uniform
bound on the traces of powers at the target place. A power of a rational
integer of norm less than one supplies the required multiplier in the
trace field. This yields `Sphere.PeriodicLocalBounds` and hence
`Sphere.ConfigurationIntegrality`.

## Remaining arithmetic input

A proof for the actual configurations must still produce the comparison
on covers, the Frobenius automorphism, the curves through pairs, the
congruences near the identity and the weighted point sums. The ordinary
CatLib build also takes the function-field root theorem on those curves
as a hypothesis. `theorem11_standard_of_companions` remains available
for a proof that supplies the [arithmetic companions](../../CatLib/FusionCategory/Frobenius/CompanionReduction.lean)
and the discrete trace formula directly.

## Checks

The [configuration client](../../Tests/FrobeniusConfiguration.lean) checks
the orientation and singleton cases. The [arithmetic client](../../Tests/FrobeniusArithmetic.lean)
checks finiteness and the implication to the configuration input.
The [descent client](../../Tests/FrobeniusDescent.lean) checks the common
Frobenius power and cohomology comparison. The [curve client](../../Tests/FrobeniusCurves.lean)
checks gluing and the full implication from special fibers to integrality.
All four reject axioms outside the usual Lean foundations.
