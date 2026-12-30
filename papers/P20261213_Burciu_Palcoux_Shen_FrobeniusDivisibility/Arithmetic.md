# Configuration spaces and the companion argument in §4

[Lean reader](Main.lean) · [Main proof guide](README.md) · [Esnault–Groechenig, §§2–3](https://arxiv.org/pdf/1711.06436)

The entry point is `Palcoux.theorem11_standard_of_companions`.
It proves the same universally quantified divisibility statement as
`theorem11_standard_of_remaining`. Its arithmetic hypothesis is
[`Sphere.PeriodicCompanions`](../../CatLib/FusionCategory/Frobenius/CompanionReduction.lean).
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

## What the finite-field step uses

The [specialization input](../../CatLib/FusionCategory/Frobenius/CompanionReduction.lean)
is simultaneous for a fixed rank, coloring and common period. The arithmetic
group is compact. The geometric group maps into it with normal image closure
and the indicated local powers die. At the source place one asks for an
arithmetic extension of each admissible representation. At the requested
place one asks for a continuous companion with finite determinant and
semisimple geometric restriction. The two sets of arithmetic traces agree
on dense tests including the Frobenius elements used for point counts and
their inverses.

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

The construction of a suitable specialization, the existence of the
finite-field companions and the comparison with the two Betti spaces in the
trace formula still require proofs. The counting argument does not provide
these geometric data.

## Checks

The [configuration client](../../Tests/FrobeniusConfiguration.lean) checks
the orientation and singleton cases. The [arithmetic client](../../Tests/FrobeniusArithmetic.lean)
checks finiteness and the implication to the configuration input.
Both reject axioms outside the usual Lean foundations.
