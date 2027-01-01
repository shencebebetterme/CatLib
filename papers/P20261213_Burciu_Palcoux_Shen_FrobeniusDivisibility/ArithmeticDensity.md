# A three-point criterion for the two universal tests

The [main theorem](WeightedProof.md) and the
[quasi-unipotent integrality theorem](QuasiRigid.md) are unconditional.
This note concerns the remaining generality of
[PentagonTests and RemainingBoundary](../../CatLib/FusionCategory/Frobenius/OrderedTests.lean).
The reduction and the Hecke eigenvalue bound below are proved in Lean.
The required bound on **Galois** traces in arbitrary rank remains open
in this formalization.

## The question over a finite field

For every odd prime $\ell$, take arbitrarily large primes $p\ne\ell$.
For the chosen pair require the following statement over every finite
field $k$ of characteristic $p$. Write $q=\#k$ and let
$E=\overline{\mathbb F_\ell((t))}$.

A [ThreePointSystem](../../CatLib/FusionCategory/Frobenius/Deformation/SimpleTraces.lean) consists of an irreducible geometric system
$\rho$ of rank $n\ge 3$ over $E$ on the three-punctured line with finite
determinant and an arithmetic comparison $S$ of determinant one.
The definition specifies the integral model through its matrix
coefficients, the prime-to-$p$ quotient, the three peripheral conditions
and a lift $\beta$ fixing the coordinate and acting by $q$-th powers on
constants. $S$ implements conjugation by $\beta$.

For each such system, can one find a finite exceptional set of places
and a bound $b$ such that, for every $m$, at most $b$ different values
of

$$
  \operatorname{tr}((\rho(g) S^m)^{-1})
$$

occur when $g\beta^m$ is an [arithmetic Frobenius](../../CatLib/FusionCategory/Frobenius/Deformation/ClosedPointTest.lean) at a
nonexceptional place of degree $m$? The inverse puts the trace in
geometric Frobenius convention. The bound can depend on the system.
The set of values may change with $m$.

This is [BoundedTraces](../../CatLib/FusionCategory/Frobenius/Deformation/DegreeSamples.lean) with the quantifiers just described.
[Gln.ordered_of_bounded](../../integrations/gln/SameDegreeDensity.lean) deduces the ordered forms and boundary
conclusions. [Gln.all_lengths_of_bounded](../../integrations/gln/SameDegreeDensity.lean) gives the intermediate
arithmetic actions at every length at least five. In particular,
[ArithmeticOrdered.pentagon and remaining_boundary](../../CatLib/FusionCategory/Frobenius/Deformation/UniversalSections.lean) give the
individual tests. The same file gives a simultaneous choice of sections.

## Why a bound per degree suffices

A finite tuple of geometric Galois elements can be approximated by
Frobenius lifts of **one common degree**, avoiding any finite list of
places. The [constant-field twist](../../integrations/gln/GeometricTwists.lean) in a finite Galois quotient
leads to a [common progression](../../integrations/gln/ChebotarevDegrees.lean) of degrees on which all the
requested classes occur for large enough indices.
[Lifting](../../integrations/gln/PrescribedFrobenius.lean) and [same_degree_density](../../integrations/gln/SameDegreeDensity.lean) supply the simultaneous
approximation in the absolute Galois group.

For an intertwiner $T$, the [projective trace](../../CatLib/FusionCategory/Frobenius/Deformation/ProjectiveTrace.lean)
$\operatorname{tr}(T)^n/\det(T)$ is insensitive to a scalar change
of $T$. The finite determinant and the bound above bound its number of
values at any one degree. If more distinct projective values occurred
on the geometric group, [separation](../../CatLib/FusionCategory/Frobenius/Deformation/SeparatedValues.lean) would give a neighborhood
of a finite tuple in which they remain distinct. Simultaneous density
would contradict the bound. [finite_of_bounded](../../CatLib/FusionCategory/Frobenius/Deformation/DegreeSamples.lean) concludes that
the geometric image is finite. The proof uses the adic model and
irreducibility. No extension of $\rho$ to a continuous linear
representation of the full arithmetic group is required as input.

## A sufficient automorphic statement

[Modular.WeakMatches](../../integrations/gln/WeakMatching.lean) asks for one nonzero automorphic function
over $E$, of some positive rank and some fixed level, such that its
first unramified Hecke eigenvalue outside a finite set is the displayed
trace times a nonzero scalar depending only on the degree. There is
no condition on constant terms or the central character. The rank can
differ from $n$. The existence of this function is a **hypothesis**.

[Modular.eigenvalue_bound](../../integrations/gln/HeckeValueBound.lean) proves the required bound per degree
on the automorphic side over any extension of $\mathbb F_\ell$ for a
function field of characteristic different from $\ell$.

1. Apply all prime-field linear functionals to the values of the
   function. [An eigenvalue is determined](../../CatLib/FusionCategory/Frobenius/Deformation/ScalarColumns.lean) by the resulting
   column of tested Hecke translates, provided a test is nonzero on
   at least one member of the family.
2. For a family of cusp forms, [[md6|finite representatives and
   translations by the center]] bound the number of columns at a
   fixed degree. The translation may vary with the degree.
3. Otherwise take a nonzero [constant term](../../integrations/gln/ConstantTermBlocks.lean) and apply
   [induction on rank](../../integrations/gln/HeckeInduction.lean) to each block. The [[md5|first Hecke
   operator on the constant term]] is a sum of two operators on
   smaller ranks with a factor depending on the degree. The proof
   descends GLN's complex identity through
   [finite averages](../../integrations/gln/ConstantTermReduction.lean) whose denominators are invertible mod
   $\ell$.

Thus [Modular.weak_ordered](../../integrations/gln/WeakMatching.lean) takes the matching hypothesis
directly. GLN's characteristic-zero correspondence cannot be applied
to $E$ simply by changing the coefficient field.

## Returning to complex coefficients

The [arithmetic tower](../../integrations/gln/ThreePointFiniteness.lean) supplies the actions simultaneously at all
lengths and the three-point comparison for every positive iterate.
A failure of a finite-dimensional cohomology test produces a
[local deformation](../../CatLib/FusionCategory/Frobenius/Deformation/DeformTests.lean). A motion preserving the residual system
then gives a [fixed curve](../../CatLib/FusionCategory/Frobenius/Deformation/FixedSystems.lean) of characteristic $\ell$ with
infinite image. The [tower reduction](../../CatLib/FusionCategory/Frobenius/Deformation/TestingTower.lean) passes to the punctured
line. [Finite orbits of simple constituents](../../CatLib/FusionCategory/Frobenius/Deformation/FiniteOrbit.lean),
[the two-dimensional case](../../CatLib/FusionCategory/Frobenius/Deformation/BinaryImage.lean) and [trace separation](../../CatLib/FusionCategory/Frobenius/Deformation/TraceCriterion.lean) reduce
the contradiction to the stated higher-rank simple systems.

Finally, [finite direct sums](../../CatLib/FusionCategory/Frobenius/Deformation/Simultaneous.lean) handle any finite set of
compatibility conditions together. [The common section](../../CatLib/FusionCategory/Frobenius/Deformation/UniversalSections.lean)
therefore works for every semisimple system in the tests, including
the same primitive on all five faces. For the unconditional families
and alternative criteria see [Ordered cohomology](OrderedCohomology.md).
