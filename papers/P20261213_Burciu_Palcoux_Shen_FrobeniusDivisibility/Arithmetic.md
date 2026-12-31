# Configuration spaces and the companion argument in §4

[Lean reader](Main.lean) · [Main proof guide](README.md) · [From weights to Theorem 1.1](WeightedProof.md) · [Ordered cohomology](OrderedCohomology.md) · [Esnault–Groechenig, §§2–3](https://arxiv.org/pdf/1711.06436)

The [optional gln build](../../integrations/gln/README.md#reproduce) proves
[`Gln.configuration_integrality`](../../integrations/gln/ConfigurationIntegrality.lean)
without any hypotheses. This is the entire statement
[`Sphere.ConfigurationIntegrality`](../../CatLib/FusionCategory/Frobenius/Configuration.lean).
An irreducible complex representation of a colored braid group with finite
determinant, finite orders on disk twists and parabolic rigidity has a
stable finitely generated abelian subgroup spanning the representation.

[Three-strand semisimplicity](../../integrations/gln/CenterBraids.lean)
also holds without additional assumptions. The [proof](#three-strands-from-a-marked-frobenius)
uses a different application of gln's results on Galois actions and weights.
The [ordered action](../../integrations/gln/OrderedWeights.lean)
then gives [compatible primitives](WeightedProof.md) for all markings
of the diagonal, proving the pentagon and detection needed in §4.
[`Gln.theorem11_intrinsic`](../../integrations/gln/FrobeniusDivisibility.lean)
gives all three ratios of Theorem 1.1 without further conditions, in
arbitrary universes. The arithmetic proof constructs the companions,
compares cohomology and establishes [comparison on covers](#comparison-on-covers).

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

### A specified model and its Galois action

Write t for the residue prime. In the [prime-to-t quotient](../../CatLib/FusionCategory/Frobenius/PrimeToQuotient.lean),
divide by the closed normal subgroup generated by pro-t elements.
[Lifting primary elements](../../CatLib/FusionCategory/Frobenius/PrimaryLift.lean)
proves that the result has only prime-to-t finite quotients. Comparison
holds on all open subgroups containing the kernel. The
[meridian quotient](../../CatLib/FusionCategory/Frobenius/AwayCompletion.lean)
is generated by exactly the indicated powers up to closed normal closure.
The [tame kernel argument](../../CatLib/FusionCategory/Frobenius/TameKernel.lean)
also allows wild inertia in the calculation of geometric cocycles.

Choose a [place](../../CatLib/FusionCategory/Frobenius/CompletedPlace.lean)
identifying ℂ with the completed algebraic closure of ℚₜ.
[LocalFrobenius](../../integrations/gln/LocalFrobenius.lean) gives an isometric
automorphism inducing the t-th power on the residue field.
Retain both the cyclotomic character and the action on the tripod in
[gln's construction of the Teichmüller pair](../../integrations/gln/TeichmullerPairs.lean).
The [braid action](../../integrations/gln/BraidAction.lean) retains the
central full twist. It fixes the endpoint permutation. Consequently, when
a prefix twist is conjugated by an arbitrary braid b, the new conjugator
u(b)b⁻¹ is [pure](../../integrations/gln/BraidPermutation.lean). This
gives the needed conjugacy in the [colored subgroup](../../integrations/gln/ColoredAction.lean).

On the prime-to-t completion, the character acts by the
[t-th power on each marked disk](../../integrations/gln/BraidFrobenius.lean),
up to conjugacy. This [descends](../../CatLib/FusionCategory/Frobenius/PowerAutomorphism.lean)
to the quotient imposing the power relations. The actions on the two
groups give an [arithmetic square](../../CatLib/FusionCategory/Frobenius/MarkedFrobenius.lean)
over every extension of the constant field.
[`Braids.marked_models`](../../integrations/gln/LocalModels.lean) proves
existence at every prime for all ranks and colorings.

## From curves to a companion

Suppose we have surjective test curves and traces at the target place
are uniformly close to the rank on tests sufficiently near the identity.
On each curve use
the [function-field statement](../../CatLib/FusionCategory/Frobenius/CurvePlaces.lean)
for Frobenius roots and purity. The [matrix conversion](../../CatLib/FusionCategory/Frobenius/AdicMatrices.lean)
and [common coefficient field](../../CatLib/FusionCategory/Frobenius/ArithmeticCoefficients.lean)
verify the hypotheses on the source. The conversion uses the inverse of
the arithmetic Frobenius element and covers every positive power.

[Drinfeld's gluing argument, §§3–4](https://arxiv.org/pdf/1007.4004)
uses two kinds of control. The congruences force the semisimplification
on one curve to kill the kernel. A [uniform trace estimate](../../CatLib/FusionCategory/Frobenius/UniformCosetTrace.lean)
then compares different lifts of two nearby tests. It suffices to join
each of them to the same auxiliary test in the same open coset. Each
comparison costs at most half the desired tolerance.

The [finite lists of classes](../../CatLib/FusionCategory/Frobenius/PointClasses.lean)
are compatible with raising Frobenius to powers under extension of the
constant field. Choose a large exponent congruent to one modulo the
order of the finite quotient. This places the auxiliary test in the
specified coset and above both degree thresholds. The
[same curves](../../integrations/gln/Slicing.lean) as in the trace-field
argument below now supply both comparisons. Conjugate representatives
lift along the surjective map of each curve. CatLib proves
[descent and agreement](../../CatLib/FusionCategory/Frobenius/CurveCompanions.lean)
on the entire set of tests. Agreement of all positive power traces gives
[equal characteristic polynomials](../../CatLib/FusionCategory/Frobenius/PowerCharacters.lean)
and hence inverse traces and finite determinant. The restriction to the
geometric group is [semisimple](../../CatLib/FusionCategory/Frobenius/GeometricRestriction.lean).

### Curves chosen for each finite quotient

The [finite version](../../integrations/gln/FiniteSlicing.lean) drops
surjectivity. Prescribe an open normal subgroup N before choosing
a curve. Require surjectivity only modulo N. The threshold on the
degree of the second point and the constant in the linear bound on
complexity may now depend on N. The inertia bound is needed only
after projection to the group carrying the source.

Choose one [finite quotient](../../CatLib/FusionCategory/Frobenius/QuotientTests.lean)
on which approximating a basis of the matrix algebra preserves
nondegeneracy of the trace pairing. Intersect its kernel with each
new N to keep the source irreducible on every curve used for the
argument. This gives both Rankin estimates, purity and the unit
condition. For the uniform estimate lift the conjugators only modulo N.

The resulting function on the dense set of Frobenius classes
[extends continuously](../../CatLib/FusionCategory/Frobenius/TraceExtension.lean)
using the completion of a single number field at the target place.
For any two finite tuples of group elements the matrix of traces of
their pairwise products has rank at most the square of the dimension.
Indeed this holds on each curve and passes to the limit over N. On
one curve the pairing has full rank by irreducibility of the companion.
Using the corresponding basis and adjoining one row and one column
[recovers a multiplicative representation](../../CatLib/FusionCategory/Frobenius/TraceReconstruction.lean)
on the whole group. This proves
[gluing](../../CatLib/FusionCategory/Frobenius/FiniteCurveGluing.lean)
without a curve mapping onto the fundamental group.

### Forcing finite quotients by interpolation

In the [open model](../../integrations/gln/OpenBraidTests.lean) the
cohomological comparison already provides enough curves to prove
[density](../../integrations/gln/TowerDensity.lean). The tower starts with a
point and the positive powers of its arithmetic Frobenius, or with
a curve and all its good places. The former gives density by
procyclicity and the latter by Chebotarev. At each base test the
closure of the images of the vertical points contains the entire
fiber by Chebotarev on that curve. Openness of the projection gives
density on the total space.

There is also a [direct proof on affine charts](../../integrations/gln/AffineChebotarev.lean)
using the higher-dimensional Chebotarev theorem in gln. A nonzero
defining polynomial suffices to get a point over some finite extension.
Two lifts of the generic point are [conjugate by a field automorphism](../../CatLib/FusionCategory/Frobenius/GenericSpecialization.lean),
so the generic Galois group maps onto every unramified quotient.
Restricting the residue map to the normalization gives the Frobenius
equation used in the point lists. Thus the forward tests are dense
on every such quotient, independently of both towers.

By density, choose a test in every conjugacy class of a given finite
quotient, and raise each to a power preserving its class so that the
degrees are pairwise distinct and larger than the degree of the first
prescribed point. A subgroup meeting all conjugacy classes is the
whole group by [Burnside's lemma on its cosets](../../CatLib/FusionCategory/Frobenius/FiniteConjugacy.lean).
Hence [interpolation](../../integrations/gln/Interpolation.lean) of
one point in each of finitely many distinct degrees suffices. A cost
linear in the sum of these degrees suffices for the Rankin estimate
because the extra points are fixed as the last degree tends to infinity.

In particular, [`Gln.affine_system`](../../integrations/gln/AffineSystems.lean)
works for any continuous irreducible system with finite determinant
and bounded prime-to-characteristic inertia on such a quotient.
The forward traces lie in one number field, and the roots are
absolutely pure of weight zero and units at each other coefficient
place away from the characteristic. For a companion on this group
`Gln.affine_glue` needs just the additional trace congruence near one.

### The colored chart over a finite field

The coordinates are the nonleading coefficients of one monic polynomial
per color. Its degree is the multiplicity of that color. The excluded
polynomial D is the resultant of the product and its derivative.
[The chart](../../CatLib/FusionCategory/Frobenius/ColoredCoordinates.lean)
has n coordinates. A tuple maps into the open exactly when the entries
are distinct. The fibers on tuples are the orbits of color-preserving
permutations. Over an algebraically closed field every point lifts.
Over a finite field we include all separable products, including factors
which do not split there.

For the [arithmetic group of this open](../../CatLib/FusionCategory/Frobenius/NormalExtension.lean),
start with the Galois group of the fraction field and the integral
closure of the coordinate ring in a separable closure. Kill the
stabilizers of all geometric points above the open. The group acts
transitively on lifts of a point. To see this, adjoin variables indexed
by the elements of the integral closure. Fix their values to be the
images under one lift. [Conjugacy of kernels](../../CatLib/FusionCategory/Frobenius/GeometricLifts.lean)
then gives simultaneous equality on the whole ring.

At a [field-valued point](../../CatLib/FusionCategory/Frobenius/AffineSpecialization.lean)
the action on the lift gives a continuous homomorphism from the
absolute Galois group. For a finite field, the inverse of a lift of
the cardinality power gives [geometric Frobenius](../../CatLib/FusionCategory/Frobenius/AffineFrobenius.lean).
Enlarging the field raises its class to the extension degree. Use
[one entry per rational point](../../CatLib/FusionCategory/Frobenius/AffinePoints.lean)
over each finite extension.
Choose a primitive element of each prescribed extension. Their minimal
polynomials have pairwise different degrees. [Chinese remaindering](../../CatLib/FusionCategory/Frobenius/AffineInterpolation.lean)
gives a polynomial vector f of degree below the sum of the degrees.
Evaluation at any prescribed point shows D(f) is nonzero. Its degree
is bounded by the total degree of D times this sum. On the rational
function field [the punctures](../../integrations/gln/PolynomialCuts.lean)
consist of infinity and the prime divisors of D(f). Their degree sum
minus two is at most the degree of D(f). This proves the required
complexity bound for [polynomial maps](../../integrations/gln/PolynomialLines.lean).
For this arithmetic group [the pullbacks exist](../../integrations/gln/FinitePlaces.lean).
Apply the field construction to the generic point of the polynomial
curve. At a good finite place, [integrality](../../CatLib/FusionCategory/Frobenius/AffineResidues.lean)
lets us reduce the lift. Inertia acts trivially and the reduced
Frobenius agrees with the class at the interpolated point. In the
[quotient imposing r-th powers](../../CatLib/FusionCategory/Frobenius/AffineRamification.lean)
of valuation inertia, the orders divide r at every omitted place,
including infinity. This gives finite tame inertia for r prime to the
characteristic. Identifying these maps on the marked braid groups is
a separate step.

The [absolute Galois group of the finite field](../../CatLib/FusionCategory/Frobenius/FiniteFieldDegree.lean)
is identified with the profinite integers by sending the generator to
arithmetic Frobenius. Its fixed field proves surjectivity and the finite
extensions of all degrees prove injectivity. The action on constants
[defines the degree on both quotients](../../CatLib/FusionCategory/Frobenius/AffineDegree.lean).
It kills valuation inertia and gives degree −d on the geometric
Frobenius class of a point listed over the degree-d extension.
A continuous map on the geometric kernel
[extends over the field of constants](../../CatLib/FusionCategory/Frobenius/FrobeniusExtension.lean)
once conjugation by a single lift of Frobenius agrees with the target
action up to an inner automorphism.

#### Ordering the roots

Choose an [ordering over the generic point](../../CatLib/FusionCategory/Frobenius/GenericRoots.lean)
in the normalization. [The action on the roots](../../CatLib/FusionCategory/Frobenius/RootAction.lean)
kills the inertia at all points where D is nonzero. Its image is the
whole group of color-preserving permutations. Indeed, the generic
tuple of indeterminates proves that the roots are algebraically
independent. [Every labeled tuple lifts](../../CatLib/FusionCategory/Frobenius/OrderedCoordinates.lean),
so transitivity on lifts of the coefficients realizes all permutations.
A split point supplies a Frobenius lift fixing the labels, hence the
geometric subgroup has the same image if the field has at least n elements.

The [fixed ring of the kernel](../../CatLib/FusionCategory/Frobenius/OrderedExtension.lean)
is precisely the polynomial ring in the roots. For a kernel invariant,
sum its translates over the finite quotient. For each nonidentity
permutation choose a polynomial it moves. A product of differences
[isolates the identity term](../../CatLib/FusionCategory/Frobenius/SubgroupInvariants.lean)
in a linear combination of these sums. This puts the invariant in the
fraction field, and integral closedness finishes the argument.

[The ordering subgroup](../../CatLib/FusionCategory/Frobenius/OrderedSubgroup.lean)
is open and its inertia relations agree with those downstairs. The
preimage of the colored Frobenius classes is [exactly the ordered
classes in each degree](../../CatLib/FusionCategory/Frobenius/OrderedPoints.lean).
This remains true on quotients retaining the permutation action. The
proof uses a [residue equation](../../CatLib/FusionCategory/Frobenius/AffineOccurrences.lean)
that is stable under conjugation.

When the residue characteristic t is greater than n, the permutation
action survives any geometric comparison whose kernel is generated by
point inertia and elements of pro-t order. The kernel of the induced
arithmetic homomorphism therefore fixes the labels too. On the
[image of the ordered subgroup](../../CatLib/FusionCategory/Frobenius/OrderedQuotient.lean)
we can use the Frobenius classes calculated directly on the ordered
chart.

#### Rational branches

At a rational branch, it suffices that inertia contain a conjugate of
the prescribed meridian. [Chebotarev and finite constant extensions](../../integrations/gln/GaloisDegree.lean)
determine the projection to the profinite integers at *every* place
from the degrees on the open. We can therefore [supply the Frobenius
lift](../../integrations/gln/BranchTests.lean) even at an omitted place.

Here is a weaker local condition that suffices. Choose n distinct
nonzero slopes in the ground field. For a subset containing two or
more labels, [multiply the corresponding roots by X](../../CatLib/FusionCategory/Frobenius/CollisionLine.lean)
and leave the other roots constant. The tuple at one is injective,
and at zero each difference within the subset is cX for some nonzero c.
For each of the finitely many nontrivial disk classes, ask for such a
subset on which the inertia image is contained in the closed procyclic
group generated by a conjugate of the mark with a lift fixing the labels.

For every prime ℓ different from t, the [fixed-root valuation theorem](../../integrations/gln/LocalKummer.lean)
of gln implies that some inertia element moves an ℓ-th root of cX.
[Lift that element](../../CatLib/FusionCategory/Frobenius/GeometricInertia.lean)
to the geometric group. The comparison kernel
[fixes the roots of the corresponding difference](../../CatLib/FusionCategory/Frobenius/KummerDescent.lean),
and the ℓ-th power of the proposed generator fixes them too. Thus for each such prime the inertia image contains an element
[outside the subgroup of ℓ-th powers](../../integrations/gln/Transverse.lean).
A [finite quotient argument](../../CatLib/FusionCategory/Frobenius/ProcyclicTest.lean)
now gives the whole procyclic group.
[Specialization up to conjugation](../../integrations/gln/CollisionBranches.lean)
gives the required branch on the colored chart.

For arbitrary valuation inertia we ask that elements fixing all labels
map into the closure of products of commuting disk twists. Taking the
factorial power fixes every label. The projection imposing the r-th
powers of the meridians then [kills the n!r-th power](../../CatLib/FusionCategory/Frobenius/CollisionInertia.lean)
of every inertia element. This order bound is prime to t for t greater
than n and r.

### Imposing the meridian powers

[The construction on an open group](../../integrations/gln/OpenCompanions.lean)
allows us to choose the curves and prove the congruences before
imposing the powers. Suppose each meridian occurs, up to conjugacy,
in the image of inertia on a punctured curve. Assume that the inertia
of its map to the quotient has bounded exponent at the finitely many
punctures. Frobenius on the rest of this curve gives tests in the
open group. The local comparison below then
[kills the same inertia relations](../../integrations/gln/InertiaDescent.lean)
in the glued companion. The arithmetic projection is surjective and
its [kernel](../../CatLib/FusionCategory/Frobenius/ArithmeticKernel.lean)
is the closed normal subgroup generated by the geometric meridian
powers. This proves descent. We may also work directly on the
quotient if the tower for congruences is available there.

A [single rational branch](../../integrations/gln/DiskCurves.lean)
can verify both the inertia relation and the boundary test for
rigidity. Take a punctured curve with the specified meridian in the
image of inertia and an arithmetic lift of Frobenius of degree one
at the same puncture. In gln the difference between Frobenius
conjugation and the residue-cardinality power lies in wild inertia.
Its image is in the geometric group, so it vanishes by the
prime-to-t property. Decomposing the lift against the fixed arithmetic
section gives the conjugator. The boundary weight theorem applies at
that puncture.

### Congruences on fibers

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

### A trace congruence at the generic point

There is also a [proof on the generic Galois group](../../integrations/gln/GenericCongruence.lean)
of any principal affine open over a finite field. It assumes a continuous
system with bounded, tame orders of inertia on curves. Its pure Frobenius
classes have unit eigenvalues at the target place and their traces there
lie in one totally bounded set.

Suppose Frobenius elements tend to the identity along an ultrafilter.
Their residue field actions eventually fix the reduction of each
integral function. Thus in the limit they fix an
[algebraically closed field of parameters](../../CatLib/FusionCategory/Frobenius/EvaluationParameters.lean)
containing the point coordinates. Join each point to a fixed one by
[a line](../../CatLib/FusionCategory/Frobenius/SegmentParameters.lean).
The roots of the equation for the excluded hypersurface on that line
give the extra marks. They too have limit values in this field.

At fixed precision the traces on all curve companions admit
[finite quotients of bounded order](../../integrations/gln/BoundedSystem.lean).
For covers of the line of bounded degree and with the prescribed tame
ramification, the [power equations](../../CatLib/FusionCategory/Frobenius/SimultaneousResidues.lean)
for evaluations admit a uniform test on finitely many samples.
The [divisor argument](../../integrations/gln/FrobeniusOnLines.lean)
and [arithmetic descent](../../integrations/gln/LineCongruence.lean)
then compare the traces at the two endpoints. At the fixed endpoint
the [degree is eventually divisible](../../CatLib/FusionCategory/Frobenius/LimitDegrees.lean)
by every prescribed positive integer. The unit eigenvalues give the
congruence with the rank.

### Extending the congruence across the open

The generic group may have finite quotients ramified at points of
the open. To [descend the estimate](../../integrations/gln/AffineCongruence.lean)
to its unramified quotient, fix a precision. Choose a finite quotient Q
controlling traces near the identity in the generic group. Shrink to
a nonempty principal open E where Q is unramified. The
[uniform coset estimate](../../CatLib/FusionCategory/Frobenius/UniformCosetTrace.lean)
and Chebotarev show that a curve companion has congruent traces
on any two elements having conjugate images in Q, provided the
[curve maps onto Q](../../integrations/gln/CurvePrecision.lean).

Choose such a curve through two specified points of E of different
degrees by [interpolation](../../CatLib/FusionCategory/Frobenius/CurveSamples.lean).
For equal degrees, compare both to a third point of higher degree in
the same conjugacy class. This assigns a [trace residue](../../integrations/gln/CurveTraceClasses.lean)
to each element of Q. The translations preserving all residues form
a [normal subgroup](../../CatLib/FusionCategory/Frobenius/TraceClasses.lean).
By density, the residues agree with the companion on every curve mapping
onto Q. In particular the subgroup contains the image of inertia at
every point of such a curve over the original open.

The [curve criterion](../../integrations/gln/FullCurves.lean) proves that
the quotient by this subgroup is unramified over the original open.
Here is the local argument. For a function on the normalization
fixed by the subgroup, separability gives an
[equation](../../CatLib/FusionCategory/Frobenius/SeparableEquation.lean)
expressing it in terms of its t-power iterates, with a denominator
on the base. Use curves whose coordinates are prescribed powers of
the parameter plus high t-powers. They can meet all the Frobenius
classes of Q while also passing through any fixed geometric point.
At the latter point [ramification index one](../../integrations/gln/ArcIndex.lean)
gives a uniformizer. [Taylor expansion](../../integrations/gln/ArcTests.lean)
then controls the coefficients of each additive arc. Testing the
[denominators](../../CatLib/FusionCategory/Frobenius/CurveDenominators.lean)
gives regularity on the original open. These
[arcs separate](../../CatLib/FusionCategory/Frobenius/ArcUnramified.lean)
functions on the normalization, so point inertia fixes every invariant.

Finally take a curve through the desired point, which may lie outside
E. Its [companion](../../integrations/gln/CurveWitness.lean) still has
the prescribed characteristic polynomial there. The
[descended quotient](../../integrations/gln/TraceDescent.lean) therefore
controls traces at every point of the original open.
[`Gln.affine_companion`](../../integrations/gln/AffineCompanion.lean)
constructs a companion for every irreducible continuous system with
finite determinant and a common prime-to-t bound on inertia orders
on curves. The companion has the same bound.

### Sections at punctures

The [tangential version](../../integrations/gln/TangentialTower.lean)
allows the comparison point of each fiber to lie over a puncture.
First [pass to a cover](../../integrations/gln/FrobeniusCover.lean)
which kills the bounded inertia of the source representation and
retains the specified lift of Frobenius. On the cover the source is
unramified everywhere. Transfer there and compare on a dense set of
good Frobenius elements. This gives [agreement on the entire fiber](../../integrations/gln/RamifiedFrobenius.lean)
at the original lift, including purity. The argument does not
replace the fiber by its inertia invariants.

The [lift to the fiber group](../../integrations/gln/PunctureLifts.lean)
therefore compares the two traces even when the section misses the
open curve. At the start the common number field places all forward
traces at the new prime in a compact set. By density and continuity
the traces on each fiber group stay in this set. We can now carry
[the same bound](../../CatLib/FusionCategory/Frobenius/TangentCongruence.lean)
through the induction along with purity and the unit condition.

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

### Ramification at the punctures

On the curves for the degree estimate, allow a common bound r on the
orders of inertia at the missing places, prime to the characteristic.
The [functional equation](../../integrations/gln/InertiaSums.lean)
recovers the total degree of the missing factors. Indeed, for a pure
system the roots of these factors have norm at most one. Comparing
signed multiplicities at z and q / conjugate(z) therefore determines
the local contribution from the open L-function. For two systems
agreeing there this gives [equality of sums](../../integrations/gln/InertiaRanks.lean)
of dimensions of inertia invariants, weighted by residue degrees.

To get the relations at each place, twist both systems by the
[regular representation](../../CatLib/FusionCategory/Frobenius/RegularTwist.lean)
of a finite quotient. Choose the quotient so that its kernel contains
the kernel of the source representation and has no
[nonidentity image of order dividing r](../../CatLib/FusionCategory/Frobenius/TorsionCover.lean).
Evaluation on orbit representatives gives an
[upper bound](../../CatLib/FusionCategory/Frobenius/InertiaDetector.lean)
on the twisted invariant dimension. Equality means that inertia in
the kernel of the quotient acts trivially. The source attains every
bound, so the target does too. Thus the target kills
[all the same inertia relations](../../integrations/gln/InertiaTransfer.lean).
The comparison works for reducible systems and does not require r to
be coprime to either coefficient prime.

This proves [tameness](../../integrations/gln/FiniteTame.lean) for the
conjugate used in the moment calculation. The [tame Euler formula](../../integrations/gln/Euler.lean)
reduces its degree estimate to the constant system. Applying the Hecke
calculation to the trivial character gives
[2g − 2 + ∑ deg(v)](../../integrations/gln/ZetaGenus.lean)
for the excess of reciprocal zeros over poles, with v ranging over
the punctures. Only this geometric quantity needs a linear bound.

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

For the [rigidity reduction](../../CatLib/FusionCategory/Frobenius/RigidFiber.lean)
one can separate the irreducibility question from the weight input.
[Arithmetic irreducibility](../../integrations/gln/Irreducible.lean) follows
by restricting to a surjective curve. A nonzero endomorphism commuting
with the geometric subgroup and spanning a Frobenius eigenline gives
a [self twist](../../CatLib/FusionCategory/Frobenius/CyclicRestriction.lean).
Traces rule out a nontrivial twist. This proves geometric irreducibility.

It now suffices to preserve rigidity for these simple systems. Even an
[asymptotic expansion](../../CatLib/FusionCategory/Frobenius/SimpleWeights.lean)
with an error of order o(q^((d−1/2)m)) in degree m suffices. Use
[shifted power sums](../../CatLib/FusionCategory/Frobenius/MomentError.lean)
to interpolate on the two circles. The second multiplicity need only
vanish exactly when the system is rigid.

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

## The curve trace formula

On an affine curve the [optional proof](../../integrations/gln/TraceFormula.lean)
applies the cocycle trace theorem of gln. The arithmetic map can land
in a larger group. Its geometric restriction presents a group M as
the quotient by the closed normal subgroup generated by inertia off a
nonempty finite set. [Cocycle descent](../../CatLib/FusionCategory/Frobenius/CocycleDescent.lean)
and the [semilinear coordinates](../../CatLib/FusionCategory/Frobenius/VectorPlace.lean)
give an [equivalence](../../integrations/gln/CurveCocycles.lean)
with the cocycle space in gln.

For a continuous system with coefficients in a finite extension of
the adic field, the [action on cohomology](../../CatLib/FusionCategory/Frobenius/CohomologyAction.lean)
gives the arithmetic Frobenius trace on H⁰ minus the trace on H¹.
Multiplying by r q^m gives the sum in absolute degree rm, where the
constant field has size q = p^r. In these conventions the point test
uses the inverse of geometric Frobenius.

[Comparing positive powers](../../integrations/gln/CurveComparison.lean)
on a single curve identifies the two alternating spectra, even for
systems of different dimensions. For the endomorphisms of a
geometrically irreducible system the H⁰ polynomial is X − 1. Cancelling
it proves [equality of the H¹ polynomials](../../integrations/gln/CurveRigidity.lean)
and hence preservation of rigidity on the full geometric group of the
open curve. The extension to higher dimensions needs a further argument.

For a [weight-zero system](../../integrations/gln/FiberWeights.lean)
the eigenvalues on the geometric invariants have norm one. To bound
the rest, split off these invariants on a
[linear complement](../../CatLib/FusionCategory/Frobenius/GeometricQuotient.lean)
using the quotient action. The [zeta function](../../integrations/gln/CurveZeta.lean)
contributes a pole at q. The [bound for zeros](../../integrations/gln/MixedBounds.lean)
allows arbitrary constant twists and uses just one good point. In the
[trace expansion](../../CatLib/FusionCategory/Frobenius/CurveExpansion.lean)
these facts give q ‖z‖² ≤ R² on H¹ when the eigenvalues at that point
of degree d have norm at most R^d. Thus [the curve comparison](../../integrations/gln/CurveWeights.lean)
recovers H⁰ and H¹ separately in the pure case. With mixed weights it
still recovers all eigenvalues of norm ≥ R on H⁰, including multiplicities.

## A tower of fibrations

For a [geometric extension](../../CatLib/FusionCategory/Frobenius/FiberGroup.lean)
with fiber M, total group B and base Q, assume a continuous section.
For coefficients V with a B-equivariant projection to the M-fixed
space, [inflation and restriction](../../CatLib/FusionCategory/Frobenius/FiberExact.lean)
give a short exact sequence

  0 → H¹(Q, Vᴹ) → H¹(B, V) → H¹(M, V)ᴮ → 0.

The [extension of a cocycle](../../CatLib/FusionCategory/Frobenius/ExtensionCocycle.lean)
specifies its coboundary on M and its projection to Vᴹ. This is
continuous at the coefficient place. In the endomorphism case, the
[trace pairing](../../CatLib/FusionCategory/Frobenius/InvariantProjections.lean)
on the commutant of a normal subgroup is nondegenerate by semisimplicity.
This gives the required projection. [Projections descend](../../CatLib/FusionCategory/Frobenius/FiberBase.lean)
for the next step of the tower.

The [arithmetic extension](../../CatLib/FusionCategory/Frobenius/FiberSequence.lean)
has the same fiber. The section is only geometric. Both maps in the
sequence [commute with Frobenius](../../CatLib/FusionCategory/Frobenius/FiberMaps.lean),
so the two [root multisets add](../../CatLib/FusionCategory/Frobenius/FiberSpectra.lean).
The [finite coefficient field argument](../../CatLib/FusionCategory/Frobenius/CompactCoefficients.lean)
works for arbitrary compact groups. A countable set of matrices is
dense in the image. Krasner's lemma puts each matrix in one of the
fields generated by the entries of these approximations. Baire category
and compactness give a common finite extension.

At a [base point of degree d](../../integrations/gln/PointCurves.lean),
the [vertical curve](../../integrations/gln/VerticalFamily.lean)
has constant field of size q^d. A point of relative degree m on that
curve enters the total space with degree dm. For a pure system the
fiber comparison gives matching polynomials on Vᴹ and on H¹(M, V).
The former is pure and the latter has eigenvalues of norm at most
q^(−d/2). To treat the latter in the exact sequence we need the
largest eigenvalues on geometric invariants for mixed systems on
the base.

For coefficients bounded by R^n at degree n, the
[normalized point sums](../../integrations/gln/CurveMoments.lean)
compute the power traces on Vᴹ minus those on H¹(M, V). At a
degree-d base point the bounds on these two spaces are R^d and
(R/√q)^d. [Sum on the base](../../integrations/gln/VerticalMoments.lean)
by induction. Taking invariants twice gives the
[total invariant space](../../CatLib/FusionCategory/Frobenius/FiberFixed.lean).
All corrections from first cohomology have strictly smaller radius.
The resulting [signed power sums](../../CatLib/FusionCategory/Frobenius/LeadingTerms.lean)
therefore determine every invariant eigenvalue of norm R, including
multiplicities. The additive map from point traces to these sums is
the same at both coefficient places.

Apply this to the H¹ of the fibers with R = 1/√q, and use the pure
comparison by induction on Vᴹ. Together these
[prove equality](../../integrations/gln/CohomologyTower.lean)
of the ordinary H¹ spectra of norm at least 1/√q for matching pure
systems in such a tower. No horizontal test curves are required.

### Shrinking the chart

Forgetting a single root need not be well-defined on the colored
configuration space. One can instead shrink the affine chart in the
coefficient coordinates and project there. The
[`shrink` step](../../integrations/gln/CohomologyTower.lean)
permits this at any stage of a tower.

Suppose the geometric group on a smaller open surjects onto the original
one, with kernel generated as a closed normal subgroup by extra loops
and elements of pro-p order. For each extra loop x use a Frobenius
over a degree-n point of the original open acting by x ↦ x^(q^n).
Inflation embeds H¹. If a class is a Frobenius eigenvector of eigenvalue
λ **modulo the image**, its [value on x](../../CatLib/FusionCategory/Frobenius/RelativeInertia.lean)
is either zero or a local eigenvector of eigenvalue (qλ)^n. The reason
is that both inflated classes and coboundaries vanish on x. Purity
forces ‖λ‖ = 1/q in the second case. For ‖λ‖ ≥ 1/√q the class
therefore vanishes on all the generators, so it already came from
the original group. Inducting on the length of a Jordan chain
[identifies the generalized eigenspaces](../../CatLib/FusionCategory/Frobenius/LeadingRestriction.lean).
This gives [descent of the comparison](../../CatLib/FusionCategory/Frobenius/ShrinkComparison.lean)
with multiplicities. In degree zero the invariant spaces are unchanged.
For density the induction shows that the closure of the tests contains
every geometric coset over a positive power of Frobenius, a property
preserved by the surjection.

## From the open group to the quotient

Write B for the open geometric group and Q for its quotient by the closed
normal subgroup generated by r-th powers of meridians. For an arithmetic
lift a, suppose conjugation sends x to b x^q b⁻¹ for each meridian x.
The corresponding boundary Frobenius is b⁻¹a. Pull a pure endomorphism
system back from Q. If a Frobenius eigenclass with eigenvalue λ has
[nonzero residue](../../CatLib/FusionCategory/Frobenius/BoundaryEigenvalues.lean)
at x^r, then qλ is an eigenvalue on that fiber. Purity there gives
‖λ‖ = 1/q. Hence all eigenclasses of norm at least 1/√q
[descend](../../CatLib/FusionCategory/Frobenius/PowerQuotientWeights.lean)
to Q. When the source is rigid on Q, the leading spectrum on B is empty.
The tower comparison and injectivity of inflation give the
[same exclusion on Q](../../CatLib/FusionCategory/Frobenius/OpenRigidity.lean)
for the target.

For this step only the source needs to be pure at b⁻¹a. The
[boundary weight theorem](../../integrations/gln/BoundaryWeights.lean)
allows such tests to come from the omitted places of another curve.
Suppose the inertia image there has bounded exponent. Take a finite
quotient detecting torsion of that exponent in the representation.
After raising Frobenius to the order of the finite quotient it fixes
all cosets. Each eigenvector then [lifts by evaluation](../../CatLib/FusionCategory/Frobenius/InertiaWeights.lean)
to an eigenvector in the inertia invariants of the regular twist.
The gln bound on the local factor gives norm at most one. The determinant
has finite order, so every norm is one. This works for any Frobenius
lift and can be iterated along several boundary strata.

It remains to show that any nonzero deformation on Q would have precisely
the excluded weight. A [second test](../../CatLib/FusionCategory/Frobenius/SphereDetection.lean)
uses a punctured sphere surjecting on Q with finite-order meridians in Q.
The [sphere presentation](../../CatLib/FusionCategory/Frobenius/SpherePresentation.lean)
allows arbitrary cocycle values on the free meridians. The final puncture
is represented, up to inversion, by their ordered product. For a nonzero
parabolic class z and a perfect invariant pairing β, there is a parabolic
cocycle w for which

```
b(gh) − b(g) − b(h) = β(z(g), g w(h))
```

has no solution vanishing on the meridian powers. The
[nondegeneracy proof](../../CatLib/FusionCategory/Frobenius/SphereDuality.lean)
uses an extension of the coefficient space by a line. If a pure scalar
residue cannot be attained at the last puncture, a linear functional
annihilating all possible residues is invariant. The functional then
expresses z as a coboundary.

[Transporting the obstruction by Frobenius](../../CatLib/FusionCategory/Frobenius/CupFrobenius.lean)
gives [qλ as an eigenvalue of inverse Frobenius](../../CatLib/FusionCategory/Frobenius/ParabolicSpectrum.lean)
for a parabolic eigenclass with eigenvalue λ. Apply the
[curve upper bound](../../integrations/gln/SphereWeights.lean) to both λ
and 1/(qλ). This forces ‖λ‖ = 1/√q. For the adjoint system the
[trace form](../../CatLib/FusionCategory/Frobenius/AdjointSpectra.lean)
is perfect and invariant, and eigenvalues are pairwise ratios.
[Combining the two tests](../../CatLib/FusionCategory/Frobenius/PowerRigidity.lean)
proves rigidity on Q. The two Frobenius lifts need only agree modulo Q.

### Detection using one geometric point

There is also a calculation on arbitrary finite covers of a curve.
[CurveResidues](../../integrations/gln/CurveResidues.lean) works with any
open subgroup of the arithmetic Galois group. On its geometric subgroup
kill every inertia group except at one geometric point. The result
uses gln's [free pro-ℓ tower](../../integrations/gln/TowerResidues.lean)
and its [character relations](../../integrations/gln/SectionResidues.lean)
both on the base and after a cyclic cover. The other points above the
same base place still count as separate points.

Suppose the coefficient action reduces to the identity. If a linear
form annihilating the residues were not invariant, normalize its
[differences](../../CatLib/FusionCategory/Frobenius/DualReduction.lean)
to get a nonzero character modulo ℓ. In its cyclic cover prescribe
opposite residues on sheets zero and one. [Summing over the sheets](../../CatLib/FusionCategory/Frobenius/CyclicCup.lean)
gives a character whose cup product with the original one has a
primitive with nonzero residue. [Lift that character](../../CatLib/FusionCategory/Frobenius/EllCocycles.lean)
to a vector cocycle on free generators. Apply the linear form and
subtract an additive character matching it on the generators.
The [resulting primitive](../../CatLib/FusionCategory/Frobenius/ResidueSpanning.lean)
would have zero residue, a contradiction.

For a nonzero eigenclass of eigenvalue λ, apply this to its
[extension of coefficients](../../CatLib/FusionCategory/Frobenius/OneResidue.lean).
The residue map supplies an eigenclass for inverse Frobenius of
eigenvalue qλ. An ordinary upper bound on the cover then gives the
[lower bound](../../CatLib/FusionCategory/Frobenius/ResidueDuality.lean)
q |λ|² ≥ 1.

[CurveDuality](../../integrations/gln/CurveDuality.lean) proves both
bounds for a self-dual pure system on a function field with a rational
puncture. Require bounded inertia on the extension defined by the
class. [Pass to a finite cover](../../CatLib/FusionCategory/Frobenius/SmallExtension.lean)
that kills this inertia and makes both actions small. The
[wild error](../../integrations/gln/InertiaPowers.lean) in the
Frobenius action is primary of residue characteristic and disappears
in the [cocycle calculation](../../CatLib/FusionCategory/Frobenius/ResiduePowers.lean).
For the upper bound [twist by the regular representation](../../integrations/gln/CoverWeights.lean)
of the arithmetic quotient. A power of Frobenius then acts on the
chosen component, even when the cover acquires more constants.
[Restriction and descent](../../CatLib/FusionCategory/Frobenius/CoverDuality.lean)
give q |λ|² = 1 on the original curve.
[Tests/FrobeniusResidues.lean](../../Tests/FrobeniusResidues.lean)
checks the ordinary declarations and their axioms.

### Choosing the curve after the eigenclass

The colored chart does not need the additional sphere test. Suppose
a continuous cocycle z for an action ρ has nonzero class. Take a
[basis of the span](../../CatLib/FusionCategory/Frobenius/FiniteSpan.lean)
of the pairs (ρ(g) − 1, z(g)) consisting of actual samples. Perturb
the chosen elements in small cosets. The determinant in dual coordinates
remains nonzero. If one vector solved the coboundary equations for all
the perturbed samples it would solve them for the entire span. Thus one
finite quotient [detects the eigenclass](../../CatLib/FusionCategory/Frobenius/FiniteDetection.lean).

[Enlarge the arithmetic quotient](../../CatLib/FusionCategory/Frobenius/GeometricCosets.lean)
so the degrees that map to zero kill every element of the original
finite quotient by exponentiation. Use [polynomial interpolation](../../integrations/gln/LineDetection.lean)
to hit this larger quotient. For each desired geometric coset,
[Chebotarev on the curve](../../integrations/gln/GaloisCosets.lean)
supplies a Frobenius there. Divide by the corresponding power of
Frobenius at infinity to get a geometric element in the desired coset.
The pulled back class now contradicts the strict upper bound by
[the middle weight theorem](../../integrations/gln/DetectingCurves.lean).
This works one class at a time.

### Relations visible on curves

There is also a way to use the same generators for descent and rigidity.
Suppose the geometric kernel is topologically normally generated by
elements of inertia on curves, with the degree at each puncture given by
its residue field. The [degree calculation](../../integrations/gln/InertiaRelations.lean)
for polynomial curves uses only the degrees of ordinary points.
At a puncture, conjugation by a Frobenius lift acts by the expected
power modulo wild inertia. The [residue argument](../../CatLib/FusionCategory/Frobenius/WildResidues.lean)
works with this error term. It is enough that the error has pro-t
order, since the coefficients have characteristic zero and residue
characteristic different from t. This gives both
[descent of the companion and transfer of rigidity](../../integrations/gln/CurveKernels.lean)
without imposing a prime-to-t restriction on every finite quotient of
the open group. The cohomology tower and the detecting curves enter
only the rigidity argument.

### Defining the quotient by inertia on curves

The [open chart](../../CatLib/FusionCategory/Frobenius/OpenChart.lean)
gives another choice of group for the comparison. Take the kernel
of the degree homomorphism on the arithmetic group of the open.
For every [curve](../../CatLib/FusionCategory/Frobenius/CurveInertia.lean)
mapping generically to this open, take every inertia element that
preserves the ordering. Impose its r-th power as a relation. This
includes points at infinity and curves defined over finite extensions.
Given the induced action of Frobenius, the
[arithmetic projection](../../CatLib/FusionCategory/Frobenius/ChartAction.lean)
is surjective. The bound on inertia is n! r, since taking an n!-th
power first removes the permutation.

A [curve specialization](../../integrations/gln/CurveSpecialization.lean)
is good away from finitely many places. The functions giving the
coordinates are regular there and the divisor has valuation zero.
At any other place the [absolute degree](../../CatLib/FusionCategory/Frobenius/ResidueDegrees.lean)
still follows from the residual action on algebraic constants.
This supplies the [puncture tests](../../integrations/gln/CurvePunctures.lean)
for every generator. The [curve tests](../../integrations/gln/ChartCurves.lean)
include both interpolation and detection. On the ordered cover,
the [restricted map](../../CatLib/FusionCategory/Frobenius/OrderedCurves.lean)
factors through the fixed quotient by
[r-th powers along curves](../../CatLib/FusionCategory/Frobenius/CurvePowers.lean).
Thus a single congruence tower there and a cohomology tower on the
colored chart suffice for [the two tests](../../integrations/gln/OrderedSystems.lean).
The cohomology tower may use any lift of arithmetic Frobenius.
The [comparison below](#comparison-on-covers) applies to finite covers of this quotient.

### Prime Frobenius on the chart

A common period for the characters requires an e-th power of a single
automorphism over the field of size t^e. Start with the t-th power map
on the coefficients and keep the variables fixed. It
[lifts to the normalization](../../CatLib/FusionCategory/Frobenius/SemilinearLift.lean).
An adjustment by a deck transformation prescribes its action on
algebraic constants. Its [e-th iterate](../../CatLib/FusionCategory/Frobenius/PrimeCoefficientAction.lean)
is a deck transformation of degree one.

Pullback [transports inertia](../../CatLib/FusionCategory/Frobenius/DeckTransport.lean)
by precomposing the map into the function field. It keeps the local
valuation and inertia element. As pullback reverses the direction of
conjugation, use the [inverse action](../../CatLib/FusionCategory/Frobenius/ChartAutomorphism.lean)
on the [geometric quotient](../../CatLib/FusionCategory/Frobenius/ChartFrobenius.lean).
The coefficient map fixes the discriminant and permutes the roots
within each color, so it [preserves the ordering subgroup](../../CatLib/FusionCategory/Frobenius/ConfigurationAction.lean).

## Specialization of the braid group

For every positive number n of labels, prime t greater than n and
positive r prime to t, [a continuous surjection](../../integrations/gln/GeometricSurjection.lean)
exists from the completed colored braid group modulo the disk powers
to the geometric chart quotient. The field may be any finite field
of characteristic t with at least n elements.

1. Fix one finite quotient of the geometric group. A
   [finite set of integral functions](../../CatLib/FusionCategory/Frobenius/GeometricDetectors.lean)
   detects its kernel. Order the roots, extend the constant field to
   its algebraic closure and adjoin r-th roots of all differences
   and the sum of the coordinates. This gives a
   [finite Galois extension](../../CatLib/FusionCategory/Frobenius/FiniteConfiguration.lean)
   of the ordered function field.
2. Compactify by taking ratios of the forms, including the constant
   one. On each [chart](../../CatLib/FusionCategory/Frobenius/ChartRatios.lean),
   choose pivots successively outside the span of the earlier pivots.
   Adjacent pivot ratios give coordinates. After adjoining their
   r-th roots, [point inertia fixes the extension](../../CatLib/FusionCategory/Frobenius/ConfigurationLifting.lean).
   The proof tests one coordinate at a time on
   [geometric lines](../../integrations/gln/LineModels.lean). The
   [value group bound](../../CatLib/FusionCategory/Frobenius/TameSubfield.lean)
   separates the summands in a Frobenius expansion. This
   [controls the denominators](../../CatLib/FusionCategory/Frobenius/PoleProbes.lean)
   both on the torus and along the axes.
3. [Lift the charts](../../integrations/gln/DiagonalAtlas.lean) over Witt
   vectors. Successive corrections by [Serre vanishing](../../integrations/gln/SerreLifting.lean)
   lift enough global sections to recover the chart rings. The
   common open gives a [connected complex cover](../../integrations/gln/LiftedMonodromy.lean).
   As a cluster shrinks, the two ends of a lifted rotation approach
   the same point on a suitable chart. [Reduction of this inertia](../../CatLib/FusionCategory/Frobenius/ShrinkingInertia.lean)
   kills the r-th power. The loop varying only the sum is killed
   already on the original finite quotient. This yields a
   [colored braid image](../../integrations/gln/BraidMonodromy.lean)
   with all the required disk relations.
4. [Compactness](../../CatLib/FusionCategory/Frobenius/ProfiniteImages.lean)
   gives a single continuous surjection. At each finite level only
   finitely many homomorphisms are possible because the colored
   subgroup is finitely generated.

## Comparison on covers

[`Gln.braid_comparison`](../../integrations/gln/ConfigurationIntegrality.lean)
adds a condition on the kernel of the surjection. Every continuous
prime-to-t finite quotient of **every open subgroup containing the kernel**
kills that kernel. The [condition](../../CatLib/FusionCategory/Frobenius/CoverComparison.lean)
allows the index of the subgroup to be divisible by t. An isomorphism
on the maximal prime-to-t quotients of the two original groups would
only address the subgroup of index one.

Here is a [sufficient finite test](../../CatLib/FusionCategory/Frobenius/PowerLifting.lean).
Write B for the geometric chart quotient and G for the discrete
colored braid group. For each finite quotient Q of B, choose a
surjection a from G onto Q killing the disk powers. For every
surjection f from G to a finite group D killing the same powers
with f(ker a) of order prime to t, show that D is a continuous
quotient of B. There is no prescribed map from B to D in this test.

The [refinement theorem](../../integrations/gln/RefinementMonodromy.lean)
verifies this test at each finite level.

1. Combine the complex lift of the layer with f on a
   [connected cover](../../CatLib/FusionCategory/Frobenius/JointConfiguration.lean).
   On the ordered open where the sum is nonzero, gln's Riemann
   existence theorem gives a [field of integral functions](../../integrations/gln/IntegralPoints.lean).
   Its [vertical inertia](../../CatLib/FusionCategory/Frobenius/RefinedField.lean)
   is trivial. The new degree over the lifted layer is prime to t.
2. At each root coordinate axis, [transverse loops](../../CatLib/FusionCategory/Frobenius/TransversePaths.lean)
   detect the ramification index. Their images are products of the
   [prescribed disk powers](../../CatLib/FusionCategory/Frobenius/LayerRatios.lean)
   and their inverses. Together with the vertical calculation this
   suffices for [purity in mixed characteristic](../../CatLib/FusionCategory/Frobenius/MixedPurity.lean).
   It gives freeness on the [whole root chart](../../CatLib/FusionCategory/Frobenius/TamePieces.lean),
   including the intersections of axes.
3. [Connected reduction](../../CatLib/FusionCategory/Frobenius/ConnectedReduction.lean)
   keeps the entire group. If a component could split off, approximate
   its characteristic function with arbitrarily high precision. The
   [valuation estimate](../../CatLib/FusionCategory/Frobenius/IndicatorPowers.lean)
   for the polynomial $1-(1-x^n)^n$ adapts the idempotent lift in
   [AxiomMath/Stacks, Tag 05BU](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/RingTheory/Idempotents/IntegerPolynomial.lean).
   Bounds on the degrees of the orbit traces rule out such a splitting.
   [Lifting residue automorphisms](../../CatLib/FusionCategory/Frobenius/SpecialFiber.lean)
   now recovers every deck transformation and gives the
   [finite quotient](../../CatLib/FusionCategory/Frobenius/ReducedQuotient.lean).
4. The sum was an auxiliary form. To remove it, take the
   [intermediate field](../../CatLib/FusionCategory/Frobenius/IntermediateCovers.lean)
   for the ordered cover and f. A [circle varying just the sum](../../CatLib/FusionCategory/Frobenius/SumCircles.lean)
   is contractible in the original configuration space. Its lift
   closes on this field. This proves the [missing horizontal test](../../CatLib/FusionCategory/Frobenius/TranslationExtension.lean)
   and yields [unramifiedness throughout the interior](../../CatLib/FusionCategory/Frobenius/InteriorReduction.lean).
   [Curve inertia](../../CatLib/FusionCategory/Frobenius/ReducedCurveInertia.lean)
   satisfies the required power relations in the reduction. The
   [projection to D](../../CatLib/FusionCategory/Frobenius/WittRefinement.lean)
   therefore realizes D on B.

The [compactness argument](../../CatLib/FusionCategory/Frobenius/CompatibleQuotients.lean)
can keep these tests at every finite level. To recover a particular
map, [combine](../../CatLib/FusionCategory/Frobenius/JointQuotients.lean)
it with the tuple of all continuous maps from B to its target.
If the enlarged image is a quotient of B, the new coordinate must
coincide with an old one by finiteness. Applying this to a normal
subgroup inside the kernel of a map on an open subgroup gives
comparison on covers.

The comparison need not intertwine Frobenius or identify individual
meridians. Taking a finite field of size t^e for each prime t larger
than n and r supplies the comparisons used in the
[companion argument](../../integrations/gln/BraidComparison.lean).

### Comparing cohomology over a polynomial field

The alternative [`Gln.theorem11_of_curve_quotients`](../../integrations/gln/CurveQuotients.lean)
also assumes a cohomology tower on the colored chart. The
[field argument](../../integrations/gln/GenericQuotients.lean)
uses [`Gln.fieldComparison`](../../integrations/gln/FieldComparison.lean)
to remove that assumption. Absence of eigenvalues of modulus at least
1 / √q on geometric H¹ passes to a matching pure system over a
different coefficient field. Both systems are unramified
on the given principal open of affine space. One may work on the
absolute Galois group of its function field. The
[descent of the bound](../../integrations/gln/GenericBounds.lean)
uses the vanishing on point inertia and needs no finiteness hypothesis
on the cohomology of that field.

The proof by [induction on coordinates](../../integrations/gln/FieldInduction.lean)
uses [a stable section](../../integrations/gln/PolynomialProjection.lean)
of the generic punctured line. Its decomposition group supplies a
Frobenius lift preserving the section. The resulting
[split bound](../../CatLib/FusionCategory/Frobenius/FiberBounds.lean)
has two parts. For the degree-zero direct image one applies induction.
For the degree-one direct image one compares the leading eigenvalues
on geometric invariants. The [invariant comparison](../../integrations/gln/FieldInvariants.lean)
uses a single polynomial curve. Its geometric image meets enough cosets
to preserve both spaces of invariants, and the mixed curve estimate
separates the middle radius using just a strict weight gap on coefficients.
The [direct image statement](../../integrations/gln/DirectImages.lean)
is proved [in relative dimension one](../../integrations/gln/RelativeComparison.lean).
Represent a left coefficient system by inverse transposes to use the
right [row action](../../integrations/gln/RelativeSystems.lean) of gln.
The resulting [map on cocycles](../../integrations/gln/RelativeCocycles.lean)
identifies the alternating trace computed with a finite set of generators
with the trace on the actual cohomology of the generic fiber. The
[degree-zero trace](../../integrations/gln/ProjectionModel.lean) is
computed separately on the fixed space.

[Good reduction](../../integrations/gln/RelativeSpreading.lean) gives a
common base open on which both direct images are unramified. At a
degree-n point the [sum of the fiber traces](../../integrations/gln/RelativeFormula.lean)
is q^n times the difference of the traces on H⁰ and H¹. Apply this at
all positive multiples of n. The [two spectra](../../integrations/gln/RelativeEigenvalues.lean)
are those of gln's degree-zero system and its degree-one system divided
by q^n, respectively. Hence the first has [modulus one](../../integrations/gln/RelativeWeights.lean)
and the second has modulus strictly below one. This separates the terms
in the alternating trace and gives [matching polynomials in both degrees](../../integrations/gln/RelativeMatching.lean).

### Alternative reductions

The [optional gln build](../../integrations/gln/README.md) proves the
function-field root theorem and density on curves that the ordinary
CatLib build takes as inputs. It also supplies the Rankin–Selberg
estimates above from curves with finite tame inertia and a linear
bound on genus and the total degree of the punctures. For the
congruences it suffices to exhibit a
[tower of curves](../../integrations/gln/TangentialTower.lean) with the specified
inertia and maps between point tests.

For t greater than the number of strands it suffices to build this tower on
the fully [ordered cover](../../integrations/gln/Ordering.lean). The
[action on labels](../../integrations/gln/BraidLabels.lean) commutes with
Frobenius. The group of label permutations has order prime to t.
The [meridian powers](../../CatLib/FusionCategory/Frobenius/PowerCover.lean),
[completion and prime-to-t quotient](../../integrations/gln/PrimeSubgroup.lean)
preserve the inclusion of the pure group as the kernel. Thus its
[arithmetic group](../../CatLib/FusionCategory/Frobenius/ArithmeticCover.lean)
embeds as an open subgroup. Pulling back the tests to this subgroup
suffices because the congruences only concern Frobenius elements
in a neighborhood of the identity.

Indeed, [each test root is a unit](../../CatLib/FusionCategory/Frobenius/AdicUnitRoots.lean)
at the new prime by compactness on a curve preserving irreducibility. A single such
test gives a [continuous system over the finite field](../../CatLib/FusionCategory/Frobenius/ProcyclicCompanion.lean).
On a vertical curve a restriction may be reducible. Apply the decomposition
from gln and take determinants of the twisted summands at one point.
Each scalar twist is [a unit at the new prime](../../integrations/gln/Twist.lean).
Thus we can [transfer the summands](../../integrations/gln/Reducible.lean)
and [descend through inertia](../../integrations/gln/Vertical.lean).
One can use the full open curve group or impose additional relations
within inertia groups leaving bounded inertia at the punctures. In
this step the bound may also involve the residue characteristic.
This constructs the lifts used in the induction.

The [integrated statement](../../integrations/gln/GeometricTests.lean)
`Gln.theorem11_of_geometric_tests` checks the axioms of the result.
For this alternative route the [geometric input](../../integrations/gln/GeometricCharts.lean)
is a surjective comparison from the geometric Galois group with the
indicated kernel and Frobenius equivariance up to conjugation, the
two local conditions above, the congruence tower on the ordered
chart and the cohomology tower on the colored group. These data can
be chosen before both coefficient primes. From them Lean constructs
the [colored tests](../../integrations/gln/ColoredTests.lean), including
Frobenius classes, degrees, polynomial pullbacks and all branches.
The more general [marked tests](../../integrations/gln/MarkedTests.lean)
also allow other choices of point classes and curves.
[OpenConfigurationTests](../../integrations/gln/OpenBraidTests.lean)
is a sufficient condition using interpolation and rational branches.
The ordered cover handles the descent of the congruences. For H¹ the
smaller open in coefficient coordinates gives a different route that
avoids computing permutation invariants on an ordered cover. It still
requires the geometric maps and the extra divisor tests.
[`Gln.theorem11_of_fibrations`](../../integrations/gln/Fibrations.lean)
also permits other geometric models satisfying comparison on covers.
The [alternative reduction](../../integrations/gln/Geometry.lean)
allows a different proof of rigidity, such as the asymptotic point sums
described above.

`theorem11_standard_of_companions` remains available
for a proof that supplies the [arithmetic companions](../../CatLib/FusionCategory/Frobenius/CompanionReduction.lean)
and the discrete trace formula directly.

## Three strands from a marked Frobenius

The proof of [`Gln.remaining_center_braids`](../../integrations/gln/CenterBraids.lean)
uses the same curve theory, this time on the projective line with
$0,1,\infty$ removed. It applies to arbitrary multiplicities. In
particular, the two generators need neither have finite joint image nor
act irreducibly. The two weight estimates have to use the *same*
Frobenius, and the same word must work at every label of the category.

### A common word

At a [chosen residue prime](../../integrations/gln/MarkedCongruence.lean),
take the Galois element inducing Frobenius and choose a positive power.
Continuity of gln's Teichmüller correspondence lets us fix a specified
finite set of roots of unity and take its word $f$ in any prescribed
neighborhood of the identity in the free profinite group on $x,y$.
The [pentagon](../../integrations/gln/WordPentagon.lean) is evaluated
on four strands, including cabled crossings.

The [marked comparison](../../integrations/gln/TripodFrobenius.lean)
retains both inertia generators and the change of lift by $f$.
The [tame model](../../CatLib/FusionCategory/Frobenius/MarkedSpecialization.lean)
uses the three charts at the punctures and compatible finite quotients.
The difference between the two lifts matters because the second
generator is conjugated by $f$. A statement about the outer action
alone would lose this information.

Let $A$ be the complex span of the image of a continuous word action at
the chosen coefficient place. Both left multiplication and right
multiplication by the inverse are [cyclic](../../CatLib/FusionCategory/Frobenius/WordAlgebra.lean),
generated by the identity matrix. A Frobenius intertwiner fixing a cyclic
vector has [bounded powers in both directions](../../CatLib/FusionCategory/Frobenius/CyclicFrobeniusOperator.lean)
at this place. It therefore extends to an arithmetic system.
[Purity on the simple factors](../../integrations/gln/MarkedWeights.lean)
and the [first cohomology bound](../../integrations/gln/QuotientGap.lean)
give [two conclusions](../../CatLib/FusionCategory/Frobenius/CyclicWeights.lean).
All eigenvalues at either marked lift have complex modulus at least one.
If the first lift also satisfies the upper bound one, the geometric
representation is semisimple. The [tripod calculation](../../integrations/gln/TripodWeights.lean)
and [simultaneous choice](../../integrations/gln/WeightedPentagons.lean)
package these conclusions as `Growth.WeightedPentagons`.

### The upper bound from recoupling

Choose [one place](../../CatLib/FusionCategory/Frobenius/UniformTwistPlace.lean)
for two adjacent twists and the [four-strand action](../../CatLib/FusionCategory/Frobenius/FourCrossings.lean).
The word changes the associator by an operator natural in all three
variables. Its [five evaluations](../../CatLib/FusionCategory/Frobenius/FourEvaluations.lean)
give the pentagon. Read the [modified associator](../../CatLib/FusionCategory/Frobenius/RealizedRecoupling.lean)
in the graded model. For $f$ sufficiently close to the identity,
[openness of the fusion orbit](../../CatLib/FusionCategory/Frobenius/PentagonNeighbourhood.lean)
supplies a single change of bases at the vertices of all fusion trees.

Use both [regular actions](../../CatLib/FusionCategory/Frobenius/RegularWeights.lean)
to control the forward and inverse recouplings. The two lower bounds
imply [polynomial growth](../../CatLib/FusionCategory/Frobenius/FrameWeights.lean)
under the inverse powers of the gauge. In a valuation ring built from
[sequences of polynomial growth](../../CatLib/FusionCategory/Frobenius/FrobeniusGrowth.lean),
these recouplings still define a fusion system after reduction. The
[specialization of the gauge](../../CatLib/FusionCategory/Frobenius/SlowGauges.lean)
carries the reduced system back to the original one over the residue field.
Consequently no nonzero element of the algebra generated by the
two families of channel projections [can decay geometrically](../../CatLib/FusionCategory/Frobenius/RecouplingContraction.lean).
A Frobenius eigenvalue of modulus greater than one would give exactly
such an element for the inverse powers. This proves the missing upper
bound and hence [regular splitting](../../CatLib/FusionCategory/Frobenius/RegularBraidSplitting.lean).

### Returning to the braid action

[Density](../../CatLib/FusionCategory/Frobenius/DenseWordSplitting.lean)
preserves the linear span of the operators. Evaluating the
[right regular action on rows](../../CatLib/FusionCategory/Frobenius/MultiplicityRows.lean)
gives intertwining maps whose images span each mixed multiplicity space.
[Transport along the braided equivalence](../../CatLib/FusionCategory/Frobenius/MixedTwistTransport.lean)
and the [sum over simple inputs](../../CatLib/FusionCategory/Frobenius/MixedTwistActions.lean)
allow an arbitrary repeated object. The two adjacent twists and the
[periodic central full twist](../../CatLib/FusionCategory/Frobenius/CentralGeneratorSplitting.lean)
generate the pure group on three strands. This proves
[`WeightedPentagons.three`](../../CatLib/FusionCategory/Frobenius/ThreeStrandWeights.lean).
Applying it to spherical centers supplies the full remaining trace test.

## The two cohomology questions

The arithmetic word pentagon above is an identity in a profinite
group. For the diagonal systems, [periods from the same primitives](WeightedProof.md#the-two-cohomology-conclusions)
turn that identity into the required equality of periods and yield
detection of cohomology. The separate [five-point test](../../CatLib/FusionCategory/Frobenius/OrderedTests.lean)
asks for compatible primitives of twisted cocycles. For any positive
level, [`Hodge.Weighted.finite_iff`](../../CatLib/FusionCategory/Frobenius/FinitePentagon.lean)
is an equivalent formulation. It requires semisimplicity on the edges
and solvability of a finite linear system for each individual five-point
representation and cocycle. Stack the oriented restrictions, take the
span of the boundary cocycle on positive words of length at most
$10\dim V$, impose the [commutant equations](../../CatLib/FusionCategory/Frobenius/FiniteCommutant.lean)
and match endpoint and corner values. The [common choice proof](../../CatLib/FusionCategory/Frobenius/WeightedPentagon.lean)
explains why separate solutions suffice even though the original
representatives must be natural in the coefficient system.
Solvability and higher boundary detection for arbitrary systems remain
open here. They are the hypotheses of the alternative
`Gln.theorem11_of_hodge_boundary`. The [proof of Theorem 1.1](../../integrations/gln/FrobeniusDivisibility.lean)
uses neither universal statement.

## Checks

The [configuration client](../../Tests/FrobeniusConfiguration.lean) checks
the orientation and singleton cases. The [arithmetic client](../../Tests/FrobeniusArithmetic.lean)
checks finiteness and the implication to the configuration input.
The [descent client](../../Tests/FrobeniusDescent.lean) checks the common
Frobenius power and cohomology comparison. The [curve client](../../Tests/FrobeniusCurves.lean)
checks gluing and the full implication from special fibers to integrality.
The [cohomology client](../../Tests/FrobeniusCohomology.lean) checks the
operators and the cancellation of scalar endomorphisms. The
[ramification client](../../Tests/FrobeniusRamification.lean) checks
inertia powers and the wild error term. The
[inertia client](../../Tests/FrobeniusInertia.lean) checks the cup pairing,
weights and rigidity criterion. The [models client](../../Tests/FrobeniusModels.lean)
checks prime-to-t quotients, cyclotomic powers and arithmetic squares.
The [affine client](../../Tests/FrobeniusAffine.lean) includes a nonsplit
quadratic configuration over the field with three elements. The
[ordering client](../../Tests/FrobeniusOrdering.lean) checks the Galois
action, ordered subgroups, collision lines and Kummer descent. The
[chart client](../../Tests/FrobeniusCharts.lean) checks the arithmetic
projection and ordered power relations. The [evaluation client](../../Tests/FrobeniusEvaluations.lean)
checks the simultaneous residue equations and limits. The [arc client](../../Tests/FrobeniusArcs.lean)
checks the local criterion and descent of trace residues.
The [specialization client](../../Tests/FrobeniusSpecialization.lean)
checks the configuration layers and the comparison criterion. The
[chart purity](../../Tests/FrobeniusChartPurity.lean),
[connected reduction](../../Tests/FrobeniusConnectedReduction.lean),
[reduced inertia](../../Tests/FrobeniusReducedInertia.lean) and
[refinement](../../Tests/FrobeniusWittRefinement.lean) clients check the passage
back to positive characteristic. The [cyclic weights](../../Tests/FrobeniusCyclicWeights.lean),
[marked specialization](../../Tests/FrobeniusSimultaneousCusps.lean),
[gauge estimates](../../Tests/FrobeniusRegularWeights.lean),
[regular braids](../../Tests/FrobeniusRegularBraids.lean),
[three-strand](../../Tests/FrobeniusThreeStrands.lean) and
[five-point](../../Tests/FrobeniusIntrinsicPentagon.lean) clients check
the other reductions.

The [ordered splitting](../../Tests/FrobeniusOrderedSplitting.lean),
[cocycle weights](../../Tests/FrobeniusCocycleWeights.lean),
[spectral primitives](../../Tests/FrobeniusSpectralPrimitives.lean),
[rotation periods](../../Tests/FrobeniusRotationPeriods.lean),
[simultaneous potentials](../../Tests/FrobeniusSimultaneousPotentials.lean),
[marked periods](../../Tests/FrobeniusMarkedPeriods.lean),
[weighted disks](../../Tests/FrobeniusWeightedDisks.lean) and
[all braid degrees](../../Tests/FrobeniusWeightedBraids.lean) clients
check the steps of the [arithmetic proof](WeightedProof.md).
The [final GLN checks](../../integrations/gln/README.md#reproduce) reject
axioms outside the usual Lean foundations.
