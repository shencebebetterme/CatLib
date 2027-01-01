# Galois actions and function fields for Frobenius divisibility

[Theorem 1.1 and Proposition 4.1](FrobeniusDivisibility.lean) are proved
without external hypotheses using
[constantterm/gln at 9924a35](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451).
The [proof guide](../../papers/P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/WeightedProof.md)
follows the argument from the arithmetic actions to all three ratios.
This separate build leaves the dependencies of the
[ordinary reader](../../papers/P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/Main.lean)
unchanged.

## What this proves

[`CatLib.Frobenius.Gln.theorem11`](FrobeniusDivisibility.lean)
has type `CatLib.Frobenius.Palcoux.Theorem11`. The intrinsic version
`Gln.theorem11_intrinsic` proves integrality of $D^2/|X|^2$, $D/|X|$
and $D/d_p(X)$ for every pivotal structure $p$, allowing arbitrary object
and morphism universes.

[Consequences](Consequences.lean) includes all-degree braid splitting,
lattices over one number field and Corollary 1.3, including
`Gln.hopf_frobeniusType` for semisimple complex Hopf algebras.
[ModuleCategories](ModuleCategories.lean) gives Theorems 1.2 and 1.4,
the local quotients and the component and double coset applications.

[FieldDivisibility](FieldDivisibility.lean) gives
`Gln.theorem11_charZero` over any algebraically closed field of
characteristic zero, with either square root and every pivot.
[Kaplansky](Kaplansky.lean) gives `Gln.frobeniusType_charZero` for
finite-dimensional semisimple Hopf algebras over such fields.
[QuasiHopfDegrees](QuasiHopfDegrees.lean) gives the same result for
semisimple quasi-Hopf algebras. The proofs also cover simple modules
in arbitrary universes and full matrix quotients over any
characteristic-zero field. See the [field transfer](../../papers/P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/WeightedProof.md#characteristic-zero).

[BraidLattices](BraidLattices.lean) proves `Gln.corollary45_charZero`
with one number field for all colorings, including reducible inputs and
outputs. The braid action splits on every finite-index subgroup preserving
the coloring. [WeakDimensions](WeakDimensions.lean) gives the 1-Isaacs
quotient for every pivot and character, bounds FP dimensions in weakly
integral categorifications, and proves quasi-Hopf divisibility directly
from the fusion table.

[`CatLib.Frobenius.Gln.configuration_integrality`](ConfigurationIntegrality.lean)
proves [`Sphere.ConfigurationIntegrality`](../../CatLib/FusionCategory/Frobenius/Configuration.lean)
unconditionally. It gives a stable integral span for every irreducible
parabolically rigid complex representation of a colored braid group with
finite determinant and finite orders on disk twists.

[QuasiIntegrality](QuasiIntegrality.lean) removes the finite-order
restriction. `Gln.quasi_integrality` gives a projective integral model
under quasi-unipotence. `Gln.esnaultGroechenig` proves the full
configuration statement in CatLib using cyclic disk-twist subgroups
and their restriction kernel. The [proof guide](../../papers/P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/QuasiRigid.md)
explains the comparison on covers, marked inertia, detecting curves
and the transfer of parabolic rigidity.

[`Gln.remaining_center_braids`](CenterBraids.lean) proves the entire
three-strand condition in the ordinary reader. In fact, `Gln.mixed_braids`
allows three different simple inputs in a ribbon fusion category, and
`Gln.block_traces` gives the trace test on every four-label block.
The [marked tripod](TripodWeights.lean) supplies the two weight estimates
in [`Gln.Tripod.weighted_pentagons`](WeightedPentagons.lean). The
[recoupling argument](../../papers/P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/Arithmetic.md#three-strands-from-a-marked-frobenius)
then proves the splitting, including for infinite braid images.

The [ordered action](OrderedWeights.lean) gives a single word on all
the intervals of a marked configuration. [Compatible primitives](../../papers/P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/WeightedProof.md#one-primitive-at-each-tree)
give `Gln.five_periods` and `Gln.disk_detection` on the diagonal systems
of the paper, hence `Gln.disk_rigidity`. This suffices for Theorem 1.1.
[The alternative reduction](CenterBraids.lean)
`Gln.theorem11_of_hodge_boundary` takes
[`PentagonTests` and `RemainingBoundary`](../../CatLib/FusionCategory/Frobenius/OrderedTests.lean)
for general systems. The arithmetic proof avoids these stronger conditions.

[OrderedCohomology](OrderedCohomology.lean) separately proves the pentagon
and boundary tests for all finite images. The same four-point section works
for every finite image on a given space, including cocycles that do not
factor through the finite image. For a fixed coefficient place, the
pentagon and the fan criterion also hold for prepared systems.

[PeriodicCohomology](PeriodicCohomology.lean) proves the same conclusions
for semisimple systems with cohomologically rigid simple summands, including
infinite images and arbitrary multiplicities. Here rigidity of a summand
means that its endomorphism system has vanishing first cohomology.
The cyclic construction also handles semisimple systems with a finite
orbit under a suitable Frobenius operator. The proof of the local
splittings uses the weight filtration and global semisimplicity.

[UniformCohomology](UniformCohomology.lean) gives one functional per
twist level for all lengths, ranks, ribbon categories and markings. The
same choice works on arbitrary finite images and semisimple systems
with rigid simple summands. See the [ordered cohomology guide](../../papers/P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/OrderedCohomology.md)
for the more general return condition and the remaining universal questions.

[NumberFields](NumberFields.lean) reduces those questions to coefficients
in number fields. For the boundary test a single braid lifts both branches,
and [Frobenius respects changes of marking](OrderedReorders.lean) up to pure
conjugation. A counterexample would force infinitely many trace values at
one fixed word among failures with the same local conjugacy classes.
[PentagonVariations](PentagonVariations.lean) proves the analogous
criterion for both parts of the pentagon test, including compatibility
of the primitives for all five faces.

[SameDegreeDensity](SameDegreeDensity.lean) reduces both unrestricted
tests to a uniform bound on the number of Frobenius traces per degree
on the three-punctured line. [HeckeValueBound](HeckeValueBound.lean)
proves this bound for first Hecke eigenvalues in positive characteristic
different from the residue characteristic. [WeakMatching](WeakMatching.lean)
deduces the two tests **assuming** the existence of a matching nonzero
automorphic function. The [three-point criterion](../../papers/P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/ArithmeticDensity.md)
specifies this extra hypothesis. None of these conditional implications
is needed for Theorem 1.1.

[TwistedTerms](TwistedTerms.lean) proves polynomiality and simultaneous
functional equations at every finite coefficient depth.
[SeriesSpan](SeriesSpan.lean) expresses both Whittaker evaluations by
the same linear combination of lower eigenform tests across upper
parameters of fixed determinant. [SeriesCriterion](SeriesCriterion.lean)
deduces both unrestricted tests **assuming** the remaining
[coefficient identity](../../papers/P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/ArithmeticDensity.md#what-remains-in-the-whittaker-comparison).

The proof constructs the arithmetic group and its
[Frobenius action](../../CatLib/FusionCategory/Frobenius/ConfigurationAction.lean)
directly from the finite-field chart. The [braid comparison](BraidComparison.lean)
requires no Frobenius equivariance or additional inertia tests.

[`Gln.affine_companion`](AffineCompanion.lean) proves the companion
theorem on a principal open of affine space with finite determinant
and a uniform prime-to-characteristic bound on inertia orders on
curves. [Descent by inertia](FullSystems.lean) applies it to the
configuration quotient. This removes the congruence tower assumed by
`theorem11_of_tame_configurations`.

For specialization, [SerreLifting](SerreLifting.lean) proves
that sections of sufficiently high degree lift over a complete ring.
It takes a [finite cover](../../CatLib/FusionCategory/Frobenius/ProjectiveBounds.lean)
of projective charts with [compatible local lifts](../../CatLib/FusionCategory/Frobenius/FormalCharts.lean).
[BoundedSections](BoundedSections.lean) identifies local sections with
the Čech fractions of a finitely generated graded module.
[CechCorrections](CechCorrections.lean) uses the vanishing of first
cohomology to correct a lift by one power of the residue characteristic.
The vanishing itself comes from gln's proof of Serre vanishing.
[HighSections](HighSections.lean) also applies it to the graded
relations, so every bounded function on the base in sufficiently high
degree has a homogeneous polynomial representative.
[AlgebraicCharts](AlgebraicCharts.lean) uses completeness to prove
that the lifted invariant functions on each open are exactly the
polynomials in the chart ratios with coefficients in the lifted
constant ring. It also proves surjectivity of reduction and
divisibility by the uniformizer in the lifted chart ring.
[LiftedCovers](LiftedCovers.lean) proves integrality and identifies
the effective deck groups for compatible actions fixing the specified
coordinate powers. The [inertia test](../../CatLib/FusionCategory/Frobenius/ChartInertia.lean)
specializes a stabilizer along a reduction of a point.
[OpenLifting](OpenLifting.lean) selects a chart using a valuation,
proves freeness of the action off the boundary, and proves that the
lift of a cover with such charts is finite étale there. The
[étaleness criterion](../../CatLib/FusionCategory/Frobenius/OrbitEtale.lean)
uses a dual system for the trace pairing of a free finite action.
For Witt vectors with algebraically closed residue field the
[geometric generic fiber](../../CatLib/FusionCategory/Frobenius/GeometricLift.lean)
of a subring containing the constants is integral. For countably
infinite residue field [the coefficients can be taken in ℂ](../../CatLib/FusionCategory/Frobenius/ComplexWitt.lean).
[ConnectedPoints](ConnectedPoints.lean) uses gln's Riemann existence
theorem to turn a continuous idempotent into an element of this
domain. Thus the complex cover is connected.
[PointExtension](PointExtension.lean) identifies its points with
homomorphisms from the lifted ring having the chosen restriction to
the constants. [TameMonodromy](TameMonodromy.lean) combines the lifts
and the complex covering for a smooth base with locally path-connected
complex points. The fundamental group maps onto the effective group
on a special fiber chart.

[GeometricSurjection](GeometricSurjection.lean) proves that the
completed colored braid group with the disk powers imposed maps
continuously **onto** the geometric configuration quotient. It holds
for a nonempty configuration when the residue characteristic exceeds
the number of labels and does not divide the positive power. The
[finite layers](../../CatLib/FusionCategory/Frobenius/FiniteConfiguration.lean)
adjoin roots of pairwise differences and of the sum. On each chart,
[one-variable tests](LineModels.lean) and a
[Frobenius calculation](../../CatLib/FusionCategory/Frobenius/PoleProbes.lean)
prove that the normalization is unramified over the corresponding
root coordinates. [BraidMonodromy](BraidMonodromy.lean) uses shrinking
loops to prove the disk relations on the complex lift. Compactness
then gives one map onto the whole profinite group.

The same map satisfies [`OnCovers`](../../CatLib/FusionCategory/Frobenius/CoverComparison.lean).
Every prime-to-characteristic finite quotient of an open subgroup
containing the kernel descends, even when the index of the subgroup
is divisible by the characteristic. By the
[finite criterion](../../CatLib/FusionCategory/Frobenius/PowerLifting.lean)
it suffices to realize the corresponding finite refinements.
[RefinementMonodromy](RefinementMonodromy.lean) uses
[Riemann existence](IntegralPoints.lean) in the reverse direction.
[Reduction over Witt vectors](../../CatLib/FusionCategory/Frobenius/WittRefinement.lean)
gives the required quotient, including inertia bounds on curves through
the boundary intersections. The [arithmetic guide](../../papers/P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/Arithmetic.md#comparison-on-covers)
gives the steps.

The [earlier reduction](CurveQuotients.lean) also requires a cohomology
tower on the colored chart. [Field comparison](FieldComparison.lean)
removes that input by comparing strict weight bounds on geometric H¹
for pure systems on polynomial function fields.
[FieldInduction](FieldInduction.lean) and [FieldInvariants](FieldInvariants.lean)
reduce it to the [direct images](RelativeComparison.lean) in relative
dimension one. [ProjectionModel](ProjectionModel.lean) identifies the
cocycles and fixed spaces, [RelativeFormula](RelativeFormula.lean)
computes the alternating trace, and the [strict gap](RelativeWeights.lean)
gives [compatibility in both degrees](RelativeMatching.lean). A [rational section](PolynomialProjection.lean) splits the geometric
sequence compatibly with a suitable Frobenius lift. For mixed systems
the [curve estimate](StrictCurve.lean) starts with a strict inequality
at one point. [InvariantLines](InvariantLines.lean) chooses a single
polynomial curve which preserves both spaces of invariants.

In `CatLib.Frobenius.Gln` the following results have been checked.

* [GenericPoint](GenericPoint.lean) and [GenericMap](GenericMap.lean)
  identify the point tests and the geometric kernel when passing from
  the absolute Galois group to the affine group. [GenericBounds](GenericBounds.lean)
  proves that a strict weight bound holds on the full open group
  exactly when it holds at the generic point. [CurveBounds](CurveBounds.lean)
  uses finite generation on the braid side to get finiteness on the
  quotient where the detection argument needs it.
* [DivisorFrobenius](DivisorFrobenius.lean) gives the tame Frobenius
  relation for inertia at a principal divisor on a factorial affine chart.
  [ResidueArcs](ResidueArcs.lean), [RefinedValuations](RefinedValuations.lean)
  and [DivisorCenters](DivisorCenters.lean) allow the divisor to have
  positive dimension. The Frobenius element is tested at a closed point
  of the same open.
* [PointWeights](PointWeights.lean) proves `Geometric.leading_vanishes`.
  A continuous system on the generic Galois group is assumed unramified
  on a polynomial open and pure of weight zero there. A geometric
  first-cohomology eigenclass of absolute value at least `1 / √q` has
  zero value on **all** point inertia of the open. This implication
  needs no finite-dimensionality assumption on generic cohomology.
  [PointNeighborhood](PointNeighborhood.lean) builds an étale
  neighborhood with exactly the required inertia image in each finite
  quotient. [PointVanishing](PointVanishing.lean) applies the Kummer
  argument to this image, using [PointKummer](PointKummer.lean) to
  detect a nontrivial quotient at a divisor.

* [TeichmullerPairs](TeichmullerPairs.lean) retains the relation between
  the cyclotomic exponent, the action on the tripod, and the action of a
  field automorphism on the moduli tower. [LocalFrobenius](LocalFrobenius.lean)
  uses an isometric lift at a place over the residue prime, obtained from
  gln's local-field proofs. The lift induces Frobenius on the residue field.
* [BraidAction](BraidAction.lean) applies the generator formulas to
  [our convention](BraidWords.lean) for the Artin group. It keeps the
  full twist. [BraidPermutation](BraidPermutation.lean) proves that
  conjugators for marked disks can be chosen pure.
  [ColoredAction](ColoredAction.lean) then restricts the action to every
  subgroup containing the pure braid group.
* [CyclotomicAction](CyclotomicAction.lean) identifies the profinite
  exponent with the residue prime on prime-to-characteristic groups.
  [BraidFrobenius](BraidFrobenius.lean) gives the resulting power law.
  [LocalModels](LocalModels.lean) proves `Braids.marked_models` for
  all colors, ranks and positive residue characteristics, simultaneously
  for all meridian orders and extension degrees.
* `function_field_roots` proves the change of coefficients and weight-zero
  assertion for an irreducible function-field representation with finite
  determinant. [CurveTransfer](CurveTransfer.lean) extends the two embeddings
  of the algebraic numbers in `purityMain_LC` to the comparison needed by
  CatLib. It uses the inverse of gln's arithmetic Frobenius.
* `TestCurve.dense` applies [Chebotarev](Density.lean) outside the finite
  exceptional set of a test curve. The images of Frobenius elements in
  the ambient group are specified by [FunctionFields](FunctionFields.lean).
* [AffineChebotarev](AffineChebotarev.lean) applies higher-dimensional
  Chebotarev on a principal open of affine space and proves density
  on any continuous unramified quotient. [AffineSystems](AffineSystems.lean)
  gives the common trace field, purity and units for irreducible systems
  with finite determinant and bounded tame ramification. For the full
  open group [AffineCongruence](AffineCongruence.lean) supplies the
  remaining estimate for gluing.
* `trace_field` gives one number field for all the forward traces if the
  point lists are exhaustive and the curves satisfy the conditions in
  [CurvePoints](CurvePoints.lean). Maps may have finite tame inertia
  at the punctures. [ZetaGenus](ZetaGenus.lean) computes the degree
  for the constant system from the genus and the degrees of the punctures.
  [Euler](Euler.lean) compares Euler characteristics. [RankinBounds](RankinBounds.lean)
  applies the correspondence, pole classification and weight theorem to
  the source and its conjugate. [Rankin](Rankin.lean) and
  [DegreeCurves](DegreeCurves.lean) give determination in bounded degree.
* [InertiaSums](InertiaSums.lean) applies the functional equation and
  local weight bound for pure systems. [InertiaRanks](InertiaRanks.lean)
  recovers the weighted sum of dimensions of inertia invariants and
  applies this result after twisting by a regular representation.
  [InertiaTransfer](InertiaTransfer.lean) shows that bounded inertia
  relations survive a change of coefficients. [FiniteTame](FiniteTame.lean)
  applies this to all ranks, including at the original coefficient prime.
* [BoundaryWeights](BoundaryWeights.lean) proves purity at any lift of
  geometric Frobenius at an omitted place of bounded inertia. Use
  [evaluation on the regular twist](../../CatLib/FusionCategory/Frobenius/InertiaWeights.lean)
  and finite determinant. The boundary tests for rigidity and the tests
  on the detecting sphere can be obtained by iterating this operation,
  without requiring companion identities at the boundary.
* [Slicing](Slicing.lean) supplies the curves for gluing from the same
  family used for the degree bound. Finite lists of [point classes](../../CatLib/FusionCategory/Frobenius/PointClasses.lean)
  must be compatible with powers under extension of the constant field.
  Two curves can meet at an auxiliary test of arbitrarily high degree
  in a prescribed coset. A separate family through pairs of low-degree
  points is unnecessary.
* [FiniteSlicing](FiniteSlicing.lean) only asks that the curves map
  onto a prescribed finite quotient. Both degree bounds may depend on
  this quotient. [SliceCompanions](SliceCompanions.lean) transfers the
  restrictions which stay irreducible. This suffices for the trace field,
  purity, units and [gluing](../../CatLib/FusionCategory/Frobenius/FiniteCurveGluing.lean).
* [OpenCompanions](OpenCompanions.lean) first constructs the companion
  on a group mapping onto the one used for rigidity. The projected
  inertia must be bounded on each [test curve](InertiaDescent.lean).
  In the marked model, it suffices to see the meridians in inertia up
  to conjugacy. Their powers generate the
  [arithmetic kernel](../../CatLib/FusionCategory/Frobenius/ArithmeticKernel.lean).
  Alternatively use `OpenConstruction.direct` on the quotient itself.
* `tests_of_curves` combines the surjective case with a tower of curve lifts. It supplies
  the congruence condition in `Tests`. A direct proof of that condition
  can also be used.
* [Reducible](Reducible.lean) transfers arbitrary restrictions to vertical
  curves. [Twist](Twist.lean) uses the K0 decomposition and the determinant
  on each summand to control the constant twists from one point.
  [Blocks](Blocks.lean) reassembles the representation.
  [Vertical](Vertical.lean) proves descent through the closed normal
  subgroup generated by inertia on the open curve. It also allows
  relations at the punctures leaving bounded inertia there.
* [CurveTower](CurveTower.lean) needs only point sets, maps, inertia, and
  topological finite generation of the groups controlling the fibers.
  It supplies all the lifts required by the preceding step, starting
  at a finite field or a curve.
* [Irreducible](Irreducible.lean) uses a surjective curve to check
  arithmetic irreducibility. The absence of nontrivial self twists then
  gives geometric irreducibility.
* [TraceFormula](TraceFormula.lean) applies the proved cocycle trace
  formula to a punctured curve. [CurveCocycles](CurveCocycles.lean)
  identifies the geometric cocycles, including the inertia condition.
  [CurveTrace](CurveTrace.lean) compares the operators and the
  constant-field normalization. [CurveComparison](CurveComparison.lean)
  proves independence of the alternating Frobenius spectrum in degrees
  zero and one from equality of traces of Frobenius powers.
* [CurveRigidity](CurveRigidity.lean) cancels the invariant scalar line
  for endomorphisms of geometrically irreducible systems. Its theorem
  `AffineCurve.carries` proves the rigidity implication for the full
  geometric group of a punctured curve. A surjection from a curve alone
  does not identify the first cohomology of a configuration space.
* [CurveWeights](CurveWeights.lean) proves three comparisons for a
  punctured curve with field of constants of size q. Arithmetic Frobenius
  acts throughout. If at one good point of degree d the eigenvalues
  have norm at most R^d, then `Constants.weight_bound` gives
  q ‖z‖² ≤ R² on H¹. For two systems with matching traces of positive
  powers at every good point, `Constants.leading` compares the invariant
  eigenvalues of norm ≥ R, with multiplicities. For pure systems of
  weight zero, `Constants.spectra` identifies the full characteristic
  polynomials in each of degrees zero and one. These statements allow
  reducible systems. They use [bounds on zeros](MixedBounds.lean),
  [the leading zeta pole](CurveZeta.lean) and the
  [geometric invariant subspace](FiberTrace.lean).
* [Ordering](Ordering.lean) proves that the curve tower used for
  congruences can be built on the fully ordered space when the residue
  characteristic exceeds the number of strands. Frobenius respects the
  [permutation of labels](BraidLabels.lean). The [ordered subgroup](PrimeSubgroup.lean)
  stays open in the arithmetic group after imposing powers and taking
  the prime-to-characteristic completion. Apply `CurveTower.cover` to
  the preimage of the tests. This reduction concerns the congruences.
* [CohomologyTower](CohomologyTower.lean) proves the leading H¹ comparison
  up a tower of split geometric extensions. It requires arithmetic
  actions on the same fibers, [vertical curves](VerticalFamily.lean)
  over the tested points and all positive powers of Frobenius at a
  zero-dimensional base. A point of relative degree m on a fiber over
  degree d contributes in degree dm. [Summing](CurveMoments.lean)
  first in the fibers and then [on the base](VerticalMoments.lean)
  identifies the leading invariant spectra even for mixed coefficients.
  Thus no horizontal curve is required. The section need not commute
  with Frobenius. The groups
  are profinite. [Krasner's lemma and Baire category](../../CatLib/FusionCategory/Frobenius/CompactCoefficients.lean)
  supply finite coefficient fields without a generation hypothesis.
  This result concerns the open groups before imposing inertia powers.
  The `shrink` constructor also allows projection after removing extra
  divisors. [The residue argument](../../CatLib/FusionCategory/Frobenius/ShrinkWeights.lean)
  preserves all leading generalized eigenspaces. It requires a
  Frobenius test at each extra loop, with arbitrary positive degree.
* [RigidityGeometry](RigidityGeometry.lean) proves preservation of
  rigidity for pure, geometrically irreducible systems with matching
  point tests. It uses the open tower, inertia powers and either
  finite-quotient detection or a surjective punctured-sphere test.
  For the latter, [SphereWeights](SphereWeights.lean) bounds H¹
  of the test group using a geometric surjection from an affine curve.
  [PowerRigidity](../../CatLib/FusionCategory/Frobenius/PowerRigidity.lean)
  combines this bound with the parabolic cup product and the exclusion of
  middle-weight roots.
* [CurveResidues](CurveResidues.lean) proves `curve_residues` for
  every open subgroup of a function-field Galois group. Fix one
  geometric point and kill inertia everywhere else. The resulting
  pro-ℓ group is free, with the scalar residue relation and prescribed
  residues on cyclic covers. [TowerResidues](TowerResidues.lean) obtains
  the generators from gln's pro-ℓ tower. [SectionResidues](SectionResidues.lean)
  evaluates the characters on the individual sheets.
  [ResidueDuality](../../CatLib/FusionCategory/Frobenius/ResidueDuality.lean)
  derives a lower weight bound from these data, small monodromy and
  an upper bound for ordinary cohomology.
* [CurveDuality](CurveDuality.lean) proves `galois_parabolic_weight`
  for a self-dual pure coefficient system with a rational puncture
  and an eigenclass of bounded inertia. It uses [GaloisWeights](GaloisWeights.lean)
  for the upper bound, [CoverWeights](CoverWeights.lean) for a power
  of Frobenius on the small cover, and [InertiaPowers](InertiaPowers.lean)
  for the error in its action on inertia.
* [DetectingCurves](DetectingCurves.lean) now gives an alternative to
  the sphere. A nonzero eigenclass remains nonzero on any subgroup
  hitting [one finite quotient](../../CatLib/FusionCategory/Frobenius/FiniteSpan.lean).
  [GaloisCosets](GaloisCosets.lean) gets the required geometric cosets
  from an arithmetic quotient. [LineDetection](LineDetection.lean)
  uses the original polynomial maps. Their point at infinity provides
  the rational puncture for the weight argument.
* In [OpenBraidTests](OpenBraidTests.lean) the same curves give
  [density](TowerDensity.lean) for the companion and comparison of
  cohomology for rigidity. [Interpolation](Interpolation.lean) only
  requires a curve through one point in each of finitely many distinct
  degrees, with cost at most linear in their sum. A
  [rational branch](DiskCurves.lean) over each marked divisor supplies
  both local tests using the tame Frobenius relation in gln.
  `theorem11_of_open_tests` is conditional on this geometry and the
  three categorical inputs.
* [ColoredTests](ColoredTests.lean) specializes this reduction to
  [monic polynomials indexed by color](../../CatLib/FusionCategory/Frobenius/ColoredCoordinates.lean).
  [FinitePlaces](FinitePlaces.lean) constructs the Frobenius classes
  and [polynomial pullbacks](PolynomialLines.lean) on the arithmetic
  [quotient by geometric point stabilizers](../../CatLib/FusionCategory/Frobenius/NormalExtension.lean).
  Inertia in the quotient by r-th powers of valuation inertia has
  order dividing r. The Chinese remainder theorem supplies the
  interpolating curves. The
  [bound on their punctures](PolynomialCuts.lean) includes infinity.
  [GaloisDegree](GaloisDegree.lean) determines the degree at omitted
  points. For [a rational branch](BranchTests.lean) it suffices to find
  a conjugate of the mark in the inertia image. The theorem
  `theorem11_of_colored_tests` still requires the geometric realization
  of these maps and branches, the two towers and the three categorical
  inputs. It requires no additional detection hypothesis.
* [TangentialTower](TangentialTower.lean) permits the section of a
  forgetful projection to meet the boundary. A [finite cover](FrobeniusCover.lean)
  kills bounded inertia while keeping a chosen Frobenius. The
  [comparison at a ramified point](RamifiedFrobenius.lean) and
  [descent](PunctureLifts.lean) then give the trace congruences.
  Only the source representation needs the inertia bound.
* [CurveKernels](CurveKernels.lean) uses a single set of inertia
  relations on curves for descent and rigidity. The
  [degree calculation and local Frobenius relation](InertiaRelations.lean)
  allow [a wild error](../../CatLib/FusionCategory/Frobenius/WildResidues.lean)
  in the action on inertia.
* [ChartSystems](ChartSystems.lean) and [OrderedSystems](OrderedSystems.lean)
  give the companion and rigidity tests for the power quotient of the
  [geometric chart group](../../CatLib/FusionCategory/Frobenius/OpenChart.lean).
  Its relations use [inertia along curves](../../CatLib/FusionCategory/Frobenius/CurveInertia.lean)
  over arbitrary finite extensions of the field of constants. The
  [residue calculation](CurveSpecialization.lean) also gives the degree
  at a puncture. Every generator [has a puncture test](CurvePunctures.lean).
  The [resulting tests](ChartCurves.lean) need no separate comparisons
  of local inertia. The proof above replaces both tower hypotheses and
  supplies the comparison on covers.
* [GenericCongruence](GenericCongruence.lean) proves the trace estimate
  near the identity of the generic Galois group without a tower. It uses
  [tame covers of a line](FrobeniusOnLines.lean), [bounded arithmetic
  quotients](LineCongruence.lean) and [limits of point lifts](GenericLimits.lean).
  [Interpolation](FullCurves.lean) and [local expansions](ArcTests.lean)
  detect point inertia using curves surjecting onto a finite quotient.
  This lets [TraceDescent](TraceDescent.lean) extend the estimate to
  the whole open.
  The proof and hypotheses are described in the
  [arithmetic guide](../../papers/P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/Arithmetic.md#a-trace-congruence-at-the-generic-point).
* [GeometricTests](GeometricTests.lean) gives
  `theorem11_of_geometric_tests`. It derives the [chart tests](GeometricCharts.lean)
  from a geometric comparison compatible with Frobenius up to
  conjugation, local conditions on ordered inertia and two towers.
  It uses [the ordered subgroup](../../CatLib/FusionCategory/Frobenius/OrderedQuotient.lean)
  for congruences. On a [collision line](../../CatLib/FusionCategory/Frobenius/CollisionLine.lean)
  two roots differ by cX. The [fixed-root valuation theorem](LocalKummer.lean)
  of gln detects inertia on roots of cX. The resulting
  [test at every prime away from the characteristic](Transverse.lean)
  gives [the full meridian](CollisionBranches.lean) from containment
  in its closed procyclic group. The comparison, local conditions,
  towers and three categorical inputs remain assumptions.
* [`theorem11_of_marked`](MarkedTests.lean) **remains conditional**.
  The arithmetic input `ConfigurationTests` asks for compatible point
  lists, curves of bounded complexity mapping onto prescribed finite
  quotients through each fixed point and every sufficiently high degree
  point, a tower for congruences, descent by inertia, and the open
  and detection tests for rigidity on the constructed groups. The proof
  via finite-field charts avoids these additional tests. The other inputs
  are `RemainingCenterBraids`, `PentagonTests` and `RemainingBoundary`.
  [Fibrations](Fibrations.lean) allows other geometric groups satisfying
  comparison on covers. [Geometry](Geometry.lean) and [Main](Main.lean)
  allow other proofs of rigidity or the congruence condition.

[FrobeniusDivisibility](FrobeniusDivisibility.lean), [Consequences](Consequences.lean),
[ModuleCategories](ModuleCategories.lean) and the intermediate proofs check the transitive
axioms of the imported Langlands theorem, the curve results and their
applications to the paper.
Only `propext`, `Classical.choice` and `Quot.sound` are accepted. Hypotheses
of conditional theorems are parameters and are listed in their statements.

## Reproduce

Use CatLib's pinned toolchain and dependencies, Git and Python 3.12 or
later. Run these commands at the CatLib root. The gln clone only has to
contain the pinned commit. Its working tree can be on another revision.

```sh
lake build $(python integrations/gln/check.py --targets)
work=$(mktemp -d)
git clone --no-checkout https://github.com/constantterm/gln.git "$work/gln"
python integrations/gln/check.py --checkout "$work/gln" --work "$work/build" --keep -j 4
```

The `--targets` command lists the imports to build with Lake. It accepts
the same `--stage` choices as the checker.

The default stage `full` builds 19,382 upstream modules and the local
proofs. It is a large build. Allow several hours and ample space for
the private artifacts. Use `-j` to limit simultaneous Lean processes.
The same command reuses completed modules, with per-module logs under
`$work/build/gln-*/logs`. Use a fresh work directory for a clean build.
The directory must be outside both checkouts.

* `--stage braids` checks the 762-module Teichmüller dependency graph and
  the colored action up to [BraidFrobenius](BraidFrobenius.lean). This uses
  an automorphism with the required action on roots of unity. The full
  stage also checks the local isometric lift.
* `--stage curves` checks the small Galois-side interface and the conversion
  **assuming** `LC`.
* `--stage density` also checks the Chebotarev proof.
* `--stage full` includes the proofs of the function-field theorems and the
  connection to Theorem 1.1.

### Use the theorems in a downstream file

The `--keep` switch saves the import path in `$work/build/gln-full.leanpath`
and retains the compacted local imports when needed. Save the following
as `Example.lean` using the ordinary Lean file format without a `module`
header. The imports include the paper results, the independent cohomology
applications and the characteristic-zero extensions.

```lean
import integrations.gln.ModuleCategories
import integrations.gln.PentagonVariations
import integrations.gln.WeakDimensions
import integrations.gln.BraidLattices
import integrations.gln.QuasiHopfDegrees
import integrations.gln.QuasiIntegrality
import integrations.gln.WeakMatching

open CatLib CatLib.Frobenius CategoryTheory

example : Palcoux.Theorem11 := Gln.theorem11
example : External.EsnaultGroechenig := Gln.esnaultGroechenig

example (H : Type*) [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H]
    [IsSemisimpleRing H] : Algebra.IsOfFrobeniusType ℂ H :=
  Gln.hopf_frobeniusType H

example (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (H : Type*) [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
    [IsSemisimpleRing H] : Algebra.IsOfFrobeniusType k H :=
  Gln.frobeniusType_charZero k H

example (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type*) [Category* C] [BraidedFusionCategory k C] (X S : C) (n : ℕ) :
    Representation.IsSemisimpleRepresentation (braidMultiplicityAction k X S n) :=
  Gln.braid_splitting_charZero k X S n

#print axioms Gln.theorem11_charZero
#print axioms Gln.corollary45_charZero
#print axioms Gln.one_isaacs_charZero
#print axioms Gln.quasi_degree_via_table
#print axioms Gln.corollary13_module_charZero
#print axioms Gln.theorem11_intrinsic
#print axioms Gln.theorem12
#print axioms Gln.theorem14
#print axioms Gln.finite_pentagon
#print axioms Gln.finite_boundary
#print axioms Gln.rigid_pentagon
#print axioms Gln.rigid_boundary
#print axioms Gln.uniform_diagonal
#print axioms Gln.quasi_integrality
#print axioms Gln.esnaultGroechenig
#print axioms Gln.same_degree_density
#print axioms Gln.Modular.eigenvalue_bound
#print axioms Gln.Modular.weak_ordered
#print axioms Gln.number_pentagon_iff
#print axioms Gln.remaining_discrete_iff
#print axioms Gln.pentagon_discrete_iff
```

```sh
LEAN_PATH="$(cat "$work/build/gln-full.leanpath")" lean -DautoImplicit=false Example.lean
```

Keep the referenced build directories in place. After editing any input,
rerun Lake and `check.py --keep` to refresh the path and its contents.
The GLN dependency graph is cached. The integration files are recompiled
in order each time.

### Independent verification

After the full build with `--keep`, [recheck.py](recheck.py) uses the
pinned toolchain's `leanexport` to export the headline theorems and their
transitive dependencies into one temporary file. It checks the same file
with Con-Ron in verified mode and Nanoda with only `propext`,
`Classical.choice` and `Quot.sound` permitted. This requires the
checker binaries in the Lean installation and several additional GB of
temporary space.

```sh
python integrations/gln/recheck.py --work "$work/build" -j 4
```

## Why there is a separate build

The pinned gln revision uses Lean 4.34.1. CatLib uses Lean 4.35.0.
[check.py](check.py) reads the relevant source trees from the pinned
Git object, applies [lean435.patch](lean435.patch) to a private copy and
compiles the transitive imports of the chosen stage. It uses CatLib's
Mathlib. The patch adjusts proof scripts, names and explicit coercions
for that version. See [attribution and license](../../LICENSES/gln/README.md).

On Linux with a low `vm.max_map_count` the legacy Lean import of the
combined libraries can exhaust the per-process mapping limit. The
checker automatically uses [PackMathlib](PackMathlib.lean) there. This
makes a separate copy of the imported private data and interpreter
entries using Lean's module serialization API. It reloads each module
and compares names, constants, values including opaque bodies, and
imports. The full build also does this for the transitive local
imports, freshly on each run. Modules with the Lean module header
use the ordinary split artifacts. The switches `--pack` and `--no-pack` override detection.
Neither checkout, its dependencies nor the kernel settings need to
be changed by the checker.
