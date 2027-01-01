# Ordered cohomology beyond the diagonal

The [arithmetic proof of Theorem 1.1](WeightedProof.md) uses the
four-point sections on the diagonal coefficients. This note describes
the larger families covered by the same construction and the exact
scope of the universal questions from the [reference proof](Main.lean).

## One choice for all lengths and ranks

Fix a positive level $r$. The [ordered group](../../CatLib/FusionCategory/Frobenius/SphereGroup.lean)
on $n$ marks is denoted by $G_n$ here and its profinite completion by
$\widehat G_n$. Let a section mean a [four-point path integral](../../CatLib/FusionCategory/Frobenius/OrderedForms.lean)
with the prescribed naturality, endpoint, cocycle and coboundary rules.

[**Gln.uniform_diagonal**](../../integrations/gln/UniformCohomology.lean)
chooses **one scalar linear functional** on $\mathbb C^{G_4}$ at each
level. Applying it to the coordinates of a cocycle gives an initial
primitive. The other endpoint uses the same functional after exchanging
the two generators. This prescription is independent of the basis
because [coordinatewise evaluation](../../CatLib/FusionCategory/Frobenius/WeightedLifts.lean)
commutes with every linear map. The resulting sections are defined on
all semisimple four-point representations. The compatibility statement
on higher groups holds for the following systems at once.

* All [marked diagonal systems](../../CatLib/FusionCategory/Frobenius/UniformDiagonal.lean)
  in the paper at this twist level, with arbitrary ribbon category,
  word, length and marking.
* All finite images. The cocycle need not factor through the finite
  image of the **linear** representation.
* Semisimple systems for which each simple summand $U$ satisfies
  $H^1(G_n,\operatorname{End} U)=0$. The endomorphism space carries the
  conjugation action. Repeated summands are allowed, and the groups
  $H^1(G_n,\operatorname{Hom}(U,W))$ for inequivalent summands can be
  nonzero.
* More generally, all semisimple systems satisfying
  [RecurrentPlaces](../../CatLib/FusionCategory/Frobenius/UniformOrdered.lean)
  as explained below.

For any five cuts of such a word, one integral on the five flags
restricts to the prescribed four-point integrals on every side in
both directions. In Lean this is [Hodge.Compatible](../../CatLib/FusionCategory/Frobenius/ChamberPrimitives.lean).
The statement includes semisimplicity of these restrictions. In
particular, on five marks it gives the full [SimpleTests](../../CatLib/FusionCategory/Frobenius/OrderedTests.lean)
condition with the choices in the required order.

### Virtually abelian systems and tensor products

[Growth.Torus.mixed_sections](../../CatLib/FusionCategory/Frobenius/MixedSections.lean)
applied to [Gln.uniform_ordered](../../integrations/gln/UniformCohomology.lean)
makes one choice covering the above systems and also all semisimple
[virtually abelian systems](../../CatLib/FusionCategory/Frobenius/AbelianInterpolation.lean).
This includes tensor products of a semisimple recurrent system and a
semisimple virtually abelian system, together with their summands.
[Interpolation](../../CatLib/FusionCategory/Frobenius/InterpolableSystems.lean) allows
the torus characters to move even if they have no finite Frobenius
orbit. The [five-point test](../../CatLib/FusionCategory/Frobenius/AbelianPentagon.lean)
and [joint boundary detection](../../CatLib/FusionCategory/Frobenius/AbelianMonodromy.lean)
apply to semisimple virtually abelian systems. The
[fan argument](../../CatLib/FusionCategory/Frobenius/InterpolatedFans.lean) also treats the
mixed tensor products.

## Which arithmetic actions suffice

Take a coefficient place $\kappa$ identifying $\mathbb C$ with
$\overline{\mathbb Q}_\ell$. For a continuous realization $R$ on the
completion, a return under a testing action $\sigma$ means

$$
L R(x)=R(\sigma^k(x))L\qquad(x\in\widehat G_n)
$$

for some $k>0$ and invertible $L$. In [RecurrentAt](../../CatLib/FusionCategory/Frobenius/UniformOrdered.lean)
one asks for this under every testing action with sufficiently small
word $f$. In `RecurrentPlaces` it holds whenever a finite list
of complex numbers is integral at $\kappa$. The finite list may depend
on the representation. There is also a [fixed-place version](../../integrations/gln/UniformCohomology.lean)
for all semisimple systems satisfying `RecurrentAt` at that
place.

For a finite image, a small word acts trivially on the relevant pairs.
For a rigid simple summand, every translate by a surjective continuous
endomorphism has the same [vanishing property](../../CatLib/FusionCategory/Frobenius/ProfiniteReturn.lean).
The discrete group is finitely generated. There are only finitely
many corresponding [rigid characters](../../CatLib/FusionCategory/Frobenius/FiniteRigidCharacters.lean)
in each rank. A repeat gives equality on the completion by continuity,
and surjectivity cancels the initial iterates. [Character comparison](../../CatLib/FusionCategory/Frobenius/RigidReturn.lean)
gives the desired intertwiner. [Combining the summands](../../CatLib/FusionCategory/Frobenius/RigidSummands.lean)
allows a common multiple of their return times.
For the diagonal systems, the finite bounds come directly from the
[action and recoupling data](../../CatLib/FusionCategory/Frobenius/AdjustmentPlace.lean).

For **one** semisimple system, a return for even one
[good comparison](../../CatLib/FusionCategory/Frobenius/PeriodicTests.lean)
is enough to get potentials. Use the cyclic sum of the $k$ translates
of $R$. Its intertwiner is a [shift with the final entry corrected by
$L$](../../CatLib/FusionCategory/Frobenius/CyclicComparison.lean).
An essential point is to get local splitting without assuming it.
For each $t$ use the sum of generalized eigenspaces of the frame with
$|\lambda|\ge t$. [The two regular actions](../../CatLib/FusionCategory/Frobenius/FilteredRotation.lean)
at a rotation preserve the filtration in opposite directions. The two
filtrations therefore agree. The whole image algebra preserves the
filtration since the interval twists generate. The nondegenerate trace
pairing from **global** semisimplicity now [normalizes the frame](../../CatLib/FusionCategory/Frobenius/GlobalFiltration.lean).
The unit-circle estimate then propagates and
[each crossing pair splits](../../CatLib/FusionCategory/Frobenius/SplittingOnIntervals.lean).
Apply the potential construction to the cyclic sum and
[project](../../CatLib/FusionCategory/Frobenius/ProjectedPotentials.lean)
back to its first component.

To pass from one representation to all the systems above, take any finite
collection. The union of their bounds gives a common coefficient place.
Take the auxiliary prime large enough for all the charts. The [same
Galois element](../../integrations/gln/UniformCohomology.lean) then works
at every length. [Adding trivial summands](../../CatLib/FusionCategory/Frobenius/PaddedPrimitives.lean)
allows a [single spectral prescription](../../CatLib/FusionCategory/Frobenius/UniformPrimitives.lean)
at every rank. [Shifting the initial cut](../../CatLib/FusionCategory/Frobenius/OffsetFrames.lean)
places a five-tree calculation anywhere in a word.
Existence of the vertex primitives says that a vector of endpoint data
and periods belongs to the [image of a linear map](../../CatLib/FusionCategory/Frobenius/ChamberEquations.lean).
Thus all constraints on the scalar functional are linear equations.
[Finite solvability](../../CatLib/FusionCategory/Frobenius/UniformChambers.lean)
gives one functional for the entire collection. The prime and the return
times only enter the finite problems.

## Boundary detection

For an ordered system, it suffices to test a [fan of crossing pairs](../../CatLib/FusionCategory/Frobenius/OrderedFanDetection.lean)
$T_{0j},T_{i,j+1}$ where $0<i<j$ and $j+1<n$. A common primitive on
each pair forces zero period on that step. A potential is therefore
constant along all the paths inserting the intervals. This is
`FanDetection`. It holds whenever one good periodic
comparison is available for the semisimple system.

An active set $A$ need not consist of consecutive marks. To pass from
this fan to the boundary test, suppose a simple representation has a
nonzero class exact on every face. The image of the corresponding affine
action is centerless. Indeed a central element has scalar linear part
by irreducibility. A scalar different from one gives a unique fixed point,
which would be fixed by the group. Central translations lie in the
invariants. In the nontrivial simple case they vanish.

[Doubling the strands](../../CatLib/FusionCategory/Frobenius/ParallelContraction.lean)
and [deleting the inactive ones](../../CatLib/FusionCategory/Frobenius/ActiveProjection.lean)
identify every such quotient with one factoring through $G_{|A|}$.
Both the linear part and the cocycle descend. Each fan pair is tested
inside an [ordered boundary face](../../CatLib/FusionCategory/Frobenius/FanBoundary.lean).
The resulting [rigid boundary theorem](../../CatLib/FusionCategory/Frobenius/RigidBoundary.lean)
and [finite-image theorem](../../CatLib/FusionCategory/Frobenius/FiniteBoundaryDetection.lean)
hold for every allowed active set with at least five marks.

## What a failure of joint detection would imply

For an active set $A$, deletion suffices for the fan argument. To keep
**all** the hypotheses on the class one must also lift an arbitrary
reordering of the smaller group. Divide the original word into packets
with one retained strand per packet. A rotation puts a cut at the end
of the word. Now [exchange entire packets](../../CatLib/FusionCategory/Frobenius/LiftPacketExchange.lean)
to lift the letters of a braid and update the cuts after every letter.
This lifts [both branches by the same braid](../../CatLib/FusionCategory/Frobenius/LiftOrderedFaces.lean).
The descended class is nonzero and exact on every reordered face of
$G_{|A|}$. Conversely, a failure for all marks active is already a failure
of the original test. The [rank estimates](../../CatLib/FusionCategory/Frobenius/FullBoundaryCriterion.lean)
hold automatically for a simple counterexample.

For each fixed length there are [finitely many faces up to pure
conjugacy](../../CatLib/FusionCategory/Frobenius/FiniteFullFaces.lean).
The data are the endpoint permutation and the two sets of marks.
A primitive for the conjugate subgroup is transported back by the
affine action. Thus although the definition quantifies over every
braid we can specialize all the conditions at once.

A second argument gives a restriction on the *number* of possible
counterexamples. Under the [arithmetic action](../../integrations/gln/OrderedReorders.lean),
every change of marking commutes with Frobenius up to a pure conjugation.
Indeed the action on the full braid group fixes the endpoint
permutation. For the standard marking use the frame $P_{ab}$ that
inserts the interval $(a,b]$. Every meridian on either branch admits
a frame $hP_{ab}$ where $h$ is in the closed subgroup of the face.
For an interval surrounding $(a,b]$, [one rotation](../../CatLib/FusionCategory/Frobenius/BranchFrames.lean)
crosses the gap and avoids all the interior cuts.
It follows that a single conjugation [carries the face](../../CatLib/FusionCategory/Frobenius/TransportFullFaces.lean)
into its closure. This argument also works after iteration.

Pull back a continuous cocycle along the action. The stabilizer of a
primitive is closed. The common conjugation therefore [preserves local
exactness](../../CatLib/FusionCategory/Frobenius/IterateFullFaces.lean).
Global nonvanishing persists by density and surjectivity. The orbit
of a failure cannot be periodic. For semisimple systems a return is
[equivalent](../../CatLib/FusionCategory/Frobenius/SpectralReturns.lean)
to finiteness of the set of traces at each word. Consequently some
**single word** has infinitely many traces among failures of this rank,
with the same image algebra and each interval twist conjugate to
the original one.

## How a pentagon obstruction moves

The two orientations of each side must give the prescribed differences
of the **same** five primitives. To transport this condition, a
[single walk](../../CatLib/FusionCategory/Frobenius/FiveSubstitutions.lean)
provides ten comparisons between the five-point action and a
[surjective substitution](../../CatLib/FusionCategory/Frobenius/FourSubstitution.lean)
on the completed four-point group. In particular, semisimplicity on a
side is [unchanged](../../CatLib/FusionCategory/Frobenius/EdgeSubstitution.lean)
along the orbit.

For a compatible system after substitution, push its functional
[along the four-point map](../../CatLib/FusionCategory/Frobenius/SubstitutedWeights.lean).
Conjugating a cocycle changes a primitive by an affine correction. The
[coboundary rule](../../CatLib/FusionCategory/Frobenius/FrameNormalization.lean)
leaves the projection of this correction onto the invariant space.
It is [equal at both ends](../../CatLib/FusionCategory/Frobenius/FrameDifferences.lean)
of a side because the two loops have finite order. The corrections
therefore cancel in the difference, and compatibility [pulls back](../../CatLib/FusionCategory/Frobenius/FivePullback.lean).
Thus a failure persists along every forward iterate. A periodic system
would admit compatible primitives, so a failure forces variation of a
trace at one fixed word.

To express the obstruction by finite data, take
[finite repetitions](../../CatLib/FusionCategory/Frobenius/FiveFailure.lean)
of the five-point representation. A failed set of simultaneous linear
equations gives one failed span test on such a repetition. The
[trace of the repetition](../../CatLib/FusionCategory/Frobenius/SpecializedPentagonFault.lean)
is the number of copies times the original trace. Specialization
[preserves the image algebra](../../CatLib/FusionCategory/Frobenius/SpecializedImages.lean)
even for reducible representations, and keeps this obstruction.

## Reduction to number fields

An [algebraic point](../../CatLib/FusionCategory/Frobenius/AlgebraicPoints.lean)
of the algebra generated by a finite list of complex coefficients over
$\overline{\mathbb Q}$ exists by the Nullstellensatz. Include inverses
of the prescribed nonzero elements. The images of the generators of a
finitely generated group and the values of a cocycle on them then
have entries in a common number field. The construction preserves the
representation and the cocycle equations on **all** group elements.

[Solvability of linear systems](../../CatLib/FusionCategory/Frobenius/SpecializedSpans.lean)
is unchanged after enlarging the finite list enough. The systems may
have infinitely many rows provided that their columns lie in a fixed
finite-dimensional space. This applies to exactness on a subgroup, to
the [trace test for semisimplicity](../../CatLib/FusionCategory/Frobenius/TraceCoordinates.lean),
and to the [augmented span test](../../CatLib/FusionCategory/Frobenius/SpecializedRows.lean)
for the pentagon. Irreducibility is preserved using the span of the
action matrices. One may also [retain the conjugators](../../CatLib/FusionCategory/Frobenius/SpecializedConjugacy.lean)
between interval twists and avoid any given finite list of traces.
Thus a simple failure defined over a number field would give infinitely
many different traces at one word even among failures over number
fields. The field is allowed to vary.

## Remaining universal questions

These stronger questions are independent of the proof of Theorem 1.1.
The [three-point criterion](ArithmeticDensity.md) treats them together.
A uniform bound per degree on certain Frobenius traces in positive
characteristic would give the two conclusions for all semisimple
systems. The following are alternative criteria in characteristic zero.

* [PentagonTests](../../CatLib/FusionCategory/Frobenius/OrderedTests.lean)
  at positive level is [equivalent](../../CatLib/FusionCategory/Frobenius/NumberFieldPentagon.lean)
  to two tests over number fields for semisimple five-point systems
  with no good periodic comparison. One asks for semisimplicity on
  every edge. The other is the [finite-dimensional span condition](../../CatLib/FusionCategory/Frobenius/PentagonEquations.lean)
  on one five-point cocycle, one four-point cocycle and one coboundary.
  The field for a sample contains the entries of both actions, both
  cocycles and the auxiliary vector. No simultaneous choice is left.
  Equivalently, [Gln.pentagon_discrete_iff](../../integrations/gln/PentagonVariations.lean)
  asks that, at each word, only finitely many traces occur among such
  failures of a fixed rank with fixed image algebra and interval conjugacy
  classes. In this criterion the span test may use finite repetitions.
* For level $r\ge 3$, [RemainingBoundary](../../CatLib/FusionCategory/Frobenius/OrderedTests.lean)
  in all lengths at least six is [equivalent](../../CatLib/FusionCategory/Frobenius/NumberFieldBoundary.lean)
  to joint detection for simple number-field systems on full sets of
  at least six marks with no good periodic comparison, testing just
  cocycles over number fields. Equivalently, by
  [Gln.remaining_discrete_iff](../../integrations/gln/NumberFields.lean),
  it suffices to prove finiteness of possible traces at each word among
  these failures with fixed rank and interval conjugacy classes.
  A simple counterexample would have infinite image and nonzero first
  cohomology on its endomorphisms. Its existence is not asserted.

See the [GLN build and independent verification](../../integrations/gln/README.md#reproduce)
for the unconditional Lean declarations.
