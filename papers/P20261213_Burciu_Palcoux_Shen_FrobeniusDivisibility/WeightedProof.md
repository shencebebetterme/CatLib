# An arithmetic proof of Frobenius divisibility

The [full Lean build](../../integrations/gln/README.md#reproduce) proves Theorem 1.1 of
[Burciu, Palcoux and Shen](https://hexagonmath.org/pdf/2612.01644v4).
For a simple object $X$ of a complex fusion category $\mathcal C$, put
$D=\dim(\mathcal C)$ and let $|X|$ be the positive square root of the
squared norm. The three algebraic integers are

$$
\frac{D^2}{|X|^2},\qquad \frac{D}{|X|},\qquad
\frac{D}{d_p(X)}\quad\text{for every pivotal structure }p.
$$

The first two statements hold even when there is no pivotal structure.
[`Gln.theorem11_intrinsic`](../../integrations/gln/FrobeniusDivisibility.lean)
allows independent universes for objects and morphisms. `Gln.theorem11`
has the exact type [`Palcoux.Theorem11`](Main.lean) used by the reader.

## Where the argument changes

The arithmetic proof uses the same [spectral reduction](../../CatLib/FusionCategory/Frobenius/Proposition41.lean)
and [diagonal disk argument](../../CatLib/FusionCategory/Frobenius/DiskRigidity.lean)
as the reader. The change is in the proof of their inputs. In particular,
the five-point relation for periods and detection of first cohomology
both follow from a single assignment of a vector to each parenthesization.

| Input of [`theorem11_of_weighted_actions`](Main.lean) | Proof with [GLN](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) | Use |
| --- | --- | --- |
| `Sphere.ConfigurationIntegrality` | [`Gln.configuration_integrality`](../../integrations/gln/ConfigurationIntegrality.lean) | Integral spans for rigid colored braid representations |
| `Growth.WeightedPentagons` | [`Gln.Tripod.weighted_pentagons`](../../integrations/gln/WeightedPentagons.lean) | Splitting on three blocks and changes of fusion bases |
| `Growth.OrderedWeights` | [`Gln.ordered_weights`](../../integrations/gln/OrderedWeights.lean) | A common action on all the marked intervals of an ordered word |

The [two-input version](Main.lean) `theorem11_of_ordered_weights`
extracts the tripod test from the [one-strand instance](../../CatLib/FusionCategory/Frobenius/WeightedDiskGeometry.lean)
of the ordered action. For the separate tripod theorem the number of
strands is immaterial. Only its two-generator word and weight bounds
are needed.

The [arithmetic guide](Arithmetic.md) gives the first proof, including
[specialization on covers](Arithmetic.md#comparison-on-covers), and the
[three-strand argument](Arithmetic.md#three-strands-from-a-marked-frobenius).
Both use the function-field theory. Here we explain how to go from
three strands to the diagonal representations of all lengths, and how
to make the periods compatible.

## The common action

Fix a ribbon fusion category, a finite list $w$ of simple labels of
length $n>0$, and the positive twist level $r$. The
[coefficient space](../../CatLib/FusionCategory/Frobenius/SphereBlock.lean)
is the dual of the invariant tensors of the diagonal word in the product
with the reverse braiding. Equivalently the coefficient action is
conjugation on the endomorphisms of the original block. On the ordered
cover the action factors through [`Ordered r n`](../../CatLib/FusionCategory/Frobenius/SphereGroup.lean),
the pure braid group with outer twists killed and $r$-th powers of disk
twists killed. Write $G$ for its profinite completion. It is generated
topologically by interval twists $T_{ij}$, with the cut indices between
$0$ and $n$.

For $a<b<c<d$ the move from one tree to the next has group element

$$
R_{abcd}=f(T_{ac},T_{bd}),
$$

where $f$ is one word in the free profinite group on two generators.
We multiply on the left, so a step from $g$ ends at $R_{abcd}g$.
Let $P_{ij}$ be the product of moves inserting parentheses about the
interval $(i,j]$ starting in the left-associated tree. The
[recursion](../../CatLib/FusionCategory/Frobenius/IntervalRegrouping.lean)
starts with $P_{i,i+1}=1$ and reads
$P_{i,j+1}=R_{0ij(j+1)}P_{ij}$. Degenerate moves in this formula are
the identity.

The [ordered action](../../integrations/gln/OrderedAction.lean) gives a
continuous surjective endomorphism $\sigma$ with

$$
P_{ij}\,\sigma(T_{ij})=T_{ij}\,P_{ij}.
$$

The [choice of word](../../integrations/gln/OrderedWeights.lean) gives
the pentagon, $f(y,x)=f(x,y)^{-1}$, and the weight estimates with this
same $\sigma$. The construction uses [one chart](../../integrations/gln/OrderedChart.lean)
from an open subgroup of the profinite fundamental group of the
three-punctured line onto $G$. The chart kills the relevant inertia
over one puncture and is compatible with the action up to changes of
base points. The weight test holds on every positive iterate. These
facts let us test the representation on a curve even for large $n$.

## Transport on the actual coefficient space

Choose a coefficient place $\ell$ and an identification of $\mathbb C$
with an algebraic closure of $\mathbb Q_\ell$. Continuity below refers
to this place. Absolute values of complex eigenvalues still refer to the
usual complex norm. The [preparation lemma](../../CatLib/FusionCategory/Frobenius/PreparedActions.lean)
proves three facts for each marking at one place.

1. The restriction extends to a continuous representation $\rho$ of $G$.
2. Each pair $\rho(T_{ac}),\rho(T_{bd})$ for $a<b<c<d$ acts semisimply.
   Group the three consecutive blocks between the cuts. The
   [mixed-label theorem](../../integrations/gln/CenterBraids.lean)
   applies to their simple summands. [Exterior factors](../../CatLib/FusionCategory/Frobenius/ExteriorMultiplicity.lean)
   preserve splitting. The correction from crossings to twists consists
   of [commuting finite-order operators](../../CatLib/FusionCategory/Frobenius/PairCorrections.lean).
3. For every sufficiently small pentagon word $f$ there exists an
   invertible $U$ with
   $[\rho(T_{ij}),\rho(P_{ij})U]=0$ for all intervals. To get $U$,
   [lift the recoupling](../../CatLib/FusionCategory/Frobenius/NaturalRecoupling.lean)
   to a natural change of tensorators. Its [action on a parenthesized word](../../CatLib/FusionCategory/Frobenius/AdjustedFolds.lean)
   changes by $R_{abcd}$ at a rotation. Opening up each required block
   in the [colored word](../../CatLib/FusionCategory/Frobenius/ColoredFrames.lean)
   gives the commutation relation. [Duality](../../CatLib/FusionCategory/Frobenius/ContragredientFrames.lean)
   gives it on the coefficients.

For the chosen arithmetic word it follows that
$U\rho(x)=\rho(\sigma x)U$. First use the formula for $P_{ij}$ on
each interval, then use density. Only finitely many markings need to
be handled at once, by [passing to permutation representatives](../../CatLib/FusionCategory/Frobenius/CompatibleMarkings.lean).

## A spectral gap for cocycles

For an invertible complex operator $L$ define $|L|_{\rm sp}$ to be
multiplication by $|\lambda|$ on the full generalized $\lambda$-eigenspace.
The [functional calculus](../../CatLib/FusionCategory/Frobenius/SpectralProducts.lean)
is compatible with products in the following sense. If a bilinear
map intertwines $L_1,L_2$ with $L_3$, then it intertwines the three
operators obtained by this construction. This works in the presence
of Jordan blocks.

Write $U_g=\rho(g)U$. If $g$ and $h=R_{abcd}g$ are adjacent, $U_g$
commutes with the first twist and $U_h$ with the second. Apply the
[weight estimates](../../CatLib/FusionCategory/Frobenius/RegularWeights.lean)
to the two regular actions of the algebra of the pair. Its trace
pairing is nondegenerate by the three-block splitting. Duality between
left and right gives [equality of the spectral operators](../../CatLib/FusionCategory/Frobenius/WeightTransfer.lean)

$$
|U_h|_{\rm sp}=|U_g|_{\rm sp}.
$$

In particular $|U|_{\rm sp}$ commutes with every interval twist, since
we can move to the tree at $P_{ij}$. [Normalize](../../CatLib/FusionCategory/Frobenius/CommonWeights.lean)
$U$ by multiplying it by $|U|_{\rm sp}^{-1}$. It remains an intertwiner,
and every reachable $U_g$ now has spectrum on the unit circle.

There are two applications of the curve estimate.

* The [action on the image algebra](../../CatLib/FusionCategory/Frobenius/OrderedSplitting.lean)
  is induced by conjugation by $U$. The weight test on the chart gives
  semisimplicity of $\rho$.
* Apply the same test to a **triangular extension** by a family of
  cocycles. If the parameter operator also has spectrum on the unit
  circle, the block operator on the extension satisfies the same
  spectral condition. Splitting the extension makes those cocycles
  coboundaries. This step uses [avoidance at the auxiliary prime](../../CatLib/FusionCategory/Frobenius/PrimaryAvoidance.lean)
  for the original system and the [upper triangular action](../../CatLib/FusionCategory/Frobenius/UniversalExtension.lean).
  The auxiliary prime can be chosen for a finite family before selecting
  $f$, as in [`Association.simultaneous`](../../CatLib/FusionCategory/Frobenius/SimultaneousPotentials.lean).

The space of continuous cocycles is finite dimensional since the discrete
group is finitely generated and dense. Remove the generalized eigenspaces
on the unit circle. The [remaining family](../../CatLib/FusionCategory/Frobenius/CocycleWeights.lean)
$B_x\colon H\to V$ still represents every cohomology class. It satisfies

$$
B_{xy}=\rho(x)B_y+B_x,\qquad U B_x=B_{\sigma(x)} A,
\qquad \operatorname{Spec}(A)\cap S^1=\varnothing
$$

for an invertible $A$ on $H$. The [passage from discrete cocycles](../../CatLib/FusionCategory/Frobenius/PotentialsFromWeights.lean)
allows the conclusions to be applied to ordinary group cohomology.

## One primitive at each tree

For a reachable $g$, define $v_g\colon H\to V$ by the equation

$$
U_g v_g - v_g A = B_g A.
$$

The [operator on the left is invertible](../../CatLib/FusionCategory/Frobenius/FramePrimitiveEquation.lean)
by the disjoint spectra. Subtract the coboundary of $v_g$ and write
$C_g(x)=B_x-\rho(x)v_g+v_g$. The cocycle law gives

$$
g\sigma(x)=yg\quad\Longrightarrow\quad U_g C_g(x)=C_g(y)A.
$$

Thus $C_g(x)=0$ for every twist fixed at this tree. In particular
$v_g$ is a primitive on all those twists simultaneously.

For a rotation write $k=R_{abcd}$, $h=kg$, and let $\iota$ evaluate
the two free generators at $T_{ac},T_{bd}$. The change of variables
on the free group is [`forward f`](../../CatLib/FusionCategory/Frobenius/MarkedRotations.lean),
which sends $x$ to $x$ and $y$ to $f^{-1}yf$. Write it as $\alpha$.
The identity
$g\sigma(\iota z)=\iota(\alpha z)g$ propagates the preceding formula
to every word in this pair. There is also a useful constraint on
the difference $v_g-v_h$. We have

$$
(v_g-v_h)-U_h(v_g-v_h)A^{-1}=C_g(k).
$$

The span of the maps $C_g(\iota z)$ is stable under the operator
on the left. Its restriction is injective, hence surjective onto
that span. Consequently [the difference belongs to the span](../../CatLib/FusionCategory/Frobenius/FramePrimitiveGap.lean).
This pins down the vector even when the pair has a common fixed space.

## Why one four-point section works

The objective is a natural assignment of periods. Choosing a solution
of two separate coboundary equations would leave arbitrary invariant
vectors at the endpoints. The [spectral choice](../../CatLib/FusionCategory/Frobenius/SpectralPrimitives.lean)
is a single linear functional on scalar functions of the four-point group.
Apply it to vector-valued functions coordinatewise. It therefore commutes
with every linear intertwiner. The value at the other endpoint is obtained
by exchanging the two generators.

Here is what determines the choice for the rotations above.

1. Lift the scalar functions to the profinite free group continuously at
   $\ell$. Precomposition by $\alpha$ acts on these functions. The
   [coordinates of coboundaries](../../CatLib/FusionCategory/Frobenius/RotationSpectra.lean)
   for the pair lie in the sum of generalized eigenspaces on the unit
   circle. Those of the shifted cocycle $C_g$ lie in the complementary
   sum, by $U_g C_g(\iota z)=C_g(\iota(\alpha z))A$.
2. [Disjointness](../../CatLib/FusionCategory/Frobenius/SpectralCoordinates.lean)
   permits prescribing zero on such shifted cocycles while solving the
   initial endpoint equation on coboundaries. The proof imposes a
   [support condition](../../CatLib/FusionCategory/Frobenius/PrescribedPrimitives.lean)
   on every further shift. It treats any finite collection together
   using a direct sum, then solves the [simultaneous linear equations](../../CatLib/FusionCategory/Frobenius/SimultaneousWeights.lean)
   to obtain a functional on all the required coordinates.
3. At the other end the inverse rotation and $f(y,x)=f(x,y)^{-1}$
   give the corresponding zero prescription for $C_h$. The span
   constraint above now identifies the actual [period of the edge](../../CatLib/FusionCategory/Frobenius/RotationPeriods.lean)
   with $v_g-v_h$, evaluated on the chosen parameter in $H$.

The resulting [`FourForms`](../../CatLib/FusionCategory/Frobenius/WeightedIntervals.lean)
is defined on every semisimple four-point system on this coefficient
space. The edge formula is required for the prepared representations.
One choice works for the whole list of markings, and inversion of an
edge negates its period.

## The two cohomology conclusions

The [five trees](../../CatLib/FusionCategory/Frobenius/FiveFrames.lean)
can be reached along the paths $u\to v\to w\to z$ and
$u\to t\to z$. The cabled word pentagon identifies the final group
elements. Write $p_u$ for the vector assigned to the first tree, and
likewise for the others. For a fixed parameter, the two paths give

$$
(p_u-p_v)+(p_v-p_w)+(p_w-p_z)
  =p_u-p_z=(p_u-p_t)+(p_t-p_z).
$$

Transport back to the disk coordinates reverses four of the readings.
With the signs in [`FiveCuts`](../../CatLib/FusionCategory/Frobenius/FivePeriods.lean)
this is exactly $t_0-t_1+t_2-t_3+t_4=0$.
[The formal comparison](../../CatLib/FusionCategory/Frobenius/MarkedPentagon.lean)
uses the same normalization for all cuts of a given cocycle. There is
no independent choice of the primitive at a shared vertex.

Now suppose a class vanishes under every four-disk restriction.
Each crossing pair in the [cut test](../../CatLib/FusionCategory/Frobenius/CutFour.lean)
then has a common primitive. Its period is zero by exactness on
coboundaries. Apply this to the steps $0,i,j,j+1$ in the construction
of $P_{ij}$. The vectors stay constant along those paths. Therefore
the initial vector is a primitive for every interval generator needed
on the pure subgroup. [Passing back to the colored group](../../CatLib/FusionCategory/Frobenius/MarkedDetection.lean)
uses its finite permutation quotient. The original class vanishes.

These are [`Gln.five_periods` and `Gln.disk_detection`](../../integrations/gln/FrobeniusDivisibility.lean),
for every positive length. They give [disk rigidity](../../CatLib/FusionCategory/Frobenius/WeightedDiskGeometry.lean).
Together with configuration integrality this proves Proposition 4.1,
and hence Theorem 1.1. The proof never needs an assertion that an
arbitrary semisimple complex local system admits a compatible arithmetic
action.

## Other results

The [all-degree argument](../../CatLib/FusionCategory/Frobenius/WeightedBraidSplitting.lean)
uses the semisimple ordered action on the diagonal for a word of length
$n+1$. Fixed vectors lift on that representation, hence also on the
image of the ordered group. The [conjugation test](../../CatLib/FusionCategory/Frobenius/PureStep.lean)
and [bending the last strand](../../CatLib/FusionCategory/Frobenius/BendSplitting.lean)
recover splitting in degree $n$. [Sphericalization and the center](../../CatLib/FusionCategory/Frobenius/CenterSplitting.lean)
remove the ribbon hypothesis. Thus the full proposition `External.PureBraids`
also follows.

The following declarations use the namespace `CatLib.Frobenius.Gln`.

| Statement | Lean entry point |
| --- | --- |
| All degrees, pure and full braid groups | [`pure_braids`, `braid_splitting`](../../integrations/gln/Consequences.lean) |
| Corollary 4.5, a common number field and braid lattices | [`corollary45`](../../integrations/gln/Consequences.lean) |
| Theorem 1.1 with specified double-dual isomorphisms, 1-Isaacs, Proposition 9.1 | [`theorem11_full`, `one_isaacs`, `proposition91`](../../integrations/gln/Consequences.lean) |
| Theorem 1.2 and strong Frobenius for pseudo-unitary categories | [`theorem12`, `strong_of_pseudoUnitary`](../../integrations/gln/ModuleCategories.lean) |
| Corollary 1.3 on based rings and simple modules over semisimple complex quasi-Hopf algebras | [`corollary13_basedRing`, `corollary13_module`](../../integrations/gln/Consequences.lean) |
| Kaplansky's sixth conjecture over $\mathbb C$ | [`hopf_frobeniusType`, `simple_degree_dvd`](../../integrations/gln/Consequences.lean) |
| Theorem 1.4, equation (1.2) and Corollary 10.2 | [`theorem14`, `equation1_2`, `corollary102`](../../integrations/gln/ModuleCategories.lean) |
| Component and double coset quotients | [`equation10_6_integral`, `corollary10_7_simple`](../../integrations/gln/ModuleCategories.lean) |

The categorical quotients need no extra geometric assumption. The local
Frobenius–Perron assertions retain their stated hypothesis on the smaller
category. Pseudo-unitarity there suffices by `Gln.strong_of_pseudoUnitary`.
The general Frobenius–Perron conjecture for arbitrary fusion categories
is a separate question.

## Characteristic zero

For an algebraically closed field $k$ of characteristic zero,
[`Gln.theorem11_charZero`](../../integrations/gln/FieldDivisibility.lean)
gives the intrinsic square, $D/z$ for **either** square root $z$ of the
squared norm, and $D/d_p(X)$ for every pivot $p$. The universes of the
field, objects and morphisms are arbitrary.

A [monoidal functor](../../CatLib/FusionCategory/Frobenius/SemilinearNorm.lean)
that acts on scalar endomorphisms of the unit by a field embedding
preserves the two cup–cap scalars. This lets us pass to a
[countable field of definition](../../CatLib/FusionCategory/Frobenius/FieldDivisibility.lean)
and then shrink the field. In the resulting [number-field form](../../CatLib/FusionCategory/Frobenius/RecouplingDivisibility.lean),
the inverse squared norm at each label is the product of two vacuum
entries. Evaluating those entries in $k$ and in $\mathbb C$ compares
the individual squared norms and their sum $D$. The argument
does not require an embedding $k\to\mathbb C$. For the pivotal
quotient, the [finite order of the slope](../../CatLib/FusionCategory/Frobenius/PivotalDivisibility.lean)
gives integrality after multiplying the intrinsic square by
$d_p(X^*)/d_p(X)$.

For Corollary 1.3 one can instead specialize a **single simple degree**.
A simple of dimension $n$ over an algebraically closed field gives a
[full matrix quotient](../../CatLib/HopfAlgebra/Descent/MatrixQuotients.lean)
of size $n$. Keep the structure constants, the coefficients of a
normalized integral, the quotient matrices and preimages of the
matrix units in one finitely generated algebra. A complex point keeps
the dimension of the algebra, semisimplicity and surjectivity of the
quotient. For the [quasi-Hopf case](../../CatLib/HopfAlgebra/Descent/Quasi/Specialize.lean)
the same model carries the associator, its inverse and the antipode
data. Hence the complex result gives the numerical divisibility
$n\mid\dim_k H$. The matrix-quotient version only needs characteristic
zero. Algebraic closedness is used in obtaining the quotient for every
simple module.

* [`Gln.frobeniusType_charZero` and `Gln.simple_degree_dvd_charZero`](../../integrations/gln/Kaplansky.lean)
  give Kaplansky’s sixth conjecture in characteristic zero.
* [`Gln.quasiHopf_frobeniusType_charZero` and `Gln.corollary13_module_charZero`](../../integrations/gln/QuasiHopfDegrees.lean)
  give Corollary 1.3 over the same fields.

There is a second proof over algebraically closed fields. The
[fusion table](../../CatLib/FusionCategory/Frobenius/WeakFieldDimensions.lean)
has a complex realization with the same FP dimensions. In the weakly
integral case this realization is pseudo-unitary. The resulting FP
quotient gives divisibility in the original based ring and, applied to
the table of the module category of a semisimple quasi-Hopf algebra,
[ordinary divisibility](../../CatLib/FusionCategory/Frobenius/QuasiWeakDimensions.lean)
of the simple degree. [WeakDimensions](../../integrations/gln/WeakDimensions.lean)
also proves 1-Isaacs, allowing any virtual class in the numerator.

[Corollary 4.5](../../integrations/gln/BraidLattices.lean) extends to
the same fields. A common braided form identifies the
[matrices of the crossings](../../CatLib/FusionCategory/Frobenius/SemilinearBraids.lean)
in bases obtained by transporting inclusions and their dual projections.
Complete reducibility is a [trace pairing test](../../CatLib/FusionCategory/Frobenius/TraceBaseChange.lean)
on finite sums, so it passes in both directions. This works on every
finite-index subgroup preserving the colors. The common form descends
to a [split braided category over one number field](../../CatLib/FusionCategory/Frobenius/SplitBraidDescent.lean)
before any palette or word is specified. The integral traces provide
a [full invariant projective lattice](../../CatLib/FusionCategory/Frobenius/BraidFieldLattice.lean)
in each realization over that field.

## Scope of the comparison

The original [four reference inputs](../../CatLib/FusionCategory/Frobenius/ReferenceReduction.lean)
are useful for comparing proofs. Lean proves both `Gln.pure_braids`
and [Gln.esnaultGroechenig](QuasiRigid.md) in their stated generality.
The second uses the cyclic disk-twist model of local cohomology and
allows quasi-unipotent twists. The proof of Theorem 1.1 needs only its
finite-order case. For the other two inputs the arithmetic proof gives
the required conclusions on the diagonal systems. The
[universal tests](../../CatLib/FusionCategory/Frobenius/OrderedTests.lean)
`PentagonTests` and `RemainingBoundary` range over other representations
too. The [ordered cohomology guide](OrderedCohomology.md) gives the
uniform results for these representations, including every finite image
and every semisimple system with rigid simple summands. It also covers
semisimple virtually abelian systems. A [three-point criterion](ArithmeticDensity.md)
would settle both universal questions. The remaining condition is a
bound on the number of distinct Frobenius traces per degree.

The ordinary [reader](Main.lean) checks all implications from the two
arithmetic inputs using CatLib and its regular dependencies. The
[separate build](../../integrations/gln/README.md#reproduce) checks the
inputs and the unconditional applications. Its axiom checks accept only
`propext`, `Classical.choice` and `Quot.sound`.
