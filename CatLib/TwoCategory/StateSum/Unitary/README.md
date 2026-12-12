# Unitary 2-cells and pointed state sums

Import `CatLib.TwoCategory.StateSum.Unitary.Braided` and
`CatLib.TwoCategory.StateSum.Unitary.Sewing`. The standalone client
[Tests/HigherUnitary.lean](../../../../Tests/HigherUnitary.lean) includes
the graded Hilbert presentation of the Fibonacci category and the
nontrivial Klein four-group twist.

## Reflecting string diagrams

A 1-cell is a strand and a 2-cell is a box. CatLib writes vertical
composition in diagram order. In [Basic](Basic.lean) reflection acts
on a box `u` by `dagger u`, reverses vertical order, and preserves
the left-to-right order of neighbouring boxes by interchange.
Reflecting the two triangle diagrams gives
`DaggerBicategory.reverse`, an involutive correspondence between
adjunctions `f ⊣ g` and `g ⊣ f`.

`DaggerBicategory` asks for local daggers, compatibility with whiskering
and unitary coherence. This part works even without vector spaces of
2-cells. [Chen, Hernández Palomares, Jones and Penneys, Definition 2.2](https://arxiv.org/pdf/2105.12010#page=5)
also require conjugate linearity for their dagger. In CatLib this
enters at `CStarBicategory`, with bilinear composition and local
[C*-categories](../../../CategoryTheory/Dagger.lean). The latter carry
positive squares and complete submultiplicative morphism norms satisfying
the C*-identity. The paper describes the norm spectrally.

* [Norm](Norm.lean) derives contractivity of complex-linear dagger
  functors through the induced star homomorphisms on endomorphism
  C*-algebras. Faithful functors are isometric. In particular
  `norm_horizontal_le` bounds a row of two boxes by the product of
  their norms. Gluing a row to its reflection squares its norm.
* [Functors](Functors.lean) proves closure of dagger pseudofunctors
  and transformations with unitary naturality under composition.
  Taking pointwise adjoints preserves modification naturality and
  defines a dagger on each such transformation category.
* [Deloop](Deloop.lean) and [Gray](Gray.lean) relate the constructions
  to `MonoidalSingleObj` and `EndMonoidal`. Delooping a unitary fusion
  category gives a locally finite semisimple C*-bicategory with
  adjoints. A simple object in this setting has a unitary fusion
  category of loops.
* [Braided](Braided.lean) proves that a braiding is unitary exactly
  when the tensor pseudofunctor of its delooping is dagger.
  `Gray.IsFusion.unitaryBraidedOmega` constructs a bundled unitary
  braided fusion category of loops from a Gray fusion structure and a
  dagger tensor pseudofunctor. The crossing comes from the compositor,
  the two unitors and change of base.

## The pointed case

[Pentagon](Pentagon.lean) uses the group-order torsion representative
from [higher rigidity](../../Structural/Rigidity/README.md). The phase
projection `ℂˣ →* Circle` fixes every root of unity. Applying the
projection to the gauge onto a torsion representative and composing
with the inverse projected gauge proves `Unitary.polar_gauge`. Every
complex scalar pentagonator of a finite group therefore admits a
canonical phase representative up to an identity-degree gauge.
`Unitary.fourthEquiv` is a bijection of the corresponding ordinary
fourth cohomology classes.

[Pointed](Pointed.lean) realizes the phase pentagonator, its comparison
and its changes as unitary isomorphisms of transformations.
[Scalar](Scalar.lean) and [Embedding](Embedding.lean) embed the phase
bicategory into a many-object C*-bicategory with complex lines as
2-cell spaces. `Unitary.Line.unitaryEquiv` identifies precisely the
unitary isomorphisms in each such space with the original phases.
Neither the phase skeleton nor these scalar lines include all sums
or condensation splittings.

## Orientation and positivity

The local operators follow the pointed specialization of
[Douglas and Reutter, Definition 3.3.8](https://arxiv.org/abs/1812.11933).
[Evaluation](Evaluation.lean) expresses the closed partition function
using actual 2-cell adjoints for the negatively oriented simplices.
[Reflection](Reflection.lean) uses the boundary calculation of
[Stokes](../Pointed/Stokes.lean) to prove `Z_opposite` and
`norm_Z_le`. Reversing all orientations conjugates the partition
function. Its modulus is at most the normalized count of legal fields.

[Gram](Gram.lean) gives a further positivity statement. For a finite
family of chains on a common vertex set, assume the active edges
agree and every pair `C i ++ opposite (C j)` is closed. Then the
matrix of these partition functions is a positive multiple of
`S * Sᴴ` where row i records the phase amplitudes of legal fields on
`C i`, extended by zero elsewhere. This identifies every edge variable
in the paired chains, including shared internal edges.

## Sewing along a boundary

[Sewing](Sewing.lean) keeps the two interiors independent.
`StateSum.Boundary.sewn` fixes the seam vertices `S`, replaces interior
vertices `U` by two disjoint copies `Bool × U`, and reverses the
orientation of the second filling. The following hypotheses apply to
each filling separately.

* `Fits p C` says that the observations `p` enumerate all active
  oriented edge pairs of `C` with both endpoints in `S`. These include
  the diagonal pairs. Observations may repeat.
* `Fills P Q C` prescribes lists of positive and negative ordered
  boundary tetrahedra, allowing internal tetrahedra with opposite signs
  to cancel in pairs. `Fills.closed` proves cancellation on a double.

For a unitary twist the sewn matrix is positive semidefinite under
the first hypothesis alone. For an arbitrary complex twist,
`Boundary.positive_of_fills` uses both hypotheses and the gauge to
the phase representative. Each row of the Gram factor sums over all
extensions of a fixed boundary coloring, divided by the gauge volume
of that filling's interior. The Gram product is divided once by the
gauge volume of the active seam vertices. The rank is bounded by the
number of boundary colorings, independently of the size of the bulk.

These are results about finite oriented simplicial chains for the
pointed state sum. Extension to a general fully extended unitary
TQFT remains open here.
