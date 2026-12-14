# Bicategories and fusion 2-categories

[Definitions and theorem audit](Audit/README.md) · [Lean imports](../TwoCategory.lean) · [Papers 81–90](../../papers/Influential/Higher.md) · [Papers 91–93](../../papers/Influential/HigherAlgebra.md) · [Algebras and higher Morita theory](HigherAlgebra.md) · [Papers 94–98](../../papers/Influential/HigherCenters.md) · [Papers 99–100](../../papers/Influential/HigherCondensation.md) · [Papers 101–104](../../papers/Influential/PointedHigher.md) · [Papers 105–108](../../papers/Influential/Structural.md) · [Papers 109–113](../../papers/Influential/StateSum.md) · [Reconstruction examples](../../Tests/TwoReconstruction.lean)

Import `CatLib.TwoCategory` and open `CategoryTheory CatLib CatLib.TwoCategory`. For a smaller import, follow the file links below. The notation `f ≫ g` applies `f` first. In particular `Hom(G,X)` is a **left** module over `End(G)` by precomposition and the action on the regular module by its endomorphisms is right multiplication.

## Main results

* [Reconstruction](Reconstruction.lean) proves that a finite semisimple 2-category is biequivalent to modules over the multifusion endomorphism category of a generator. In the connected case any simple object works.
* [Loops at the tensor unit](Fusion.lean) inherit a braiding from interchange. For a fusion 2-category over an algebraically closed field they form a braided fusion category. [The connected comparison](Connected.lean) combines the two results at the tensor unit in characteristic zero.

```lean
import CatLib.TwoCategory
open CategoryTheory CatLib CatLib.TwoCategory

#check Comparison.exists_reconstruction
#check Comparison.reconstruction
#check Comparison.reconstructionAtSimple
#check Gray.IsFusion.omega
#check Gray.IsFusion.reconstruction
#check Gray.IsFusion.stronglyFusion_iff_omega_vec
```

### Relative Deligne products

For a fusion category `C` over an algebraically closed field `k` of characteristic zero,
import [`CatLib.TwoCategory.Modules.Relative`](Modules/Relative.lean).
`Bimodules.monoidal k C` bundles the relative tensor, regular unit, three
pseudonatural equivalences, four invertible modifications and their higher
coherence laws. The [general interface](Monoidal.lean) allows a weak tensor
on any bicategory. The bimodule instance has strict composition.
See the [client tests](../../Tests/RelativeBimodules.lean) for the laws and
their evaluations on vector spaces. [Spherical descent](Modules/Relative/Pivotal.lean)
applies this structure to the second implication of Chen's Theorem A.

### The proof of reconstruction

The comparison sends `X` to `Hom(G,X)`, an arrow `f` to postcomposition by `f`, and a 2-cell to its left whiskerings. The two parts of the proof use different hypotheses.

| Result | Argument |
| --- | --- |
| [Local equivalence](LocalEquivalence.lean) | Suppose `G` generates, the hom categories are finite semisimple and all 1-cells have adjoints. [Detection](Detection.lean) recovers equality of 2-cells from their whiskerings. [Fullness](FullyFaithful.lean) glues module transformation components across sums and descends along a condensation. [Resolving the identity](Resolution.lean) through `G` expresses a module functor as a retract of a sum of representable ones. Splitting the resulting idempotent in the source hom category gives the missing 1-cell. |
| [Essential surjectivity on objects](Reconstruction.lean) | Assume local finite semisimplicity, adjoints and splittings of 2-condensation monads. Over an algebraically closed field of characteristic zero, [present a module](Modules/Presentation.lean) by a separable algebra in `End(G)`. Split it in the source. The [internal endomorphism algebra](SplitHom.lean) of its splitting arrow is the given algebra. Split-epic evaluation gives the required [module equivalence](ReconstructionLemma.lean). This part works for any `G`. |

The global theorem uses `Bicategory.{w,max v w} B` and `ModCat.{w,max v w} k (EndMonoidal G)`. This size convention accommodates the category of modules over an internal algebra. Local equivalence works with independent universes. The [biequivalence](Biequivalence.lean) consists of a pseudofunctor, equivalences on the hom categories and essential surjectivity up to adjoint equivalence. The comparison is linear on each hom category.

## Phase 0 · Mathlib audit and bicategories

The [executable audit](../../Tests/TwoAudit.lean) imports only the [pinned Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory). It checks declarations, synthesizes the bicategory of Cat-valued pseudofunctors, and exercises three coherence tactics. The first two columns below refer to Mathlib and CatLib respectively.

| Existing interface | Extension in this library |
| --- | --- |
| `Bicategory`, `Bicategory.Strict`, `Pseudofunctor`, `StrictPseudofunctor`, `Pseudofunctor.StrongTrans` and its `Modification` | [Biequivalence criteria and composition](Biequivalence.lean), [strict targets](StrictTarget.lean) and [strictification](Strictification.lean) through the image of representables |
| `Bicategory.Equivalence.mkOfAdjointifyCounit`, `Adjunction.comp`, `Pseudofunctor.mapAdjunction`, `mateEquiv`, its two pasting laws and `conjugateIsoEquiv` | [Adjoint uniqueness and dual pairs](Adjoints.lean), [linear mates and horizontal composition](Rewriting.lean) |
| `Bicategory.Opposite.op2`, `Bicategory.Prod.fst`, `swap`, `Bicategory.yoneda₀` and `yoneda` | [Yoneda equivalence on transformations and modifications](Yoneda.lean), [biuniversal elements](Universal.lean) and [products and coproducts](Sums.lean) with unique lifts of 2-cells and uniqueness up to adjoint equivalence |
| `EndMonoidal` and `MonoidalSingleObj` | [Adjoints versus rigidity and local finiteness](Single.lean), [delooping](Gray/Delooping.lean) |
| `FreeBicategory.normalizeEquiv`, `bicategory_nf`, `bicategory_coherence`, `bicategory` | [Horizontal interchange](Rewriting.lean), [retraction calculations](Descent.lean) and [cubical tensoring](Gray/Actions.lean) |

For rewriting, use `horizontal_comp` to exchange pastings, `horizontalLinear` or `mateLinearEquiv` for sums and scalars, and `bicategory` for structural rebracketing. The [examples](../../Tests/TwoOmega.lean) combine these operations. The bilimit interface accepts an already constructed cone pseudofunctor. General weighted cone categories and their existence are still open.

## Phase 1 · Semisimplicity and condensation

[Local additivity and linearity](Linear.lean) impose the two whiskering laws on existing preadditive and linear hom categories. Direct sums of parallel 1-cells are ordinary biproducts in those abelian categories. Object sums use both hom-category universal properties and the diagonal and off-diagonal relations.

[FiniteSemisimple](Generator.lean) uses the decomposed formulation. It assumes local finite semisimplicity, adjoints, finite sums, condensation completeness, decompositions into simples and a finite family meeting the simple equivalence classes. A simple object has simple identity. The [component relation](Components.lean) on simples is existence of a nonzero 1-cell. The general decomposition clause is an assumption. [2Vect](TwoVect/Sums.lean) proves it directly.

[Condensations](Condensation/Basic.lean) allow nonunital special Frobenius monads. A splitting identifies both structure maps. A unit on a split monad [recovers an adjunction](Condensation/Splitting.lean). [Cat](Condensation/Cat.lean) admits the indicated Eilenberg–Moore splittings for separable monads. In locally abelian bicategories `CauchyComplete` combines sums with splittings. A free completion and its universal property for extending pseudofunctors are still open.

## Phase 2 · Monoidal structure

[Gray.MonoidStructure](Gray/Monoid.lean) uses a strict bicategory with a cubical tensor pseudofunctor. Its associativity and unit laws are equalities of pseudofunctors. Interchange can be nontrivial. Object duals require evaluation, coevaluation and invertible cusp cells. [Gray.IsMultifusion and Gray.IsFusion](Fusion.lean) add linearity, finite semisimplicity, duals and, for fusion, a simple unit. [Bosonic strong fusion](Strong.lean) is characterized by rank one of the loops, equivalently over an algebraically closed field by a linear braided equivalence with Vect.

The [Eckmann–Hilton proof](Gray/EckmannHilton.lean) only uses the tensor and its two unit comparisons. The [one-object presentation](Gray/Coherent.lean) checks the associator and unitors as monoidal comparisons with identity object components, including pentagon and triangle. General weak pentagonators, swallowtail coherence, monoidal pseudofunctors, their transformations and modifications, and 2-Deligne products remain open.

## Phase 3 · Constructions and tests

| Model | Checked results | Remaining work |
| --- | --- | --- |
| [2Vect](TwoVect.lean) | Strict bicategory of finite semisimple linear categories, linear functors and natural transformations. In the split setting, functor categories are matrices. Over an algebraically closed field in matching universes, rank classifies objects, sums decompose them, positive rank detects generators and [Deligne products](TwoVect/Deligne.lean) represent bilinear functors. | Splitting all nonunital condensation monads in 2Vect and assembling the Deligne construction into a coherent monoidal 2-category. |
| [Delooping](Gray/Delooping.lean) | The one-object construction takes a braided category to a tensor pseudofunctor. Taking loops recovers the original braiding with its orientation. | Universal completion of the one-object bicategory. |
| [Modules](Modules.lean) | Finite semisimple left modules, linear module functors and module transformations. The [regular embedding](Modules/Embedding.lean) is locally an equivalence. Over an algebraically closed field of characteristic zero in matching universes each module is a condensation of the regular one. For fusion input the module bicategory is connected. | The braided comparison for loops of the relative product and a monoidal upgrade of connected reconstruction. |
| [Bimodules](Modules/Relative.lean) | The [monoidal bicategory](Monoidal.lean) of finite semisimple self-bimodules under relative Deligne tensor product, with right exact linear bimodule functors and bimodule transformations. | A Gray strictification of this tensor. |

[Seven benchmarks](../../Tests/TwoModels.lean) check the crossing and the regular-module results for Vect, sVect, Rep(ℤ₂), Rep(S₃), Ising, Fibonacci and SU(2)₄. They also check the decomposition into *k* + 1 copies of Vect for every SU(2) level *k* and rank 25 of the endofunctor category at level four. These decompositions forget the monoidal structure. [Ordered examples](../../Tests/GrayMonoid.lean) exercise duals and nonexistence of duals in Gray monoids.

## Phases 4–5 · Higher algebra

The [higher algebra guide](HigherAlgebra.md) covers Gray pseudomonoids, algebra and module objects in 2Vect, evaluation at the regular module and the ordered Morita biequivalence. It states the orientation of the actions, the remaining hypotheses and [how to check the additional clients](HigherAlgebra.md#reproduce-the-checks).

## Phase 6 · Higher centers and braidings

The [center guide](HigherCenters.md) covers Gray braiding coherence, the scalar center comparison, braided Morita invariance for bitorsors and ordered corners, and pointed surface–particle pairings. The [coherent transparency example](../../Tests/TwoTransparency.lean) separates pointwise double-crossing tests from a natural family compatible with products. For the hypotheses and the remaining general fusion 2-category results, see [the five-paper reader](../../papers/Influential/HigherCenters.md).

## Phase 7 · Higher anyon condensation

The [condensation guide](HigherCondensation.md) describes the strict Gray 2-category of local modules, the Deligne comparison in 2Vect, simple decompositions, and the obstruction to a Lagrangian algebra. The [ordered examples](Local/Ordered/README.md) calculate relative tensor products, successive condensations and subgroup interfaces. [Papers 99–100](../../papers/Influential/HigherCondensation.md) locate the results in the literature and state the remaining hypotheses.

## Phase 8 · Pointed and group-theoretical models

The [computation guide](Pointed.md) works through C₂, C₂ × C₂ and S₃. It separates the [graded linear bicategory](Pointed/Graded/README.md), [scalar pentagonators](Pointed/Pentagon/README.md), [2-representations](Pointed/Rep/README.md) and [flux presentation](Pointed/Double.lean). The Klein example proves nonvanishing of a circle-valued four-cocycle, decides all stabilizers and classifies the subgroups on which the twist admits a trivialization. [Papers 101–104](../../papers/Influential/PointedHigher.md) state the comparison problems still open for the completed higher center.

## Phase 9 · Structure and classification

[Structural theory](Structural.md) gives a test for when the comparison at the tensor unit is a biequivalence. For disconnected input the comparison recovers the [unit component](Structural/Connected/README.md). Each component contributes one reciprocal loop dimension to the [Douglas–Reutter invariant](Structural/Dimension/README.md).

The [pointed classification](Structural/Rigidity/README.md) proves finiteness up to bounded rank, formal rigidity, and an obstruction to extending a twist. The [paper guide](../../papers/Influential/Structural.md) identifies the scope of these results and the missing comparison for a general connected Morita representative.

## Phase 10 · Higher traces and four-dimensional state sums

[The state-sum guide](StateSum.md) connects [pivotal traces](StateSum/Pivotal/README.md) to the [normalized 10j contraction](StateSum/TenJ/README.md). The input can be an ordered closed simplex list or a [triangulation](StateSum/Incidence/Complex.lean) of a Mathlib simplicial complex. The [unitary theory](StateSum/Unitary/README.md) gives dagger and C*-structures and proves boundary reflection positivity for complex finite-group models.

The [pointed invariant](StateSum/Pointed/Invariant.lean) takes a fourth cohomology class and a combinatorial presentation class. The [examples](../../Tests/InfluentialStateSum.lean) include the three move types and a nonzero twist. The general categorical sum still needs the non-pointed move identities and a comparison with PL equivalence.

## Checking the development

```powershell
lake build CatLib.TwoCategory papers.Influential.Higher papers.Influential.PointedHigher papers.Influential.Structural papers.Influential.StateSum
foreach ($name in 'TwoAudit','TwoCategory','TwoYoneda','TwoCondensation','TwoResolution',
    'TwoVect','TwoVectSums','TwoModules','TwoEmbedding','TwoComparison','TwoReconstruction',
    'Gray','GrayMonoid','TwoOmega','TwoStrong','TwoModels','InfluentialHigher',
    'GradedTwoVect','PointedPentagon','HigherRep','PointedLinearAlgebra','PointedComputation','InfluentialPointedHigher',
    'HigherConnected','HigherDimension','HigherRigidity','InfluentialStructural',
    'HigherPivotal','HigherTenJ','HigherUnitary','HigherTriangulation','InfluentialStateSum') {
    lake env lean -DautoImplicit=false "Tests/$name.lean"
    if ($LASTEXITCODE) { throw "$name failed" }
}
```

The standalone clients include `#print axioms` checks for the structural results, constructions and concrete examples. The [paper inventory](../../papers/Influential/Proofs.md#bicategories-and-fusion-2-categories) links each reader declaration to its defining line.
