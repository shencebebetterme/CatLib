# Braided Gray monoids, centers and framed pairings

[Import](HigherCenters.lean) · [Paper guide 94–98](../../docs/papers/HigherCenters.md) · [Higher algebra](HigherAlgebra.md) · [All 2-category modules](README.md)

```lean
import CatLib.TwoCategory.HigherCenters

open CategoryTheory CatLib.TwoCategory
#check MonoidalBimodule.comparison
#check Gray.Braiding.centralFullyFaithful
#check Gray.BraidedFusion.omega_sMatrix_rank
#check Gray.BraidedFusion.pointParticles
#check Gray.BraidedFusion.residual_dichotomy
#check HigherCenter.centerToEnd
#check HigherCenter.Bitorsor.braidedCenters
#check Gray.Ordered.Alg.braidedCenterEquivalence
#check HigherCenter.complex_transparent_iff
#check Pairing.matrix_kronecker
```

The comparison theorems have different hypotheses. Choose the row that matches the intended application.

| Input | Available construction | Scope |
| --- | --- | --- |
| Finite braided monoidal categories $C$, $D$ and a finite monoidal category $M$, with separately right exact linear tensor products | [Monoidal bimodules](MonoidalBimodule/Comparison.lean) via the [braided Deligne product](../TensorCategory/Module/Dual/ProductBraided.lean) | Restriction from $C^{\mathrm{rev}} \boxtimes D$ to two commuting central actions on $M$ is an equivalence of groupoids. Both actions are right exact and linear. Rigidity is unnecessary. |
| A strict bicategory with a Gray tensor | [Braiding](Gray/Braided/Basic.lean), [syllepsis and symmetry](Gray/Braided/Symmetry.lean), [central objects and hom categories](Gray/Braided/Half.lean) | General Gray setting. A braiding gives a canonical half-braiding and a fully faithful lift on each hom category. |
| A braided fusion Gray monoid over an algebraically closed field of characteristic zero | [Point particles](Gray/Braided/PointParticles.lean), [loop condensation](Gray/LoopCondensation.lean) and [residual categories](Gray/Braided/Residual.lean) | The loops determine a finite group with central parity up to isomorphism. Maximal condensation leaves vector spaces for trivial parity and super vector spaces otherwise. This result concerns local modules of the loop algebra. It does not classify gapped boundaries. |
| A group $G$, an abelian scalar group $K$ and $r:H\to G$ | [Relative center](Center/Comparison.lean) and [bimodule endofunctors](Center/Action.lean) | A full biequivalence in scalar coordinates. The absolute center also has a [normalized Gray braiding](Center/Braiding.lean). |
| A commuting pair of simply transitive group actions | [Braided transport](Center/Invariance.lean) | Scalar centers with fixed $K$. The [balanced products](Center/Balanced.lean) are products of bisets. |
| Algebra corners in a partially ordered monoid with monotone multiplication | [Braided Morita equivalence](Morita/Ordered/Center/Gray.lean) | Inverse bimodules give an equivalence of ordinary Drinfeld centers and a braided biequivalence of their locally discrete lifts. |
| Abelian surface and particle groups with a bicharacter | [Framed pairing](Pairing/Trace.lean) and [orthogonal splitting](Pairing/Factorization.lean) | A pointed Gray monoid with scalar 2-cells. Finiteness hypotheses enter the duality and matrix theorems. |

## Ordinary loops and higher pairings

For any braided Gray monoid, [the first hexagon](Gray/Braided/LoopUnit.lean) makes the crossing at the pair of tensor units idempotent up to isomorphism. It is also an equivalence, so it is isomorphic to the identity. Straightening that component and applying [pseudonaturality](Gray/Braided/Loops.lean) shows that the existing Eckmann–Hilton braiding on loops is symmetric. There is no extra normalization hypothesis.

[Gray.BraidedFusion](Gray/Braided/Fusion.lean) combines a fusion 2-category in CatLib's Gray convention with a braiding. Over an algebraically closed field its loops form a symmetric fusion category. For **any** ribbon structure on the loops, $S_{ij}=d_i d_j$ for the pivotal dimensions $d_i$. The unit entry is one, so this ordinary S-matrix has rank exactly one. If a fusion 2-category has Müger nondegenerate loops with more than one simple class, it admits no Gray braiding.

In characteristic zero, the loops are modular exactly when they are linearly braided equivalent to finite-dimensional vector spaces. The [client](../../Tests/TwoBraidedFusion.lean) also applies the criterion to the canonical identity twist. This explains why the higher framed pairing below uses a surface and a loop as its two inputs.

## Why the center comparison works

In the scalar model the objects are $g\in G$. There is only the identity 1-cell at each object. Its automorphisms form $K$. Both compositions of 2-cells and their tensor are addition. [Ambient](Center/Ambient.lean) constructs the monoid and proves these descriptions of the homs. This model precedes additive and condensation completion.

A relative central object consists of a label $z$ commuting with $r(H)$ and a normalized function $c:H\times H\to K$ with
$$
c(a,b)+c(ab,d)=c(b,d)+c(a,bd).
$$
A gauge $f:c\to c'$ at a fixed label satisfies $c(a,b)+f(ab)=f(a)+f(b)+c'(a,b)$. In the absolute case [realization](Center/Realization.lean) recovers genuine pseudonatural crossings, their expansion cells, central arrows and modifications. The precise object comparison is `centerClassification G K : Z₁ G K ≃ Quotient (sameHalfBraiding G K)`. It identifies normalized ambient data differing only in witnesses of adjoint equivalence. Gauges remain 1-cells. The [hom equivalence](../../Tests/TwoRealization.lean) works for any two normalized ambient central objects.

For the regular bimodule, $(p,a)\in G\times H$ acts on $i$ by $p^{-1}i\,r(a)$. An arrow from $i$ to $j$ with second coordinate $a$ must have $p=i\,r(a)j^{-1}$. The [coordinate equivalences](Center/Action.lean) check this description on objects, transformations and modification equations. Evaluating at $i=1$ restricts the compositor to the stabilizer $(r(a),a)$.

* [Prism](Center/Prism.lean) gives the explicit comparison from the original cocycle to its extension from the stabilizer and proves the local equivalence.
* [Extension](Center/Extension.lean) proves the reverse direction is a biequivalence. For $H=G$ and $r=\mathrm{id}$ this is $Z_1\simeq\operatorname{End}_{G\mid G}$ in the scalar model.
* [Composition](Center/Composition.lean) uses diagram order. The second compositor is evaluated at the images of the three indices under the first endofunctor. Extension respects both the unit and this tensor pseudofunctor strictly.

## What the double crossing detects

For a central object $X$ with cocycle $c_X$, crossing $X$ through a central label $w$ has comparison
$$
a\longmapsto c_X(a,w)-c_X(w,a).
$$
The [cocycle calculation](Center/Crossing.lean) proves additivity and gauge invariance. The scalar in the first [hexagon](Center/Hexagon.lean) is $c_X(y,z)$. The second expansion is strict. Their Yang–Baxter pastings agree by the commutator formula. On $(\mathbb Z/2)^2$ the [Heisenberg example](../../Tests/TwoBraided.lean) uses $c(a,b)=a_1b_2$ to obstruct a syllepsis.

The existence of an isomorphism from each individual double crossing to the identity is [pointwise centralization](Center/Monodromy.lean). The theorem [`transport_transparent`](Center/Invariance.lean) transports this pointwise condition for every test object. [Coherent transparency](Gray/Braided/Transparency.lean) additionally requires a family natural in the test object and compatible with its tensor product. The [cyclic group of order two](../../Tests/TwoTransparency.lean) distinguishes the two conditions.

For abelian labels with separating characters, [naturality](Center/Transparency.lean) against endomorphisms of the unit forces the central label to be the identity. Evaluating the product equation on objects with trivial cocycles supplies the gauge reducing the original cocycle to zero. For finite abelian labels and $K=\mathbb C^\times$, [character duality](Center/Characters.lean) discharges the separation hypothesis. The theorem classifies **underlying objects admitting coherent contractions** up to equivalence. It does not classify all choices of contraction.

## Framed pairing and factorization

For a bicharacter $\chi:A\times P\to\mathbb C^\times$ the [pointed braiding](Pairing/Coherence.lean) has surface labels in $A$ and loop labels in $P$. Closing the two slides gives $S_{a,p}=\chi(a,p)$. The [double slide in the scalar center](Center/Characters.lean) matches this formula for the evaluation table. The two models share this numerical pairing. The pointed model also has zero 2-cells.

For finite $A,P$ the [reduced table](Pairing/Reduction.lean) kills precisely the two radicals. [Fourier inversion](Pairing/Fourier.lean) gives orthogonality and the inverse matrix in the nondegenerate case. For finite subgroups $D\le A$ and $E\le P$, the restricted table is nondegenerate exactly when both addition maps
$$
D\times E^\perp\to A,\qquad E\times D^\perp\to P
$$
are bijective. In those coordinates [the matrix splits](Pairing/Factorization.lean) as a Kronecker product.

## Remaining general results

The Gray development provides center objects, hom categories and their lift from a braiding. Horizontal composition and the braided tensor on an arbitrary Gray center remain open. [Reversal](Gray/Braided/Reverse.lean) includes inverse crossings and reversed hexagon cells. The full reversal laws are available under uniqueness of parallel invertible 2-cells and for the sylleptic choice of inverse. The general proof for arbitrary chosen inverses remains open.

The comparison and transport examples do not prove the corresponding theorems for arbitrary multifusion 2-categories. A general framed pairing would also require trace and duality data beyond these scalar models.

## Verification

```powershell
lake build CatLib.TwoCategory.HigherCenters papers
foreach ($name in 'GrayBraided','GrayHalf','TwoCenter','TwoAmbient','TwoRealization',
    'TwoBraided','TwoBitorsor','OrderedCenter','TwoInvariance','TwoTransparency',
    'TwoPairing','TwoFactorization','GraySymmetricLoops','GrayLoopUnit',
    'TwoBraidedFusion','InfluentialHigherCenters') {
    lake env lean -DautoImplicit=false "Tests/$name.lean"
    if ($LASTEXITCODE) { throw "$name failed" }
}
```

The fifteen subject clients contain 264 axiom checks. The [paper client](../../Tests/InfluentialHigherCenters.lean) checks all 95 declarations in the [reader](../../docs/papers/HigherCenters.md).
