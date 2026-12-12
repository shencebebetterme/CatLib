# Pointed fusion 2-categories and finite gauge theories

[Public imports](../TwoCategory/Pointed.lean) · [Papers 101–104](../../papers/Influential/PointedHigher.md) · [Client tests](../../Tests/InfluentialPointedHigher.lean)

Start with [the examples](Pointed/Examples.lean). The three types `cyclicDouble`, `kleinDouble` and `permutationDouble` have objects, module functors and module natural transformations. Each is a product of 2-representation bicategories indexed by flux. The transgressed associator determines the action in each block.

## Calculations

Run `lake env lean Tests/PointedComputation.lean` to print the three lists of centralizer orders and the Boolean table below. The [executable client](../../Tests/PointedComputation.lean) proves that its counts agree with the centralizer cardinalities. It also checks the printed lists by kernel reduction.

The rank in the last column counts simple classes of the underlying linear category of **one chosen sector**. It does not count all sectors in the double.

| Gauge group | Bulk twist | Flux blocks and centralizer orders | Chosen boundary and flux | Rank |
| --- | --- | --- | --- | --- |
| C₂ | Trivial | 2, 2 | Full subgroup at the nonidentity flux | 1 |
| C₂ × C₂ | Sign of the cup product a ∪ b ∪ b ∪ b | 4, 4, 4, 4 | Diagonal subgroup at the diagonal generator | 2 |
| S₃ | Trivial | 6, 2, 3 | Transposition subgroup at the identity | 3 |

[The permutation calculation](Pointed/Symmetric.lean) uses CatLib's six rank-six permutation labels. It proves that the representatives cover each conjugacy class exactly once. The centralizers of the transposition and three-cycle are enumerated explicitly. [The interface calculation](Pointed/Walls.lean) conjugates the transposition subgroup by a three-cycle. The resulting invertible coset wall lifts to an equivalence of the associated linear module categories for a suitable target cochain. The two reduced Lagrangian algebras are isomorphic.

### Two different tests for the Klein four group

Write a and b for projection onto the two binary coordinates. Evaluate the twist on four arguments by taking the sign of a on the first input times b on each of the remaining inputs, with the product in the binary field. [Binary](Pointed/Binary.lean) and [Unitary](Pointed/Unitary.lean) prove nonvanishing in fourth cohomology for complex units and for the unit circle. At every nonidentity flux an involution detects a nonzero third class.

* **Before fixing a flux**, a subgroup S supports a normalized trivialization exactly when S is proper. On the diagonal the cochain takes the value i on the triple of nonidentity elements. The fourfold differential there is i² = −1.
* **After fixing a flux g**, a subgroup H of its centralizer occurs as a stabilizer in a simple sector exactly when every element x passes `Binary.allowed g x`. The proof recovers an actual simple module category from this condition. The identity always passes.

| g against x | (1,0) | (0,1) | (1,1) |
| --- | --- | --- | --- |
| (0,0) | yes | yes | yes |
| (1,0) | yes | no | no |
| (0,1) | yes | yes | no |
| (1,1) | yes | no | yes |

[Pattern](Pointed/Pattern.lean) proves this table, the criterion for all subgroups and the bulk boundary theorem. For example the full group passes the vacuum stabilizer test but fails the bulk boundary test.

## Constructions and dependencies

```mermaid
flowchart TD
  V["2Vect, sums and Deligne products"] --> G["Graded linear bicategory and convolution"]
  F["Fourth group cohomology"] --> P["Scalar pentagonator and gauges"]
  F --> T["Loop and torus transgression"]
  T --> O["Transport cochains and orbit induction"]
  M["Module categories over twisted graded spaces"] --> R["2-representations and intertwiners"]
  R --> D["Flux blocks"]
  O --> D
  P --> S["Subgroup trivializations"]
  S --> A["Residual subgroup algebra"]
  D --> A
  A --> B["Boundary sectors and reduced Lagrangian algebras"]
  B --> W["Conjugate walls and Morita transport"]
```

* [Graded 2-vector spaces](Pointed/Graded/README.md) use a family of finite semisimple linear categories. Convolution sums the Deligne products over factorizations of a degree. It is separately exact on hom categories. Over an algebraically closed field simple objects have a single nonzero grade of rank one. Their loop categories are linearly equivalent to finite vector spaces.
* [Scalar pentagonators](Pointed/Pentagon/README.md) act by invertible modifications between the two composites of associators. The equality of the two five-input pastings is the four-cocycle law. With scalar group and labels fixed the gauge quotient is H⁴. A group isomorphism permits relabelling. Once one subgroup lift is fixed, H³ parametrizes the lifts modulo the specified changes of tensorator.
* [Representations](Pointed/Rep/README.md) use CatLib's left module convention. The homogeneous lines produce weak actions, and restriction is an equivalence on hom categories for finite groups. The simple linear modules are induced from subgroup algebras over an algebraically closed field of characteristic zero.
* [Transgression](Pointed/Transgression.lean) uses the right conjugation action. The initial flux changes after the first edge of a groupoid simplex. Inserting it with alternating signs gives the fixed-flux associator. A bulk coboundary induces an explicit tensorator. The next insertion gives the two-cocycle on the joint centralizer of a commuting pair.
* [Orbit induction](Pointed/Orbit.lean) transports the stabilizer multiplication with a prism correction. Restriction and induction give a bijection of cochains modulo changes of bases on the transport lines for fixed orbit coordinates. [The double](Pointed/Double.lean) relates the obstruction to stabilizer existence in the module bicategory.
* [Boundary reduction](Pointed/Boundary.lean) sends a subgroup trivialization j at g ∈ S to the product θ_g(j) on S ∩ C_G(g). The full center of this algebra gives an actual Lagrangian algebra of the **ordinary reduced double**. The category of its ambient lines is braided equivalent to the center of the twisted centralizer category.

[The flux algebra](Pointed/LinearAlgebra.lean) uses this ordinary center as a connected braided algebra object in 2Vect. Its multiplication is the Deligne extension of tensor product and is separable in the enveloping presentation. Nondegeneracy makes the regular local loop category braided equivalent to vector spaces. The remaining condition for an underlying biequivalence of the local bicategory with 2Vect is connectedness.

## Scope

The graded convolution, the scalar skeleton and the flux presentation have distinct comparison problems. The associativity equivalences on graded objects have yet to be assembled with the scalar pentagonator into a coherent monoidal structure on the whole linear completion. The classification currently concerns normal, scalar-preserving skeletal models. Full nonunital condensation completeness of graded 2-vector spaces reduces to the corresponding question for ordinary 2Vect.

Kong, Tian and Zhou's [Theorem 3.3](https://arxiv.org/pdf/1905.04644#page=16) motivates the block presentation. Their convention uses right modules. A comparison from coherent half-braidings on the completed model to these left-module blocks, the braided tensor product between blocks and a classification of condensable algebras in that higher center remain open here. The Morita results compare induced module categories, bimodules, and full centers. Reconstruction of a whole representation bicategory from its loops uses the stated splitting hypothesis.

## Reproduce the checks

```powershell
lake build CatLib.TwoCategory.Pointed papers.Influential.PointedHigher
foreach ($name in 'GradedTwoVect','PointedPentagon','HigherRep','PointedLinearAlgebra','PointedComputation','InfluentialPointedHigher') {
    lake env lean -DautoImplicit=false "Tests/$name.lean"
    if ($LASTEXITCODE) { throw "$name failed" }
}
```
