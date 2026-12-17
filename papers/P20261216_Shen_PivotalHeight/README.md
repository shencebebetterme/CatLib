# A Hierarchy of Fusion Categories by Pivotal Height

Ce Shen · [Hexagon 2612.02792v2](https://hexagonmath.org/2612.02792v2)

This reader verifies Theorems A–D, Corollary 1.1 and all six numbered
results in [Section 10](https://hexagonmath.org/pdf/2612.02792v2#page=26).
Import `papers.P20261216_Shen_PivotalHeight.Main` and open `CatLib.PivotalHeight`
for the statements below. The reusable definitions and proofs live in CatLib.

## Statement index

| Paper | Lean declarations | What the statement gives |
| --- | --- | --- |
| A | [`theorem_A_characters`, `theorem_A_slope`](Impl/Basic.lean) | An equivalence of pivots with characters detecting the sign, and the inverse-square formula for either lift of each simple |
| A | [`theorem_A`, `theorem_A_trichotomy`, `theorem_A_intrinsic`](Impl/Basic.lean) | Attained minimum of the order of the slope automorphism, the commutator and square-subgroup criteria, and the height bound by successive squaring |
| B | [`theorem_B`, `all_heights`, `hierarchy`, `finite_hierarchy`](Impl/Hierarchy.lean) | Height and rank of each stage over an arbitrary nonpivotal input, and strictness including the infinite endpoint |
| B | [`theorem_B_infinitely_many`, `theorem_B_simultaneous`](Impl/Simultaneous.lean) | Infinitely many inequivalent examples at each height and a common rank and ordinary universal grading group for any finite set of heights |
| C | [`theorem_C`, `theorem_C_trivial`](Impl/Realization.lean) | Rank, marked group and height of the explicit diagonal condensation, and the ordinary quotient for a nonpivotal input with trivial grading |
| D | [`theorem_D`, `theorem_D_isLeast`, `theorem_D_infinite`, `theorem_D_spherical`](Impl/Modular.lean) | The matrix-vector formula, attainment at finite height, the empty case, and sphericality |
| D | [`theorem_D_even`](Impl/Even.lean) | Both twist projectors, the connected étale fixed algebra, the spherical equivalence carrying the odd part to the sign, and local FP dimension four when the original algebra is Lagrangian |
| Proposition 4.1 | [`proposition_4_1`](Impl/Hierarchy.lean) | Rank and height at every positive root index |
| Lemma 5.3 | [`CatLib.trivial_grading_of_rank_lt_sixty`](../../CatLib/FusionCategory/Grading/SmallRank.lean) | Trivial universal grading in rank below 60 if all invertibles in the center are trivial |
| Theorem 5.7 | [`theorem_5_7`, `universality`](Impl/Universality.lean), [`theorem_5_7_rank`](Impl/UniversalRank.lean) | A uniform positive rank multiplier for every marked group and the characterization of all such multipliers |
| Corollary 1.1 | [`corollary_1_1`](Impl/LinZheng.lean), [`corollary_1_1_cyclic`](Impl/Rank48.lean) | Realization at rank $48\lvert\Gamma\rvert$ and the pivot count and slope orders for the cyclic markings of a single rank-48 input |

## Small ranks in Section 10

The three existence statements below take no category, algebra or gluing
as input. The only parameter to `theorem_10_6` is a natural number.

| Paper | Lean declarations | What the statement gives |
| --- | --- | --- |
| Proposition 10.1 | [`proposition_10_1`](Impl/RankLower.lean) | At positive finite height $r$, each component of any faithful grading contains at least two simples, so the rank is at least $2^{r+1}$ |
| Lemma 10.2 | [`lemma_10_2`](Impl/Branching.lean) | A bijection from pivots to invertible constituents of one branch, the slope order of each pivot, and occurrence of every power of the square in the vacuum |
| Proposition 10.3 | [`proposition_10_3`](Impl/Direct.lean), [`proposition_10_3_gluing`](Impl/DirectGluing.lean) | For $x=\dim\operatorname{End}(R)$ the rank is $6x$. The fermion branch gives the pivots and $x\geq\max(4,2^r)$ at positive finite height |
| Theorem 10.4 | [`theorem_10_4`, `theorem_10_4_minimal`](Impl/Existence.lean) | Rank 24, height one, two pivots of slope order two and no spherical structure. Rank 24 is least among direct Ising gluings of height one |
| Proposition 10.5 | [`proposition_10_5`](Impl/PointedBounds.lean), [`pointed_bounds`, `pointed_bounds_of_duality`](Impl/PointedSpecialization.lean), [`proposition_10_5_equality`](Impl/LinZheng.lean) | With the two symplectic factors fixed, rank $24x$ and pivots from branch 2. The lower bounds are $24\cdot 2^r$ at finite height and 48 at infinite height. The Lin–Zheng construction attains 48 |
| Theorem 10.6 | [`theorem_10_6`](Impl/SmallRanks.lean) | At each $r\geq 0$, a category of rank $24\cdot 2^r$ and height $r$ with exactly $2^r$ pivots, each of slope order $2^r$ |

### How the examples are constructed

* [Gluing](../../CatLib/FusionCategory/Witt/GluingDiagonal.lean) lifts the
  diagonal Lagrangian through condensation. [Branch Gram matrices](../../CatLib/FusionCategory/Center/BranchGram.lean)
  give the rank formulas, including the overlap of the two odd branches in
  Proposition 10.5. [The single-column criterion](../../CatLib/FusionCategory/ModularHeight/Branching.lean)
  then gives the pivots. The [spin bound](../../CatLib/FusionCategory/ModularHeight/SpinBound.lean)
  rules out a vacuum squared norm below four at positive finite height in the direct case.
* The [symplectic input](../../CatLib/Models/WZW/SymplecticFour/IsingGalois.lean)
  separates the transported ambient twist from the positive local twist for
  the third and eleventh Galois conjugates. The [rank-24 computation](Impl/Rank24.lean)
  uses the reversed [level-four $\mathfrak{sl}_4$ extension](../../CatLib/Models/WZW/SpecialLinearFour/IsingBranches.lean).
  Lean derives all three columns, including the double occurrence of $111$.
  [The dimension check](../../CatLib/FusionCategory/ModularHeight/ZeroDimension.lean)
  holds for every ambient ribbon structure.
* The [rank-48 proof](Impl/LinZheng.lean) constructs the [level-four $G_2$ algebra](../../CatLib/Models/WZW/ExceptionalFour/Adjoint.lean)
  with vacuum $00\oplus03$. The proof uses [categorical crossing matrices](../../CatLib/Models/WZW/ExceptionalFour/AnnulusModel.lean),
  [reconstruction from the path equations](../../CatLib/Models/WZW/ExceptionalFour/Reconstruction.lean)
  and [exact Clifford relations](../../CatLib/Models/WZW/ExceptionalFour/SpinRelation.lean).
  Dimension and central charge [identify the local category](../../CatLib/FusionCategory/ModularHeight/CyclicCharge.lean).
  The example has trivial ordinary and marked grading groups.
* [The cyclic gluing](Impl/PointedGluing.lean) uses the metric group of
  order $4N^2$ for $N=2^r$. [Counting the lifts](../../CatLib/FusionCategory/ModularHeight/CyclicCount.lean)
  gives their exact number and the order of every square, including $N=1$.

## Conventions and proof choices

* `CatLib.pivotalHeight C : ℕ∞` is the two-height of the sign degree after abelianization.
  Groups are written multiplicatively. The top element represents infinite height.
  [SlopeOrder](../../CatLib/FusionCategory/Dimension/SlopeOrder.lean) identifies the
  order computed on simple objects with that of the tensor automorphism.
* [RootCover](../../CatLib/FusionCategory/Sphericalization/RootCover.lean) uses pivotal
  pairs whose phase raised to `2 * N` is the identity. The root and the normalized
  objects generate the category. [RootTower](../../CatLib/FusionCategory/Sphericalization/RootTower.lean)
  proves the strict inclusions, faithful parity gradings, neutral parts and slope filtration.
* [Diagonal](../../CatLib/FusionCategory/Sphericalization/Diagonal.lean) takes modules
  over the central algebra formed from the unit and the diagonal sign in the Deligne
  product. [NegativeFiber](../../CatLib/FusionCategory/Sphericalization/NegativeFiber.lean)
  recognizes sphericalization using induction, its right adjoint, and the two summands
  of their composite. The same argument applies to the even algebra in Theorem D.
* For existence, [Hierarchy](Impl/Hierarchy.lean) uses CatLib's verified
  [Lin–Wang–Zheng example](../P20261213_Lin_Wang_Zheng_PivotalAndSpherical/Impl/Symplectic.lean).
  [SimultaneousHeights](../../CatLib/GroupTheory/SimultaneousHeights.lean) equalizes
  the ordinary quotient groups and ranks even for a seed with arbitrary grading.
  For Theorem 5.7, [SeedDimension](Impl/SeedDimension.lean) bounds the square of the order of
  the seed's universal group by divisibility into `2^24`. The group is solvable and
  the center has no nontrivial invertibles, so [Seed](Impl/Seed.lean) proves triviality.
  The independent construction in Section 10 gives the explicit multiplier 48.
  The common modular ambient category of Theorem 9.3 is outside this reader's coverage.
* The modular criterion uses the unnormalized ribbon trace and the left action
  `c_{M,A}⁻¹ ≫ ρ_M` for right modules. In `theorem_D_even` the pivot on the even
  module category induces the original twist along central induction. The two
  projector identities express the full eigenspaces, and the odd splitting maps
  are module morphisms.
* Theorems A, B's root formulas and D's matrix formula are universe-polymorphic.
  Families, diagonal condensation and the even equivalence use CatLib's standard
  complex models with objects in `Type 1`, morphisms in `Type` and finite groups
  in `Type`. Where a `Fintype (SimpleClass C)` is used, `SimpleClass.fintype ℂ C`
  supplies it from the fusion category structure.

## Verification

From the repository root, run

```sh
lake build papers.P20261216_Shen_PivotalHeight.Main results.PivotalHeight results.Sphericalization
lake env lean Tests/PivotalHeight.lean
lake env lean Tests/GradingImports.lean
```

The [test](../../Tests/PivotalHeight.lean) checks the client-facing constructions
and rejects dependencies on axioms other than `propext`, `Classical.choice` and
`Quot.sound` in the reader and its selected subject modules.
