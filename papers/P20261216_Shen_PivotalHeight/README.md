# A Hierarchy of Fusion Categories by Pivotal Height

Ce Shen · December 16, 2026 · [Hexagon 2612.02792v1](https://hexagonmath.org/2612.02792v1)

This reader verifies the four main theorems A–D.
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
  This argument leaves the multiplier unspecified. The separate rank-48 calculation
  of Corollary 1.1 and the common modular ambient category in Theorem 9.3 are outside
  this reader's coverage.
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
lake build papers.P20261216_Shen_PivotalHeight.Main CatLib.FusionCategory results.Sphericalization
lake env lean Tests/PivotalHeight.lean
```

The [test](../../Tests/PivotalHeight.lean) checks the client-facing constructions
and rejects dependencies on axioms other than `propext`, `Classical.choice` and
`Quot.sound` in the reader and its selected subject modules.
