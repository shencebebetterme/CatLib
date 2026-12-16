# Higher anyon condensation

[Paper list](README.md) · [Paper catalog](../../papers/README.md) · [Proof inventory](Proofs.md#higher-anyon-condensation) · [Standalone applications](../../Tests/InfluentialHigherCondensation.lean) · [Mathematical guide](../../CatLib/TwoCategory/HigherCondensation.md)

A local module comes with a choice of a coherent trivialization of a double crossing. This additional datum is visible even when the underlying action stays fixed. The proofs below compare the two descriptions of that datum, then study which 1-cells and splittings preserve it.

```mermaid
flowchart TD
  R["99 · Braided action and slide equation"] --> E["Evaluate a local functor at the unit"]
  E --> L["Regular loops ≃ Müger center"]
  L --> N["Rank one ⇔ nondegenerate ⇔ modular for ribbon input"]
  R --> D["100 · Deligne extension and restriction"]
  D --> B["Biequivalence of underlying bicategories"]
  N --> O["Obstruction to a Lagrangian algebra in 2Vect"]
  B --> O
  O --> V["Underlying biequivalence with connectedness"]
  G["100 · Two Gray holonomy pastings"] --> F["Local 2-category and adjunctions"]
  F --> S["Local finite semisimplicity"]
  G --> P["Ordered tensor products, boundaries and interfaces"]
```

<a id="p99"></a>
### 99 · Alexei Davydov and Dmitri Nikshych, [Braided Picard groups and graded extensions of braided tensor categories](https://arxiv.org/abs/2006.08022) (2020)

[Lean reader](../../papers/P20200614_Davydov_Nikshych_BraidedPicardGroups/Main.lean)

**Source results.** [Definitions 4.1–4.2 and Theorem 4.11](https://arxiv.org/pdf/2006.08022#page=44) give the braided module equations and the relation to the center of the module 2-category. These equations let us compute the category seen by the regular module.

**Lean construction.** [ActionIso](../../CatLib/TwoCategory/Local/TwoVect/Basic.lean) uses inverse braiding to pass between left and right presentations. The proof of `laws_iff` compares both diagrams and keeps the normalization. [BraidedModCat](../../CatLib/TwoCategory/Local/TwoVect/Bicategory.lean) uses strong module functors satisfying the intertwining square and all module transformations between them. [Transport](../../CatLib/TwoCategory/Local/TwoVect/Transport.lean) detects the laws after a jointly faithful family of functors. The [orbit construction](../../CatLib/TwoCategory/Local/TwoVect/Classes.lean) accounts for changes of the chosen underlying module by equivalence.

**Calculation.** For a braided multifusion category `C` and a braided module category `M`, [evaluation](../../CatLib/TwoCategory/Local/Evaluation.lean) takes `F` to `F(𝟙)`. A transparent object `m` gives the inverse functor `X ↦ X ⊙ m`. Specializing to the regular target gives [a monoidal equivalence](../../CatLib/TwoCategory/Local/Loops.lean) with the Müger center. This calculation concerns endomorphisms of one object. The identification with the entire Drinfeld center in Theorem 4.11 and the classification of graded extensions remain open here.

<a id="p100"></a>
### 100 · Thibault D. Décoppet and Hao Xu, [Local Modules in Braided Monoidal 2-Categories](https://arxiv.org/abs/2307.02843) (2023)

[Lean reader](../../papers/P20230706_Decoppet_Xu_LocalModules/Main.lean)

**Principal reference.** [Section 2](https://arxiv.org/pdf/2307.02843#page=15) constructs local modules and their tensor product. Theorem 2.3.4 gives braided multifusion for an étale algebra in a braided multifusion 2-category. Corollary 2.3.5 gives the fusion conclusion for a connected étale algebra. [Section 3](https://arxiv.org/pdf/2307.02843#page=28) compares the two descriptions in 2Vect and motivates the Lagrangian condition for gapped boundaries.

| Question | Result checked in Lean |
| --- | --- |
| What does locality require? | [The Gray construction](../../CatLib/TwoCategory/Local/Gray/README.md) implements the holonomy diagrams and both pastings of equation (24), constructs the strict 2-category, and lifts adjunctions and equivalences of module maps. |
| How is this related to paper 99? | [Deligne restriction](../../CatLib/TwoCategory/Local/TwoVect/Comparison.lean) gives the underlying biequivalence in Proposition 3.1.3. [The lineator comparison](../../CatLib/TwoCategory/Local/TwoVect/Lineator.lean) checks the global locality square. |
| What can be proved about finiteness? | [Simple decompositions](../../CatLib/TwoCategory/Local/Decomposition.lean) and [lifting of nonunital splittings](../../CatLib/TwoCategory/Local/Splitting.lean) give a criterion using ordinary splitting data and finiteness of braiding orbits. The general Gray argument assumes finite semisimple module hom categories and additive forgetful functors. |
| Can a candidate be Lagrangian? | [Definition 3.3.1 and Example 3.3.2](https://arxiv.org/pdf/2307.02843#page=33) motivate the [internal obstruction](../../CatLib/TwoCategory/Local/Boundary.lean). Even an underlying biequivalence with 2Vect forces nondegeneracy. With connectedness of the local bicategory, nondegeneracy suffices for the [underlying biequivalence](../../CatLib/TwoCategory/Local/Lagrangian.lean). The [Fibonacci and super examples](../../CatLib/TwoCategory/Local/Examples.lean) test the criterion. |
| Where do tensor products and interfaces work? | [Ordered models](../../CatLib/TwoCategory/Local/Ordered/README.md) prove relative universality, induced braiding, iteration, Morita comparisons and a double-coset description of interfaces. They have different finiteness and duality properties from the linear setting. |

**Scope.** Theorem 2.3.4 and Corollary 2.3.5 remain open in their full generality. In particular, adjoints of local 1-cells and duals of local objects under a relative tensor product are different requirements. The Lagrangian converse still requires deriving connectedness from nondegeneracy and exhibiting a braided monoidal equivalence with 2Vect. No claim of a classification of physical gapped boundaries follows from the ordered examples.
