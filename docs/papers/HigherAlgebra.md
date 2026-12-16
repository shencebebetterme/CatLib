# 91–93 · Algebras and higher Morita theory

[Paper list](README.md) · [Paper catalog](../../papers/README.md) · [Tests](../../Tests/InfluentialHigherAlgebra.lean) · [Proof inventory](Proofs.md#algebras-and-higher-morita-theory) · [Library guide](../../CatLib/TwoCategory/HigherAlgebra.md)

The principal reference is [paper 93](#p93). Start with its regular module construction, then use [paper 92](#p92) for the role of separability and [paper 91](#p91) for reconstruction. CatLib uses internal **left** modules. A functor from modules over A to modules over B therefore gives a **left B, right A** bimodule. The paper uses the other orientation.

```mermaid
flowchart LR
  A["92 · Deligne multiplication"] --> M["93 · Internal left modules"]
  M --> F["Evaluation at the regular module"]
  F --> D["Descent of modifications"]
  R["91 · Internal end of a generator"] --> O["Ordered reconstruction"]
  W["93 · Tensoring by a bimodule"] --> O
  O --> E["Ordered Morita biequivalence"]
```

<a id="p91"></a>
### 91 · Thibault D. Décoppet, [Finite Semisimple Module 2-Categories](https://arxiv.org/abs/2107.11037) (2021)

[Lean reader](../../papers/P20210723_Decoppet_SemisimpleModule2Categories/Main.lean)

**Target.** Theorems 4.2.2, 5.2.7 and 5.3.4 develop enrichment, rigidity of internal ends and reconstruction over a multifusion 2-category. The comparison sends an object to the internal Hom out of a generator.

**In Lean.** [External actions](../../CatLib/TwoCategory/Gray/External/Basic.lean) yield [orbit functors](../../CatLib/TwoCategory/Gray/External/Linear.lean) in the semistrict setting. For ordered modules with an equivariant reflection of the regular module, [representability](../../CatLib/TwoCategory/Morita/Ordered/Reconstruction.lean) gives the internal Hom, its end algebra and mutually inverse equivariant functors. The [earlier reconstruction theorem](Higher.md#p88) handles a finite semisimple bicategory via an ordinary multifusion category. General enriched reconstruction with an arbitrary multifusion 2-category as base remains open.

<a id="p92"></a>
### 92 · Thibault D. Décoppet, [Rigid and Separable Algebras in Fusion 2-Categories](https://arxiv.org/abs/2205.06453) (2022)

[Lean reader](../../papers/P20220513_Decoppet_RigidAndSeparableAlgebras/Main.lean)

**Target.** Definitions 2.1.7 and 3.2.1 specify the bimodule section and the simple unit 1-cell. Theorems 2.2.8 and 3.1.6 relate rigidity and separability to properties of the associated bimodule categories.

**In Lean.** The [2Vect comparison](../../CatLib/TwoCategory/TwoVect/Algebra/Classification.lean) gives a bijection on equivalence classes. [Connectedness](../../CatLib/TwoCategory/TwoVect/ConnectedAlgebra/Basic.lean) reduces to simplicity of the tensor unit. With duals on the induced product one obtains exactly the fusion classes in the connected case. Over an algebraically closed field of characteristic zero, [multiplication in the enveloping presentation](../../CatLib/TwoCategory/TwoVect/ConnectedAlgebra/Identification.lean) has a right adjoint and a module-natural counit section. The identification covers all objects of the Deligne square. The converse from arbitrary separability data to objectwise duals and the general center criterion remain open.

<a id="p93"></a>
### 93 · Thibault D. Décoppet, [The Morita Theory of Fusion 2-Categories](https://arxiv.org/abs/2208.08722) (2022)

[Lean reader](../../papers/P20220818_Decoppet_MoritaTheoryOfFusion2Categories/Main.lean)

**Target.** Theorem 5.1.2 compares separable algebras and separable module 2-categories by a 3-functor reversing 1-morphisms. Theorem 5.3.2 identifies the dual via bimodules. Theorem 5.4.3 characterizes Morita equivalence.

**In Lean.** [Internalization and restriction](../../CatLib/TwoCategory/TwoVect/Module/Bicategory.lean) give a biequivalence with ordinary finite semisimple module categories. [Evaluation](../../CatLib/TwoCategory/Morita/IntertwinerEvaluation.lean) sends pseudonatural transformations to bimodule functors. It induces a bijection from modifications to bimodule transformations between their images. For a biequivalence, [right translations](../../CatLib/TwoCategory/Morita/Actions.lean) recover the source tensor category at a generating object of the target.

**Scope.** The [ordered Morita theorem](../../CatLib/TwoCategory/Morita/Ordered/Comparison.lean) proves the comparison for reflective ordered actions by explicit relative products, reconstruction and local equivalences. Its modification spaces are contractible. General essential surjectivity for evaluation, coherent composition for all separable bimodules and the equivalence of 3-categories in Theorem 5.1.2 remain open.
