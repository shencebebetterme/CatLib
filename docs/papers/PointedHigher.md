# Pointed and group-theoretical fusion 2-categories

[Reading list](README.md) · [Paper catalog](../../papers/README.md) · [Applications and axiom checks](../../Tests/InfluentialPointedHigher.lean) · [Computation guide](../../CatLib/TwoCategory/Pointed.md)

The four papers lead to a concrete question. Given a finite group, a scalar four-cocycle, a flux and a subgroup of its centralizer, can that subgroup occur as the stabilizer of a simple object in the flux block? The [Klein four computation](../../CatLib/TwoCategory/Pointed/Pattern.lean) answers this for every flux and subgroup of a nontrivial example.

```mermaid
flowchart LR
  V["101 · Simple graded objects"] --> S["104 · Invertible skeleton"]
  R["102 · Linear 2-representations"] --> D["103 · Flux blocks"]
  S --> T["103 · Transgression"]
  T --> D
  D --> B["104 · Subgroup sectors and invertible walls"]
```

<a id="p101"></a>
### 101 · Theo Johnson-Freyd and Matthew Yu, [Fusion 2-categories with no line operators are grouplike](https://arxiv.org/abs/2010.07950) (2020)

[Lean reader](../../papers/P20201015_JohnsonFreyd_Yu_GrouplikeFusion2Categories/Main.lean)

**Paper.** Over ℂ, [Theorem A](https://arxiv.org/pdf/2010.07950#page=1) treats `ΩC ≃ Vec`. The indecomposable objects form a finite group up to equivalence. For `ΩC ≃ sVec`, [Theorem B](https://arxiv.org/pdf/2010.07950#page=2) identifies this group as a central double cover of the component group.

**In Lean.** For the graded model over an algebraically closed field, every simple object is equivalent to a unique delta object. Convolution of two deltas gives the delta at the product. Reversal of grades supplies both inverses. The endomorphism category of each simple object is linearly equivalent to finite-dimensional vector spaces. Distinct simple grades admit only zero 1-cells. The proofs use the [graded matrix and convolution calculations](../../CatLib/TwoCategory/Pointed/Graded/README.md). `Gray.IsStronglyFusion` uses the bosonic convention. The general proofs of Theorems A and B remain outside this calculation.

<a id="p102"></a>
### 102 · Josep Elgueta, [Representation theory of 2-groups on finite dimensional 2-vector spaces](https://arxiv.org/abs/math/0408120) (2004)

[Lean reader](../../papers/P2004_Elgueta_RepresentationsOf2Groups/Main.lean)

**Paper.** Weak representations of 2-groups in finite 2-vector spaces have a description by group actions and cohomological data.

**In Lean.** The [representation package](../../CatLib/TwoCategory/Pointed/Rep/README.md) constructs weak actions on linear categories, intertwining functors and modifications. Delooping records the reversal needed for a left action. Every pseudonatural transformation between the deloopings recovers an intertwiner, and modifications correspond to the morphisms of intertwiners. For twisted graded modules the homogeneous lines give a scalar 2-group action. In the untwisted case the ordinary group action already detects equivalences. The functors on hom categories are equivalences. These statements control the images of the restriction functors. Essential surjectivity onto arbitrary weak actions and a classification for general nontrivial actions on the second homotopy group are separate problems.

<a id="p103"></a>
### 103 · Liang Kong, Yin Tian and Shan Zhou, [The center of monoidal 2-categories in 3+1D Dijkgraaf-Witten Theory](https://arxiv.org/abs/1905.04644) (2019)

[Lean reader](../../papers/P2019_Kong_Tian_Zhou_DijkgraafWittenCenter/Main.lean)

**Paper.** [Theorem 3.3](https://arxiv.org/pdf/1905.04644#page=16) presents the center using twisted 2-representations of centralizers. The paper also computes the braiding.

**In Lean.** The alternating insertion formula [on the conjugation groupoid](../../CatLib/TwoCategory/Pointed/Transgression.lean) gives the three-cocycle, its gauge under a four-coboundary and the multiplier on a joint centralizer. [Orbit induction](../../CatLib/TwoCategory/Pointed/Orbit.lean) proves the inverse correspondence on scalar transport classes with fixed coordinates. The [block bicategory](../../CatLib/TwoCategory/Pointed/Double.lean) uses left modules, whereas the paper uses right modules. It includes all intertwiners and modifications. The [three example doubles](../../CatLib/TwoCategory/Pointed/Examples.lean) specialize this construction. The braided comparison from half-braidings on a completed graded monoidal 2-category is open.

**After fixing holonomy.** The ordinary center of the coefficient category yields a [connected braided algebra of 2Vect](../../CatLib/TwoCategory/Pointed/LinearAlgebra.lean) with separable multiplication. Its regular local loops are braided equivalent to vector spaces. An underlying biequivalence of the whole local bicategory with 2Vect still requires connectedness.

<a id="p104"></a>
### 104 · Thibault D. Décoppet and Matthew Yu, [Fiber 2-Functors and Tambara-Yamagami Fusion 2-Categories](https://arxiv.org/abs/2306.08117) (2023)

[Lean reader](../../papers/P20230613_Decoppet_Yu_Fiber2Functors/Main.lean)

**Paper.** A group-theoretical fusion 2-category uses a group, a degree-four anomaly, a subgroup and a trivialization of the restricted anomaly. See the [subgroup presentation and its bimodules](https://arxiv.org/pdf/2306.08117#page=21).

**In Lean.** The [invertible skeleton](../../CatLib/TwoCategory/Pointed/Pentagon/README.md) has a genuine pentagon modification. For fixed labels its scalar gauge classes form H⁴. Relabelling uses a group isomorphism. Normalized subgroup lifts exist exactly when the restricted class vanishes. Once one lift is chosen, H³ classifies the choices modulo the specified changes of tensorator. [Subgroup reduction](../../CatLib/TwoCategory/Pointed/Boundary.lean) constructs a simple sector and a Lagrangian algebra of the reduced double. [Wall transport](../../CatLib/TwoCategory/Pointed/Walls.lean) exhibits distinct conjugate subgroups in S₃ and relates their induced categories and condensates. Reconstructing the module bicategory at an induced generator uses the explicit condensation-completeness hypothesis. The Tannakian characterization, general bimodule fusion rules and classification of fiber 2-functors remain open.
