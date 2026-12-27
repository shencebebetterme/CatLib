# 94–98 · Higher centers and braidings

[Paper list](README.md) · [Paper catalog](../../papers/README.md) · [Applications](../../Tests/InfluentialHigherCenters.lean) · [Proof inventory](Proofs.md#higher-centers-and-braidings) · [Library guide](../../CatLib/TwoCategory/HigherCenters.md)

For the two center comparisons start with [97](#p97). The labels of a scalar center give a particularly small example in which the modifications carry mathematical information. The [finite example](../../Tests/TwoTransparency.lean) shows why a double crossing that contracts separately at every object need not define a transparent object.

```mermaid
flowchart LR
  B["95 · Braided coherence"] --> H["94 · Half-braidings"]
  B --> S["96 · Syllepsis"]
  H --> C["97 · Bimodule endofunctors"]
  M["93 · Morita theory"] --> C
  C --> T["Transport by inverse bimodules"]
  H --> P["98 · Character probes"]
  S --> P
  P --> F["Orthogonal factorization"]
```

<a id="p94"></a>
### 94 · John C. Baez and Martin Neuchl, [Higher-Dimensional Algebra I: Braided Monoidal 2-Categories](https://arxiv.org/abs/q-alg/9511013) (1995)

[Lean reader](../../papers/P1995_Baez_Neuchl_BraidedMonoidal2Categories/Main.lean)

Section 3.1 constructs the center using half-braidings. In [Half](../../CatLib/TwoCategory/Gray/Braided/Half.lean), fixing one variable of a Gray braiding produces a pseudonatural half-braiding. Its expansion through a product is an invertible modification, and the two expansions through a triple coincide. The induced functor on each hom category is fully faithful. This statement concerns the lift of morphisms between objects already equipped with the canonical half-braiding.

In the [scalar model](../../CatLib/TwoCategory/Center/Realization.lean), central objects are classified by a central label and a normalized scalar 2-cocycle. The classification forgets choices of adjunction witnesses while keeping the crossing and comparison cells. For any two normalized objects the corresponding hom categories are equivalent. [Braiding](../../CatLib/TwoCategory/Center/Braiding.lean) proves all four higher coherence equations in this model. Horizontal composition and the tensor on the center of an arbitrary Gray monoid remain open.

<a id="p95"></a>
### 95 · Nick Gurski, [Loop spaces, and coherence for monoidal and braided monoidal bicategories](https://arxiv.org/abs/1102.0981) (2011)

[Lean reader](../../papers/P2011_Gurski_LoopSpacesAndCoherence/Main.lean)

The definitions and diagrams on pp. 12–16 motivate the [two hexagon modifications](../../CatLib/TwoCategory/Gray/Braided/Hexagon.lean) and the [four equations](../../CatLib/TwoCategory/Gray/Braided/Coherence.lean). One equation identifies the two Yang–Baxter pastings. The mixed equation explicitly uses the interchange between disjoint crossings.

[Comparison of chosen inverses](../../CatLib/TwoCategory/Gray/Braided/Compare.lean) produces the unique inverse modification compatible with the given forward contractions. The [reversal construction](../../CatLib/TwoCategory/Gray/Braided/Reverse.lean) gives reversed hexagon components and proves involutivity when parallel invertible 2-cells are unique. General reversal coherence and the topological coherence theorem for free braided monoidal bicategories remain open.

<a id="p96"></a>
### 96 · Daniel Schäppi, [The formal theory of Tannaka duality](https://arxiv.org/abs/1112.5213) (2011)

[Lean reader](../../papers/P2011_Schappi_FormalTannakaDuality/Main.lean)

Definitions 11.3.1 and 11.4.1 provide the Gray monoid setting. CatLib takes the contraction from the double crossing to the identity. [Symmetry](../../CatLib/TwoCategory/Gray/Braided/Symmetry.lean) imposes both product laws for the syllepsis, then equates the two ways of contracting a triple crossing. [Adjoint](../../CatLib/TwoCategory/Gray/Braided/Adjoint.lean) relates this last equation to the adjunction triangle. The [ordered construction](../../CatLib/TwoCategory/Gray/Braided/Ordered.lean) gives a symmetry from commutativity.

Every syllepsis supplies a [coherent contraction](../../CatLib/TwoCategory/Gray/Braided/Transparency.lean) at each object. The reader covers this part of the paper's categorical infrastructure. The Tannakian reconstruction theorem is outside this entry.

<a id="p97"></a>
### 97 · Thibault D. Décoppet, [Drinfeld Centers and Morita Equivalence Classes of Fusion 2-Categories](https://arxiv.org/abs/2211.04917) (2022)

[Lean reader](../../papers/P20221109_Decoppet_DrinfeldCenters/Main.lean)

Lemma 2.2.1 identifies the center with regular bimodule endofunctors. Theorem 2.3.2 gives braided Morita invariance for multifusion 2-categories. These two questions extend the [higher Morita reader](HigherAlgebra.md#p93).

* For a group homomorphism $r:H\to G$ and an abelian scalar group $K$, [evaluation at the stabilizer](../../CatLib/TwoCategory/Center/Comparison.lean) gives the relative comparison. The [inverse construction](../../CatLib/TwoCategory/Center/Extension.lean) extends a cocycle to the action groupoid. It preserves the tensor pseudofunctor, including its effect on modifications. Take $r=\mathrm{id}$ for the absolute center.
* A [bitorsor](../../CatLib/TwoCategory/Center/Balanced.lean) composes with its opposite to give the regular bisets by the balanced universal properties. Its [braided transport](../../CatLib/TwoCategory/Center/Invariance.lean) preserves both hexagon cells. Moving the basepoint gives a pseudonatural comparison whose components are equivalences.
* For [ordered corners](../../CatLib/TwoCategory/Morita/Ordered/Center/Invariance.lean) inverse bimodules transport central elements by conjugation. The proof gives braided functors between ordinary Drinfeld centers and a [strict braided biequivalence](../../CatLib/TwoCategory/Morita/Ordered/Center/Gray.lean) of the locally discrete models.

Neither model implements the general proof for separable modules over multifusion 2-categories. In particular the scalar construction precedes semisimple and condensation completion.

<a id="p98"></a>
### 98 · Theo Johnson-Freyd and David Reutter, [Minimal nondegenerate extensions](https://arxiv.org/abs/2105.15167) (2021)

[Lean reader](../../papers/P20210531_JohnsonFreyd_Reutter_MinimalNondegenerateExtensions/Main.lean)

The [main theorem](../../CatLib/FusionCategory/SuperWitt/ExtensionExistence.lean) gives a minimal nondegenerate extension of every slightly degenerate braided fusion category over ℂ, in the same object and morphism universes. The input is a specified braided embedding of super vector spaces with image the Müger center. The output includes both centralizer identities, twice the intrinsic global dimension and twice the Frobenius–Perron dimension.

The proof uses the [charged component construction](../../CatLib/FusionCategory/ModularExtension/MinimalClasses/Existence.lean) from quantum-topology R1455. A self-dual simple of the Drinfeld center has double braiding −1 with the transparent fermion. Truncating products of charged objects to the neutral component and rescaling the associator and braiding give the extension. The [comparison of the two models of super vector spaces](../../CatLib/Models/GradedVec/Scalar/SVecBridge.lean) keeps the Koszul sign. The [super-Witt application](../../Tests/SuperWittHom.lean) proves that scalar extension is surjective and that every class admits a split representative.

The [marked quotient](../../CatLib/FusionCategory/Fermionic/Classes.lean) identifies two embeddings when a braided equivalence intertwines them up to monoidal natural isomorphism. Relative product and division over super vector spaces in R1456–R1457 give [sixteen such classes](../../CatLib/FusionCategory/Fermionic/MarkedCount.lean). All sixteen Witt lifts are realized, so equality of target Witt classes already implies equivalence over the base. The [torsor](../../CatLib/FusionCategory/Fermionic/Torsor.lean) translates by the chosen Ising generator, with no choice of initial extension needed for the action.

The [gluing calculation](../../CatLib/FusionCategory/Fermionic/Gluing.lean) compares the two free induction maps with three central embeddings into a Drinfeld center. Their dimensions give the Witt sum formula. Conversely, the sum determines the marked output. The [relative product](../../CatLib/FusionCategory/Fermionic/RelativeProduct.lean) thus realizes the group law over sVec and the torsor action over the given base.

For a unitary base the [odd component construction](../../CatLib/FusionCategory/Fermionic/UnitaryExistence.lean) of R488 gives a unitary extension in the original universes. The [unitary classification](../../CatLib/FusionCategory/Fermionic/UnitaryClasses.lean) retains the positive ribbon and the marked unitary inclusion. Forgetting those choices gives a bijection onto the algebraic classes. In particular all sixteen lifts have unitary representatives.

The [loop theorem](../../CatLib/TwoCategory/Gray/Braided/LoopUnit.lean) explains the two kinds of inputs. Any Gray braiding makes the original loop braiding symmetric. Over an algebraically closed field, [the ordinary ribbon S-matrix of loops](../../CatLib/TwoCategory/Gray/Braided/Fusion.lean) in a braided fusion 2-category has rank one, even when there are many simple loops. The [fusion client](../../Tests/TwoBraidedFusion.lean) derives an obstruction to an ambient braiding from ordinary Müger nondegeneracy and more than one simple loop.

Section 2.7, especially equation (11), motivates the framed pairing between surfaces and particles. In the [pointed construction](../../CatLib/TwoCategory/Pairing/Trace.lean) the two slides are pasted and closed. For complex invertible scalar 2-cells, [character probes](../../CatLib/TwoCategory/Center/Characters.lean) identify the particles at the center unit with all complex characters. The scalar of the double slide is the framed entry of the evaluation table.

For a finite abelian label group, coherent transparency of a scalar center object is equivalent to its being equivalent to the unit. This concerns the underlying object admitting a contraction. Classifying all choices of contraction would require more. The [pairing results](../../CatLib/TwoCategory/Pairing/Fourier.lean) prove orthogonality, inversion and double centralization, and the [factorization criterion](../../CatLib/TwoCategory/Pairing/Factorization.lean) splits the matrix as a Kronecker product under the two additive equivalences.

The finite Fourier arguments apply to bicharacter tables. A general nondegeneracy criterion for braided fusion 2-categories remains separate.
