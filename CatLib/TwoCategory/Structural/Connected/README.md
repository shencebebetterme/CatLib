# The connected component and its loops

Given a Gray fusion 2-category `G`, the full subbicategory of condensates of its tensor unit inherits the Gray tensor, the object duals and finite semisimplicity. It is connected. Over an algebraically closed field of characteristic zero its underlying bicategory is biequivalent to the module bicategory of the braided fusion category of loops at the unit.

This is part of the connected description in [Décoppet, *Drinfeld Centers and Morita Equivalence Classes of Fusion 2-Categories*, Example 1.2.3](https://arxiv.org/pdf/2211.04917#page=9). For a Lean client with axiom checks see [HigherConnected.lean](../../../../Tests/HigherConnected.lean). The namespace is `CatLib.TwoCategory`.

## What the comparison computes

Take `h : Gray.IsFusion k G`. The ambient bicategory is strict and has abelian, linear hom categories. All theorems in this paragraph use the field assumptions above.

* `h.unitComponent` and `h.connected_unitComponent` give fusion and connectedness. Neither theorem needs algebraic closure or characteristic zero. The restricted tensor projects to the original cubical pseudofunctor. To close the component under duality, `DualPair.right_condenses` and `DualPair.left_condenses` insert the retract into a duality zigzag.
* `h.componentReconstruction` maps `X` to `Hom(G.unit, X.obj)`, with action by precomposition. A 1-cell acts by postcomposition and a 2-cell by whiskering. The tensor unit maps to the regular module.
* `h.regularLoops` is a linear braided equivalence of the Eckmann–Hilton loops and the regular module endomorphisms. The target braiding is transported via right translation. `h.regularLoops_functor` identifies the actual forward functor with the comparison restricted to base loops. This result about loops does not need characteristic zero.
* `h.reconstruction_iff` proves that the comparison on the entire ambient bicategory is a biequivalence exactly when the input is connected.

## What requires fewer hypotheses

For any object `G` of a bicategory, `Component G` consists of objects `X` with arrows `f : G ⟶ X`, `g : X ⟶ G` exhibiting `𝟙 X` as a retract of `g ≫ f`. Its hom categories are the ambient ones. The choice of retract is hidden under `Nonempty`.

1. With adjoints, `condenses_iff_separable` replaces the return leg by a right adjoint of `f`. The mate of the original projection gives a splitting of the adjunction counit. This produces a separable algebra `f ≫ fᴿ` in the loops, without adjoining a unit to the original nonunital monad.
2. With locally finite semisimple linear homs and adjoints, `Condensation.onHom` gives an equivalence on homs out of any condensate, for every target. `Condensation.presentation` identifies `Hom(G,X)` with right modules over that separable algebra. `Linked.morita` uses this hom category to witness categorical Morita duality of loops at linked simples. Over an algebraically closed field `Linked.equivalentCenters` gives a braided equivalence of their ordinary Drinfeld centers.
3. For finite semisimple input `condenses_iff_support` detects membership by the simple targets of nonzero maps. The component inherits finite sums, splitting of nonunital condensation monads, decompositions and a finite list of simple representatives. For a simple base `Component.inclusion_iff` detects connectedness.
4. Over an algebraically closed field of characteristic zero, `Component.reconstructionOfSeparable` needs only splittings of separable monads based at `G`, local finite semisimplicity and adjoints. The module bicategory uses the hom object universe `max v w` for 2-cells in universe `w`.

## Distinguishing condensates

`Condensation.equivalent_iff_morita k c d` applies to two condensations `c : Condensation G X` and `d : Condensation G Y` over any field, with locally finite semisimple homs and adjoints. Then `X` and `Y` are equivalent objects exactly when their associated separable algebras admit inverse internal bimodules. In particular `Condensation.morita_of_same_target` proves independence of the chosen presenting condensation. The proof uses local equivalence only, so no global splitting condition is needed.

## Scope

The component has its original monoidal structure. The constructed biequivalence compares underlying bicategories and gives the stated braided comparison on loops. A monoidal biequivalence for the relative tensor on *all* module categories would additionally need the tensor comparisons away from the base. No claim is made that an arbitrary fusion 2-category is Morita equivalent to its own unit component. The stronger existence of some connected Morita representative in Décoppet's Theorem 4.2.2 requires a separate argument. Separability here concerns monads in loop categories, not arbitrary rigid algebra objects of the Gray monoid.

## Local dependency graph

Arrows point from prerequisites to consumers.

```text
Local → Component → Finite
Local → Morita
Finite, Morita → Reconstruction
Component → Tensor → Dual
Dual, Finite → Fusion
Reconstruction → End, Braided, Separable
Separable → Presentation
End, Braided, Fusion → Unit
```
