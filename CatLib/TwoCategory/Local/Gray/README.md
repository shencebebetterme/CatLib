# Local modules in a braided Gray monoid

The reference is Décoppet–Xu, [*Local Modules in Braided Monoidal 2-Categories*](https://arxiv.org/abs/2307.02843), §§1–2. The declarations are in `CatLib.TwoCategory.Gray`, mostly under `Algebra`. Import [Bicategory](Bicategory.lean) for the two strict 2-categories, [Equivalence](Equivalence.lean) for adjoints and equivalences, and [Semisimple](Semisimple.lean) for the linear results.

## Conventions

The ambient `B` is a Mathlib bicategory with `Bicategory.Strict B`. A [Gray monoid](../../Gray/Monoid.lean) `G` has a cubical tensor pseudofunctor with strict associativity and unit laws. Rebracketing objects uses equality transports. Interchange between independent operations can be nontrivial. The [braiding](../../Gray/Braided/Basic.lean) `b` has a pseudonatural crossing and coherent hexagons. A braided algebra records `b.UnitNormalized` for the forward crossing and the hexagons. These assumptions specify the semistrict setting of the development. There is no strictification theorem here.

Write `S : Algebra G A` and `k : S.Braided b`. In diagrams below, composition runs from left to right. The multiplication of `S` is a 1-cell with invertible associator and unitors. The commutor of `k` goes from crossing followed by multiplication to multiplication. A right module map has comparison `M.act ≫ f ≅ G.R f A ≫ N.act`, inverse to the paper’s ψ.

## Construction and proofs

| Stage | Main declarations and dependencies |
| --- | --- |
| Algebra and actions | [Algebra](Algebra.lean) adds both hexagons and the unit equation (16)–(18) to a [pseudomonoid](../../Gray/Algebra/Basic.lean). [Right](Right.lean) proves the regular action `S.regularRight` by specialization of the pentagon and triangle. |
| Local objects | [Holonomy](Holonomy.lean) defines `M.Holonomy k` by comparing a double crossing followed by the action with the action. Equations (21)–(23) are equalities of pastings. Equation (21) starts with six crossings and uses Yang–Baxter on the middle three. |
| Maps and cells | [Map](Map.lean) constructs the right module hom categories. [LocalMap](LocalMap.lean) realizes the two paths in (24) as natural isomorphisms. Local maps form the full subcategory where the components agree. [Identity](Identity.lean) shows the identity preserves two holonomies exactly when they agree. |
| Composition | [Square](Square.lean) proves interchange. [Push](Push.lean), [Slot](Slot.lean) and [Slides](Slides.lean) transport it through the tensor pseudofunctor. [Rotate](Rotate.lean) puts the action laws in a form that composes. [Composition](Composition.lean) handles the double crossing. [ComposeMap](ComposeMap.lean) combines these results to construct `RightModule.Map.comp` and `RightModule.Holonomy.comp`. |
| 2-categories | [Whisker](Whisker.lean) and [Cell](Cell.lean) construct the horizontal operations. [Module](Module.lean) and [Bicategory](Bicategory.lean) prove Lemmas 1.3.5 and 2.1.4 for `S.Module` and `Algebra.LocalModule k`. Both are strict. The forgetful strict 2-functor from local modules to modules is fully faithful on each hom category. |
| Adjoints and equivalences | [Mate](Mate.lean) proves a general mate criterion from naturality at the adjunction unit. [Adjunction](Adjunction.lean) applies it to both action squares. A chosen module adjoint lifts with the same unit and counit. [Equivalence](Equivalence.lean) proves reflection of equivalences from Remark 2.2.2 and identifies the full data of local equivalences with module equivalences whose forward map is local. |
| Local finite semisimplicity | [Semisimple](Semisimple.lean) tests (24) on simple constituents. Its hypotheses include abelian hom categories, local additivity in the ambient bicategory, finite semisimplicity and linearity on module homs, and additive forgetful functors. |

## Internal bimodules and separability

[Bimodule](Bimodule.lean) follows Décoppet, [*Rigid and Separable Algebras in Fusion 2-Categories*](https://arxiv.org/abs/2205.06453), Definitions 1.3.4–6. The internal object `S.Bimodule T X` has unital left and right actions, an invertible comparison, and two mixed pentagons. Each pentagon for `S.regularBimodule` specializes to the original algebra pentagon. Strong maps use the same underlying 1-cell on both sides. Their compatible 2-cells form hom categories. Horizontal composition of arbitrary bimodule maps and the resulting full bimodule 2-category remain open.

[Separable](Separable.lean) fixes the outer actions on `A ⊗ A`, their associators and unitors, the mixed Gray interchanger, and both comparisons of multiplication. `Outer.Coherent` and `Outer.Multiplicative` record the equations for these specific cells. Their proofs are supplied for thin hom categories. In general these equations remain proof obligations in the data of `S.Rigid`.

Following Definitions 2.1.1 and 2.1.7, `S.Rigid` includes a bimodule right adjoint of multiplication. Both the unit and counit of the ambient adjunction must intertwine both actions. `S.Separable` adds a bimodule section of the counit. Forgetting the left action gives an actual separable adjunction in `S.Module`, so `Separable.toCondensation` exhibits the regular right module as a condensation of the tensor square.

For thin hom categories, `separableOfEquivalence` proves separability when multiplication is an equivalence. This covers the unit algebra. When parallel 1-cells are also unique, `separableOfThin` applies to every algebra. The [bimodule tests](../../../../Tests/GrayBimodule.lean) include the ordered family, where the inverse of the algebra right unitor gives the section.

## Examples and scope

[Unit](Unit.lean) and [UnitAction](UnitAction.lean) construct a braided unit algebra and the local module `UnitAction.localModule X n` on any object `X` for a normalized braiding `n`. [Thin](Thin.lean) gives an additional result when the ambient hom categories are thin. In that case the regular module is local, and a syllepsis makes every module local. The forgetful functor on hom categories is then an equivalence.

If ordinary module maps have adjoints, `LocalModule.localEnd` combines adjoint lifting with the linear hypotheses above to give an ordinary multifusion category of endomorphisms. Over an algebraically closed field, `localEndFusion` gives a fusion category when the underlying module is simple.

[Étale algebras](Etale.lean) combine the bimodule splitting and the algebra braiding. Given holonomies on the square and regular module that make multiplication local, `Etale.condense` lifts its adjunction and counit section. In the locally thin sylleptic setting `Etale.sylleptic` supplies this data.

Condensation completeness and finiteness of simple objects up to equivalence are still needed for the general finite semisimplicity statement in Proposition 2.3.1. The relative tensor product, induced bimodule description of holonomy, braided monoidal structure of Theorem 2.2.3 and full braided multifusion result of Theorem 2.3.4 remain open here.

The [structure tests](../../../../Tests/GrayLocal.lean), [bicategory tests](../../../../Tests/GrayLocalBicategory.lean) and [adjunction tests](../../../../Tests/GrayLocalAdjoints.lean) include axiom reports.
