# Audit of algebras, Morita theory, centers and local modules

This audit compares selected declarations in phases 4–7 with the statements in the cited papers. Names below are relative to `CatLib.TwoCategory`. The three main comparisons have different strengths.

| Comparison | What Lean establishes | Remaining step toward the paper |
| --- | --- | --- |
| Evaluation on the regular module | A fully faithful functor for each pair of pseudofunctors | Recover all bimodule functors, recover pseudofunctors by relative tensoring and assemble a linear equivalence of 3-categories |
| Drinfeld center and regular endomorphisms | A monoidal comparison in scalar coordinates, with braided transport for bitorsors | Construct the braided center and transport for arbitrary Morita equivalent multifusion 2-categories |
| Local modules in 2Vect | A biequivalence of underlying bicategories in a Deligne presentation | Construct relative products with their coherence and show the comparison is braided monoidal |

## 4 · Algebra data and multiplication

[Décoppet, Definitions 2.1.1 and 2.2.1–8](https://arxiv.org/pdf/2208.08722#page=11) use a strict cubical ambient 2-category. [`Gray.Algebra`](../Gray/Algebra/Basic.lean) takes `G : Gray.MonoidStructure B` with `[Bicategory B] [Bicategory.Strict B]`. The product and unit are 1-cells. The associator and two unitors are invertible 2-cells. The equality of the two pentagon paths includes the interchange of disjoint operations. The triangle removes a middle unit. The [strong map](../Gray/Algebra/Morphism.lean) has invertible product and unit comparisons and three coherence equations.

A [bimodule](../Local/Gray/Bimodule.lean) has both actions, a mixed isomorphism and the two mixed pentagons of [Décoppet, Definitions 1.3.4–6](https://arxiv.org/pdf/2205.06453#page=13). The hom categories include the mixed compatibility of maps. Horizontal composition of all such maps remains open. Two points matter for [rigidity and separability](../Local/Gray/Separable.lean).

* `Gray.Algebra.Rigid` includes a bimodule right adjoint to multiplication with equivariant unit and counit. It also takes proofs of `Outer.Coherent` and `Outer.Multiplicative` for the specified cells on the tensor square. These proofs are supplied in the locally thin case. General derivation from pseudomonoid coherence remains open.
* `Gray.Algebra.Separable` adds an equivariant counit section, as in [Definitions 2.1.1 and 2.1.7](https://arxiv.org/pdf/2205.06453#page=18). `Separable.toCondensation` forgets the left action to produce a condensation in right modules. [Theorem 3.1.6](https://arxiv.org/pdf/2205.06453#page=29), characterizing separability by semisimplicity of the algebra center, is stronger.

In [`TwoVect.Algebra`](../TwoVect/Algebra/Basic.lean) over an algebraically closed field, multiplication is a linear 1-cell from the Deligne square. The coherence data live on exterior tensors and the unit is evaluated on the line. [`algebraClassEquiv`](../TwoVect/Algebra/Classification.lean) compares quotient types. [`AlgebraObject.Map.homEquivalence`](../TwoVect/Algebra/Morphisms.lean) compares hom categories induced from strong monoidal functors with lifted comparisons. [`Algebra.moduleBiequivalence`](../TwoVect/Module/Bicategory.lean) uses the bicategory induced by restriction and proves essential surjectivity by extending actions. Identifying this presentation with `Gray.Algebra` requires a separate ambient coherence theorem.

In characteristic zero, given rigidity of the recovered tensor category, [`separableMultiplication`](../TwoVect/ConnectedAlgebra/Identification.lean) splits the adjunction in the enveloping module model. [`separable_of_bimodule_product`](../TwoVect/ConnectedAlgebra/Separable.lean) takes a bimodule presentation of multiplication and an identifying functor isomorphism. Neither endpoint returns a general `Gray.Algebra.Separable` instance.

## 5 · Which levels of Eilenberg–Watts are proved?

[Décoppet, Definition 3.1.3 and Theorem 3.1.6](https://arxiv.org/pdf/2208.08722#page=22) separate the balanced universal property from existence for separable algebras in a Karoubi complete monoidal 2-category. [`TwoVect.RelativeProduct.homEquivalence`](../TwoVect/Bimodule/Relative.lean) assumes a finite semisimple model with the relative Deligne universal property. The hom equivalence and unique lifting of balanced transformations follow from this input. [`InternalBimodule.productRegular`](../TwoVect/Bimodule/Product.lean) constructs the right unit case.

[External actions](../Gray/External/Basic.lean) use strict unit and associativity as in [Definition 4.1.1](https://arxiv.org/pdf/2208.08722#page=33). [`Gray.External.Linear.comm`](../Gray/External/Linear.lean) is equality of pseudofunctors. Definition 4.1.4 permits an adjoint equivariance equivalence with two invertible modifications. A strictification result for these maps would be needed to replace that definition by equality.

For `F H : ModCat k A ⥤ᵖ ModCat k C`, [`Morita.bimoduleEvaluationFullyFaithful`](../Morita/IntertwinerEvaluation.lean) assumes an algebraically closed characteristic-zero field, multifusion source and linear abelian monoidal target. For `η θ : F ⟶ H`, `bimoduleModificationEquiv` identifies modifications with bimodule transformations between their evaluations. The [intertwiner](../Morita/Intertwiner.lean) comes from pseudonaturality at right translations. Internal left modules give a `(C,A)`-bimodule. The functoriality assumed of `F,H` is ordinary pseudofunctoriality, with no separate linearity on hom categories.

[Theorem 5.1.2](https://arxiv.org/pdf/2208.08722#page=42) uses internal right modules, external left actions and a linear 3-functor contravariant on 1-morphisms. Full faithfulness above leaves essential surjectivity and the higher composition constraints open. [`Gray.Ordered.morita`](../Morita/Ordered/Comparison.lean) separately gives `Biequivalence (Alg P) (Mod P)` for a partially ordered monoid with multiplication monotone on both sides. [`Mod P`](../Morita/Ordered/Bicategories.lean) requires an equivariant reflection from the regular action.

## 6 · Center objects and braided transport

[`Gray.HalfBraiding`](../Gray/Braided/Half.lean) includes a pseudonatural crossing, pointwise adjoint equivalences, a natural expansion and its tetrahedron equation. Compare [Décoppet, §2.1](https://arxiv.org/pdf/2211.04917#page=14). The hom categories check both factorizations of each slide, naturality and expansion. `Gray.Braiding.centralFullyFaithful` gives full faithfulness on each hom category. General horizontal composition and the braided tensor on the entire center remain open.

For a group `G` and abelian scalar group `K`, [`HigherCenter.centerClassification`](../Center/Realization.lean) has type `Z₁ G K ≃ Quotient (sameHalfBraiding G K)`. Normalization is required. The quotient forgets choices of adjunction witnesses and retains cocycles before gauge equivalence. `Normalized.homEquivalence` compares whole hom categories.

[`centerToEnd`](../Center/Extension.lean) and [`toEnd_tensor`](../Center/Composition.lean) implement a scalar counterpart of [Lemma 2.2.1](https://arxiv.org/pdf/2211.04917#page=16). [`BimoduleEnd`](../Center/Comparison.lean) uses action groupoid coordinates. [`Bitorsor.braidedCenters`](../Center/Invariance.lean) takes a basepoint and preserves tensor, crossings, slides and both hexagons. The ordered [corner theorem](../Morita/Ordered/Center/Gray.lean) instead takes inverse bimodules. These two models leave the general multifusion assertion of [Theorem 2.3.2](https://arxiv.org/pdf/2211.04917#page=19) open.

## 7 · Locality, finiteness and the Lagrangian test

[Décoppet–Xu, Definitions 1.5.1–3](https://arxiv.org/pdf/2307.02843#page=13) distinguish a braided algebra, separability and simplicity of the unit. [`Gray.Algebra.Braided`](../Local/Gray/Algebra.lean) takes `b.UnitNormalized`, a commutor, two hexagons and a unit law. [`Etale.condense`](../Local/Gray/Etale.lean) additionally takes holonomies on the square and regular module and compatibility of multiplication.

* [`RightModule.Holonomy`](../Local/Gray/Holonomy.lean) trivializes double crossing followed by the action. Its product, action and unit equations implement (21)–(23). Equation (24) is [equality of two naturality paths](../Local/Gray/LocalMap.lean). The [strict local 2-category](../Local/Gray/Bicategory.lean) retains all module 2-cells between local maps, as in [Definitions 2.1.1–3 and Lemma 2.1.4](https://arxiv.org/pdf/2307.02843#page=16).
* [`LocalModule.locallyFiniteSemisimple`](../Local/Gray/Semisimple.lean) assumes local finite semisimplicity of right modules, additive forgetful functors and additive whiskering in the locally abelian ambient bicategory. In the characteristic-zero braided multifusion case, [`TwoVect.LocalModule.finiteSemisimple_iff`](../Local/TwoVect/InternalSplitting.lean) assumes finite semisimplicity of `ModCat` and reduces the local conclusion to finite braiding orbits on every simple base.
* [`ActionIso.laws_iff`](../Local/TwoVect/Basic.lean) converts the right-action diagrams (29)–(30) to left-module equations using the inverse braiding. [`globalPreserves_iff`](../Local/TwoVect/Lineator.lean) tests (31) on exterior pairs. [`AlgebraObject.localBiequivalence`](../Local/TwoVect/Comparison.lean) reaches the underlying bicategories of [Proposition 3.1.3](https://arxiv.org/pdf/2307.02843#page=29).
* [Theorem 2.2.3](https://arxiv.org/pdf/2307.02843#page=21) assumes existence and tensor preservation of relative products. [Proposition 2.3.2 and Theorem 2.3.4](https://arxiv.org/pdf/2307.02843#page=26) require object duality and braided multifusion structure for étale input. The [ordered tensor and symmetry](../Local/Ordered/Monoidal.lean) and [`successiveBraided`](../Local/Ordered/Successive.lean) realize special cases of tensor construction and [Proposition 3.2.2](https://arxiv.org/pdf/2307.02843#page=32) in a locally discrete model.

For braided fusion input in the Deligne universes over an algebraically closed characteristic-zero field, [`TwoVect.LocalModule.biequivalence_iff`](../Local/Lagrangian.lean) proves

```lean
Nonempty (Biequivalence (LocalModule A) (TwoVect.{u,u+1} k)) ↔
  Connected (LocalModule A) ∧ IsMugerNondegenerate A.carrier
```

Connectedness here concerns simple local module objects. Simplicity of the algebra unit is a different condition. Recovering [Definition 3.3.1 and Example 3.3.2](https://arxiv.org/pdf/2307.02843#page=33) requires proving connectedness from nondegeneracy and making the comparison braided monoidal.

## Documentation corrections

The [algebra guide](../HigherAlgebra.md) separates the proposed inverse from evaluation and records the strict equivariance assumption. The [center guide](../HigherCenters.md) specifies the object quotient and the pointwise conclusion of `transport_transparent`. The [condensation guide](../HigherCondensation.md) states the unit normalization and distinguishes the Deligne holonomy presentation from an ambient Gray realization. These changes leave all Lean declarations unchanged.
