# Higher algebra in CatLib

[2-category overview](README.md) · [Lean imports](HigherAlgebra.lean) · [Paper guide](../../papers/Influential/HigherAlgebra.md) · [Proof locations](../../papers/Influential/Proofs.md#algebras-and-higher-morita-theory)

The main target is Décoppet’s [Theorem 5.1.2](https://arxiv.org/pdf/2208.08722#page=42). The formalization currently has three settings. Each has different hypotheses and a different comparison theorem.

| Setting | Checked comparison |
| --- | --- |
| Linear categories in 2Vect | A bijection on algebra equivalence classes, equivalences on categories of strong maps, and a biequivalence for internal left modules |
| Bicategories of modules over multifusion categories | A fully faithful evaluation functor on each category of pseudonatural transformations and modifications |
| Ordered monoids | A Morita biequivalence between algebras with bimodules and reflective ordered modules with equivariant maps |

```lean
import CatLib.TwoCategory.HigherAlgebra

open CategoryTheory CatLib CatLib.TwoCategory

#check TwoVect.AlgebraObject.Map.homEquivalence
#check TwoVect.Algebra.moduleBiequivalence
#check TwoVect.Algebra.freeOnVect
#check TwoVect.AlgebraObject.envelopingIso
#check TwoVect.AlgebraObject.separableMultiplication
#check Morita.bimoduleModificationEquiv
#check Gray.Ordered.morita
```

## Phase 4 · Algebras and internal modules

### Coherence in a Gray monoid

[Algebras and left modules](Gray/Algebra/Basic.lean) use multiplication, unit and action 1-cells. Their constraints are invertible 2-cells. The pentagon uses the [interchanger](Gray/Algebra/Tensor.lean) for maps in separate tensor factors. [The unit algebra](Gray/Algebra/Unit.lean), regular modules, [strong algebra maps](Gray/Algebra/Morphism.lean) and [identities](Gray/Algebra/Identity.lean) exercise these equations. Algebra maps form hom categories with vertical composition. A complete bicategory of general algebra maps and a general free-module biadjunction are still missing. [Ordered algebras](Gray/Algebra/Ordered.lean) have an explicit free–forgetful adjunction.

### Algebras in 2Vect

Work over an algebraically closed field `k : Type u` with finite semisimple linear categories in `TwoVect.{u,u+1} k`. [Multiplication](TwoVect/Algebra/Basic.lean) is a linear 1-cell from the Deligne square and the unit is a linear 1-cell from finite-dimensional vector spaces. Coherence is specified on exterior tensors. A comparison with pseudomonoids in a fully coherently tensorized 2Vect still requires the ambient higher coherence data.

1. [Lift operations](TwoVect/Algebra/Operations.lean) by the Deligne universal property and evaluation at the line. Restriction yields a bilinear monoidal category.
2. [Compare the two round trips](TwoVect/Algebra/Presentation.lean). [Strong maps](TwoVect/Algebra/Morphisms.lean) have multiplication and unit isomorphisms. The resulting hom categories are equivalent, and [classification](TwoVect/Algebra/Classification.lean) passes to equivalence classes.
3. [Reverse multiplication](TwoVect/BraidedAlgebra/Opposite.lean) and compare the double opposite with the original algebra. [Braiding data](TwoVect/BraidedAlgebra/Basic.lean) on the Deligne square are equivalent to braidings of the recovered monoidal category.
4. [Duals](TwoVect/Algebra/Rigid.lean) select the multifusion classes. [Connectedness](TwoVect/ConnectedAlgebra/Basic.lean) means that the unit 1-cell is simple. Among the classes with duals this selects exactly the fusion classes.

### Why the multiplication counit splits

Let C be multifusion over an algebraically closed field of characteristic zero. Put E = C ⊠ Cᵐᵒᵖ, where the second factor has reversed tensor order. The [regular action](TwoVect/ConnectedAlgebra/Enveloping.lean) sends an exterior pair (X,Y) and an object Z to (X ⊗ Z) ⊗ Y. Evaluating at the unit gives multiplication. Every object occurs up to isomorphism by the unit law.

* [Dominance](Morita/OrbitSplit.lean) makes the counit of the module adjunction epic. The identity in the finite semisimple endofunctor category is projective, giving a section which is itself a module transformation.
* [Reindex the square](TwoVect/ConnectedAlgebra/Reindex.lean) by the linear equivalence forgetting the reversed tensor order. [Deligne restriction](TwoVect/ConnectedAlgebra/Identification.lean) then identifies the entire multiplication functor. This gives a separable adjunction in the enveloping module model for every algebra whose induced product has duals.
* Independently, given a bimodule presentation of the product, [taking mates on each side](Morita/BimoduleAdjoint.lean) constructs the right adjoint with its mixed interchange and both triangles. [Projectivity in the center](TwoVect/ConnectedAlgebra/Maschke.lean) gives a [bimodule section](TwoVect/ConnectedAlgebra/Separable.lean).

The first construction needs no chosen bimodule structure on the Deligne square. The second takes the outer actions and a compatible bimodule product as inputs. The converse from a general bimodule adjunction with split counit to duals of all objects is open.

### Module objects and relative products

[Internalization](TwoVect/Module/Comparison.lean) extends the action of an ordinary module category to a 1-cell A ⊠ M → M. Restriction evaluates it on (a,m). The [comparison](TwoVect/Module/Bicategory.lean) is a biequivalence with the bicategory of ordinary finite semisimple left modules and right-exact linear module functors. The [lineator](TwoVect/Module/Lineator.lean) lifts uniquely to an isomorphism on the entire Deligne product. There is also a strict forgetful 2-functor.

The [regular module is free on Vect](TwoVect/Module/Free.lean) for every algebra here, even without duals. Precomposition with the unit gives an equivalence between module maps A → M and linear maps Vect → M. Its inverse extends a given map and recovers it on restriction. The associator supplies the comparison for postcomposition. A free 2-functor on arbitrary 2-vector spaces is still open.

[Right modules and bimodules](TwoVect/Bimodule/Basic.lean) have commuting translations. For a supplied finite semisimple [relative product](TwoVect/Bimodule/Relative.lean), composition with the pairing gives an equivalence from the hom category into a target to the category of balanced right-exact functors. This includes unique lifting of cells and comparison of any two models. [The regular right factor](TwoVect/Bimodule/Product.lean) is constructed with both outer actions. Existence and higher associativity for all such products remain open.

## Phase 5 · Module 2-categories and Morita theory

### Conventions and evaluation

With internal left modules the regular object of Mod(A) is A. A pseudofunctor to Mod(B) sends it to a left B-module. The images of right translations in A supply the commuting right A-action. Thus the bimodule has type **(B,A)**. The proposed inverse to evaluation would tensor this bimodule with M on the left. Constructing that inverse for general linear inputs remains open. [Décoppet, Theorem 5.1.2](https://arxiv.org/pdf/2208.08722#page=42), uses right internal modules and left external actions.

[External Gray actions](Gray/External/Basic.lean) are cubical pseudofunctors with strict unit and associativity equations. There are regular actions on both sides, bimodules, strictly equivariant [pseudofunctors](Gray/External/Linear.lean), [pseudonatural transformations and modifications](Gray/External/Transformation.lean). The equality `Linear.comm` imposes strict equivariance. [Definition 4.1.4](https://arxiv.org/pdf/2208.08722#page=33) allows an equivariance equivalence and two invertible modifications. A module object lies in the original 2-category. An external module 2-category has its own objects, morphisms and 2-cells.

For the linear comparison take A multifusion over an algebraically closed characteristic-zero field in the same universes as its module categories.

1. [Descent](Morita/Density.lean) extends a compatible component at a generator to a unique modification when every object is a condensation of that generator.
2. [Restriction](Morita/Restriction.lean) along the regular embedding gives [evaluation](Morita/Evaluation.lean) into actions. Its fully faithful hom functors work for an arbitrary bicategorical target.
3. For a module bicategory as target, [right translations](Morita/Actions.lean) and [intertwiners](Morita/Intertwiner.lean) produce actual bimodules and bimodule functors. [The resulting functor](Morita/IntertwinerEvaluation.lean) identifies modifications with **all** bimodule transformations between the evaluated components. Its domain here consists of pseudofunctors between the module bicategories. No separate 2Vect-linearity hypothesis is required for this fully faithful result.
4. For a biequivalence, the image of the regular module generates the target and its endomorphism category is tensor equivalent to A. The statement is monoidal. A general pseudofunctor need not act linearly on hom categories.

### A complete ordered comparison

Let P be a partially ordered monoid, with multiplication monotone on each side. Commutativity is unnecessary. The locally discrete Gray monoid has comparisons as 1-cells. A coherent algebra is an element a with 1 ≤ a and aa ≤ a. The unit forces aa = a. Left modules are exactly the objects x with ax = x.

* [Reconstruction](Morita/Ordered/Reconstruction.lean) uses an equivariant reflection π ⊣ ι of P onto X with πι = id. The generator is π(1), its internal Hom into x is ι(x), and its end algebra is ι(π(1)). Conversely, free modules and forgetting supply this reflection for every algebra.
* [Eilenberg–Watts](Morita/Ordered/Watts.lean) evaluates at a. For algebras a,b the inverse takes m with bm = m = ma to the map x ↦ mx. [The product](Morita/Ordered/Balanced.lean) is a coequalizer with both balancing maps equal by thinness. It sends composable m,n to nm. The [external comparison](Morita/Ordered/External.lean) identifies maps with equivariant pseudofunctors, inequalities with pseudonaturals and gives a unique modification for every parallel pair.
* The [Morita pseudofunctor](Morita/Ordered/Comparison.lean) between the two [bicategories](Morita/Ordered/Bicategories.lean) is a biequivalence. Invertible bimodules correspond to equivalences of the module actions.
* The [double centralizer](Morita/Ordered/Centralizer.lean) uses a **different** hypothesis. Here P is a retract of X. Choose an equivariant projection q and an element u over 1. A monotone map g commuting with all equivariant endomorphisms is translation by q(g(u)). The order and multiplication are recovered.

The ordered theorem has a distinct base and hypotheses from fusion 2-category Morita theory. General essential surjectivity in higher Eilenberg–Watts, reconstruction over arbitrary separable bases, coherent balanced products of external module 2-categories, multifusion of the dual and the general equivalence of 3-categories remain open.

## Reproduce the checks

```powershell
lake build CatLib.TwoCategory.HigherAlgebra papers.Influential.HigherAlgebra
foreach ($name in 'GrayAlgebra','GrayExternal','TwoAlgebra','TwoBraidedAlgebra',
    'TwoConnectedAlgebra','TwoInternalModules','TwoFree','TwoBimodule','TwoSeparable','OrbitSplit',
    'TwoEnveloping','TwoMorita','TwoActions','TwoIntertwiner','OrderedMorita',
    'OrderedExternal','InfluentialHigherAlgebra') {
    lake env lean -DautoImplicit=false "Tests/$name.lean"
    if ($LASTEXITCODE) { throw "$name failed" }
}
```

[Algebra examples](../../Tests/TwoAlgebra.lean) check products in Fibonacci and Ising. [Enveloping examples](../../Tests/TwoEnveloping.lean) check the section equation there and in Rep(S₃). [Ordered tests](../../Tests/OrderedMorita.lean) distinguish inequivalent module categories and detect multiplication order using noncommuting endomorphisms.
