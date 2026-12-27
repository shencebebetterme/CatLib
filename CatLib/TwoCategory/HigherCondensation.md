# Higher anyon condensation

[Lean imports](HigherCondensation.lean) · [Paper guide](../../docs/papers/HigherCondensation.md) · [Gray conventions](Local/Gray/README.md) · [Ordered examples](Local/Ordered/README.md) · [Applications](../../Tests/InfluentialHigherCondensation.lean)

The principal reference is Décoppet and Xu, [Local Modules in Braided Monoidal 2-Categories](https://arxiv.org/abs/2307.02843). The full target is their Theorem 2.3.4. CatLib now constructs the local 2-category and proves several steps of the theorem. The general relative tensor product, its induced braiding and the object duality theorem remain open.

## Entry points

```lean
import CatLib.TwoCategory.HigherCondensation
open CategoryTheory CatLib CatLib.TwoCategory

#check Gray.Algebra.LocalModule.forgetFullyFaithful
#check Gray.Algebra.Etale.condense
#check TwoVect.AlgebraObject.localBiequivalence
#check TwoVect.LocalModule.finiteSemisimple_iff
#check TwoVect.BraidedModCat.regularLoops
#check TwoVect.BraidedModCat.connected_iff
#check TwoVect.BraidedModCat.modular_iff_loopsVec
#check TwoVect.LocalModule.biequivalence_iff
#check Gray.Ordered.Alg.interfaceCosets
```

| Mathematical object | Gray model | Deligne model |
| --- | --- | --- |
| Right module | `Gray.Algebra.Module S` | `TwoVect.InternalModule` in the right presentation obtained from a left action |
| Bimodule | `Gray.Algebra.Bimodule S T X` | [Internal bimodules in 2Vect](TwoVect/Bimodule/Relative.lean) |
| Local module | `Gray.Algebra.LocalModule a` | `TwoVect.LocalModule A` |
| Local functor | A right module map equating two holonomy pastings | A module functor intertwining action automorphisms |
| Local 2-cell | A module 2-cell between local maps | A module natural transformation |

In the Gray convention the action goes from `X ⊗ A` to `X`. The Deligne comparison starts with a left action and uses the inverse braiding to present it on the right. [The action calculation](Local/TwoVect/Basic.lean) recovers the left associator and proves equivalence of the two sets of holonomy equations.

## Condensation envelopes

The [envelope theorem](Classification/CondensationEnvelope.lean) treats premultifusion Gray monoids with a fixed braided linear category acting centrally. It assumes an algebraically closed field of characteristic zero. The completion adds direct sums, splits idempotents and realizes separable monads. The result is multifusion.

The homotopy category inverts central functors inducing biequivalences of the underlying 2-categories. An envelope only needs a local equivalence whose image generates the target under sums and condensations. Restriction along any envelope induces a bijection on maps to a multifusion target. Two envelopes of the same source are uniquely isomorphic over it, and every second completion is a biequivalence. See [the test client](../../Tests/CondensationEnvelope.lean). These statements use the linear two-dimensional model. The arbitrary-dimensional case remains open.

## Proof dependencies

```mermaid
flowchart TD
  G["Gray algebra and normalized braiding"] --> R["Right modules, bimodules, holonomy"]
  R --> A["Local 2-category and mates"]
  R --> U["Outer actions and separable adjunctions"]
  U --> T["Local splittings for compatible multiplication"]
  A --> T
  A --> L["Finite semisimple local hom categories"]
  E["Equality on simple summands"] --> L
  E --> F["Braided module functors in 2Vect"]
  D["Deligne extension and restriction"] --> F
  F --> H["Descent across a 2-condensation"]
  H --> P["Splittings and decompositions"]
  O["Action orbits of ordinary modules"] --> P
  P --> I["Finite semisimplicity criterion"]
  F --> V["Evaluation at the unit"]
  V --> M["Regular loops and the Müger center"]
  V --> C["Connectedness and reconstruction"]
  M --> W["S-matrix and Lagrangian obstruction"]
  W --> J["Recognition of the underlying 2Vect bicategory"]
  C --> J
  R --> Q["Ordered products, interfaces and iteration"]
```

## Gray modules

[The Gray guide](Local/Gray/README.md) describes the diagrams. A [braided algebra](Local/Gray/Algebra.lean) requires `b.UnitNormalized` for the ambient braiding. A holonomy is an invertible 2-cell from the action preceded by both crossings to the action. Its unit, product and action equations are imposed on that cell. An identity underlying module functor preserves the two holonomies exactly when they coincide.

* [The local 2-category](Local/Gray/Bicategory.lean) inherits its 2-cells from ordinary right modules. The two locality paths are natural isomorphisms. Mates transport locality in both directions across a module adjunction, and an underlying equivalence lifts when its forward map is local.
* [Separable algebras](Local/Gray/Separable.lean) use the outer actions on the square, a bimodule right adjoint to multiplication, and a bimodule section of the counit. The coherence of the specified outer actions and comparisons is part of the input in general. [Étale data](Local/Gray/Etale.lean) includes a braiding. Given compatible holonomies on the square and regular module, the section induces a local 2-condensation. Locally thin sylleptic models supply these holonomies.
* [Local finite semisimplicity](Local/Gray/Semisimple.lean) uses additive forgetful functors, additive whiskering in the locally abelian ambient bicategory, and locally finite semisimple right modules. The local maps form the full subcategory supported on those simple maps that satisfy the locality equation. With adjoints of ordinary module maps this gives multifusion endomorphism categories under composition.

## Local modules in 2Vect

The linear finiteness results below use an algebraically closed field of characteristic zero and a braided multifusion category. The finite sums and decompositions use the universe convention of `TwoVect.{u,u+1} k` for `k : Type u`.

1. [The internal comparison](Local/TwoVect/Comparison.lean) extends the braided action to a Deligne product. Here a [holonomy](Local/TwoVect/Holonomy.lean) is an automorphism of that action whose restriction to exterior pairs satisfies [Décoppet–Xu, Definition 3.1.1](https://arxiv.org/pdf/2307.02843#page=28). The [lineator calculation](Local/TwoVect/Lineator.lean) proves equivalence of the global locality square with the equations on exterior pairs. The resulting biequivalence compares the underlying bicategories in this presentation. Identifying it with the Gray construction above would require the ambient tensor coherence on 2Vect.
2. [Finite sums](Modules/Sums.lean) and [simple decompositions](Modules/Decomposition.lean) of ordinary modules use component projections and orbits of the action. [Jointly fully faithful projections](Local/Product.lean) recover the total holonomy. In the reverse direction each summand projection followed by its inclusion is a retract of the identity and hence local. [Descent](Local/Descent.lean) gives the summand holonomy.
3. [A splitting](Local/Splitting.lean) of the underlying nonunital special Frobenius monad lifts with both structure maps unchanged. [Changing the target](Local/TwoVect/InternalSplitting.lean) transports this construction through the internal comparison. These are lifting results. Existence of all underlying splittings is an additional hypothesis.
4. [The orbit criterion](Local/TwoVect/Classes.lean) counts module braidings modulo module autoequivalences. If ordinary module categories form a finite semisimple 2-category, the internal local modules do so exactly when the orbit set over every simple underlying module is finite. [A sharper cover criterion](Local/Decomposition.lean) only asks for representatives of simple bases which admit braidings, together with the splitting condition.

## What the regular module detects

For a braided module `M`, call `m` transparent if its action automorphism `σ(X,m)` is the identity for every label `X`. [Evaluation](Local/Evaluation.lean) identifies local functors out of the regular module with these objects. The inverse sends `m` to the orbit functor. Trivial holonomy reduces the slide equation to the required intertwining law.

For the regular target, holonomy is double braiding. Thus [right translation](Local/Loops.lean) gives a monoidal equivalence between the Müger center and the regular local endomorphism category. Diagrammatic composition sends translation by `X` followed by translation by `Y` to translation by `X ⊗ Y`. The symmetric structure on the loops is pulled back from this center.

For braided **fusion** input, the following tests are equivalent.

* The regular local loops have a single simple isomorphism class.
* The original braided fusion category is Müger nondegenerate.
* These loops are linearly braided equivalent to finite-dimensional vector spaces.
* For a compatible ribbon structure, the categorical S-matrix is invertible.

See [rank](Local/Rank.lean), [the equivalence with Vec](Local/Vacuum.lean), [modularity](Local/Modularity.lean) and [examples](Local/Examples.lean). Fibonacci passes. In super vector spaces the odd and even lines give distinct simple loops.

The [internal boundary obstruction](Local/Boundary.lean) follows even from an unpointed biequivalence with 2Vect. The [connectedness criterion](Local/Connected.lean) tests a further requirement on all simple braided modules. Each must contain a nonzero transparent object. Under connectedness the regular module generates, and ordinary condensation completeness suffices to reconstruct the underlying bicategory as modules over its regular loops.

## When is the underlying bicategory 2Vect?

For a braided fusion category `A` in the Deligne universes, [the recognition theorem](Local/Lagrangian.lean) proves the following equivalence of propositions.

> The underlying local-module bicategory is biequivalent to 2Vect if and only if it is connected and `A` is Müger nondegenerate.

Here connectedness means any two simple **module objects** are joined by a nonzero local 1-cell. It is a separate hypothesis from simplicity of the algebra unit. In the braided-module presentation the test is particularly concrete. Every simple module category must have some nonzero `m` with `σ(X,m) = 𝟙` for every `X`. For ribbon input the [client proof](../../Tests/InfluentialHigherCondensation.lean) uses modularity to reduce the criterion to just this existence test.

The reverse implication constructs the comparison, with no prior assumption about global splitting completeness.

1. A nonzero arrow from the simple regular module to a simple target has a right adjoint with split counit. This gives a condensation. Object sums and simple decompositions then prove generation.
2. [Local reconstruction](LocalEquivalence.lean) identifies hom categories with module functors between the representables. The loop category consists of finite sums of the unit. [Automatic module linearity](Local/Forget.lean) constructs the lineator on each linear functor and proves all natural transformations commute with it.
3. [Shrinking hom spaces](Local/Resize.lean) puts the representable in the standard universe of 2Vect. [Additivity of rank](Local/RankComparison.lean) shows that a sum of `n` copies of the regular object maps to rank `n`. The [resulting pseudofunctor](Local/Recognition.lean) is therefore essentially surjective. Its value at the regular object is equivalent to Vec.
4. [A separate argument using adjoints](Local/TrivialComponent.lean) shows that all simple objects are equivalent in this situation. Thus ordinary splitting completeness suffices for finite semisimplicity here, with no further count of braiding orbits.

This proves a criterion for the underlying bicategories. The full Lagrangian result needs both the derivation of connectedness from nondegeneracy and compatibility of the comparison with the tensor product and braiding.

## Scope of tensor products and boundaries

[Ordered models](Local/Ordered/README.md) realize relative tensor products, induced crossings, duality tests, condensation in centers, iteration and Morita transport. In the group model the interfaces are described by subsets of double cosets. The terminal boundary there has a one-object ordered target. It does not establish the braided equivalence with 2Vect in the Lagrangian definition.

The global linear argument still needs a coherent tensor product of local modules, object duals, unconditional finiteness, and the general construction of the inherited braiding. The loop test alone cannot establish the converse Lagrangian implication. The interpretation in terms of gapped boundaries of (3+1)-dimensional phases comes from [Décoppet–Xu, Section 3.3](https://arxiv.org/pdf/2307.02843#page=33).

## Validation

```powershell
lake build CatLib papers
foreach ($name in 'GrayLocal','GrayLocalBicategory','GrayLocalAdjoints','GrayBimodule',
    'ModCatSums','ModCatDecomposition','TwoVectLocal','TwoVectLocalClasses',
    'TwoVectLocalSums','TwoVectInternalSums','TwoVectInternalSplitting',
    'LocalRankComparison','LocalForget','TrivialComponent','OrderedLocal',
    'InfluentialHigherCondensation') {
    lake env lean -DautoImplicit=false "Tests/$name.lean"
    if ($LASTEXITCODE) { throw "$name failed" }
}
```

The [proof inventory](../../docs/papers/Proofs.md#higher-anyon-condensation) links each reader declaration to its Lean source. The [standalone client](../../Tests/InfluentialHigherCondensation.lean) checks the orbit equivalence and the singular S-matrix obstruction, and prints axiom dependencies.
